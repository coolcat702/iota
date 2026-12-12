//! lower specced IR to MIR
//!   - map Iota types to runtime types (`MTy`). data types are interned for each
//!     instantiation (`List Int` and `List Float` are different `DataDef`s), `IO a`
//!     becomes the closure type `Unit -> a`, anonymous sum becomes a two-ctor data type;
//!   - turn curried application of known globals into saturated `Call`s or explicit
//!     partial apps (`MakePap`)
//!   - intrinsic externs (arithmetic, strings, IO, sums) as small MIR functions

use std::collections::{BTreeSet, HashMap};

use crate::diag::Diagnostic;
use crate::ir::{
	Arm, Atom, CasePat, Expr, Extern, Function, IrProgram, Side, Value, display_ty, peel_fn,
};
use crate::lang::{Intrinsic, Lang, LangItem, bare, split_ctor};
use crate::parser::{Literal, Span};
use crate::typechecker::Ty;
use crate::types::{TypeInfo, spine};

use super::mir::*;
use crate::ffi::{CTy, Foreign, PTR_CTOR, VaAlt};

#[derive(Clone)]
struct Pap {
	func: String,
	ptys: Vec<Ty>,
	ret: Ty,
	args: Vec<MAtom>,
}

impl Pap {
	fn remaining_fn_ty(&self) -> Ty {
		let mut t = self.ret.clone();
		for pt in self.ptys[self.args.len()..].iter().rev() {
			t = Ty::Fn(Box::new(pt.clone()), Box::new(t));
		}
		t
	}
}

enum VR {
	Val(MValue),
	Pap(Pap),
}

enum Head {
	Pap(Pap),
	Closure(MAtom),
}

#[derive(Default)]
struct Frame {
	tys: HashMap<String, MTy>,
	pap: HashMap<String, Pap>,
	known: HashMap<String, String>,
	n: usize,
}

type Pre = Vec<(String, MTy, MValue)>;

const INT: CTy = CTy::Int {
	bits: 32,
	signed: true,
};

fn wrap_pre(pre: Pre, tail: MExpr) -> MExpr {
	pre.into_iter()
		.rev()
		.fold(tail, |acc, (n, t, v)| MExpr::Let(n, t, v, Box::new(acc)))
}

struct L<'a> {
	ti: &'a TypeInfo,
	lang: &'a Lang,
	funcs: HashMap<&'a str, &'a Function>,
	externs: HashMap<&'a str, &'a Extern>,
	datas: Vec<DataDef>,
	data_ix: HashMap<String, DataId>,
	decls: &'a [Foreign],
	foreign: Vec<Option<Foreign>>,
	/// the `callback` declarations and the Iota function each one enters through
	callbacks: Vec<(usize, String)>,
	va_begin: Option<usize>,
	out: Vec<MFunc>,
	errors: Vec<Diagnostic>,
}

pub fn lower(
	prog: &IrProgram,
	ti: &TypeInfo,
	lang: &Lang,
	entry: &str,
	decls: &[Foreign],
) -> Result<MProgram, Vec<Diagnostic>> {
	let mut l = L {
		decls,
		foreign: vec![None; decls.len()],
		callbacks: Vec::new(),
		va_begin: None,
		ti,
		lang,
		funcs: prog
			.functions
			.iter()
			.map(|f| (f.name.as_str(), f))
			.collect(),
		externs: prog.externs.iter().map(|e| (e.name.as_str(), e)).collect(),
		datas: Vec::new(),
		data_ix: HashMap::new(),
		out: Vec::new(),
		errors: Vec::new(),
	};
	l.run(prog, entry)
}

impl<'a> L<'a> {
	fn err(&mut self, msg: impl Into<String>, span: Option<Span>) {
		self.errors.push(Diagnostic::error(msg, span));
	}

	fn is_io(&self, t: &Ty) -> Option<Ty> {
		let t = self.ti.norm(t);
		let (h, args) = spine(&t);
		match (h, args.as_slice()) {
			(Ty::Named(n), [a]) if n == self.lang.item(LangItem::IoType) => Some((*a).clone()),
			_ => None,
		}
	}

	fn run(&mut self, prog: &IrProgram, entry: &str) -> Result<MProgram, Vec<Diagnostic>> {
		let Some(ef) = self.funcs.get(entry).copied() else {
			return Err(vec![Diagnostic::error(
				format!("entry point `{}` not found", entry),
				None,
			)]);
		};
		for f in &prog.functions {
			if let Err(e) = self.func(f) {
				self.err(format!("in `{}`: {}", f.name, e), Some(f.span));
			}
		}
		for x in &prog.externs {
			if let Err(e) = self.extern_fn(x) {
				self.err(e, Some(x.span));
			}
		}
		let (kind, inner) = match self.is_io(&ef.ret) {
			Some(a) => (EntryKind::Action, a),
			None => (EntryKind::Value, ef.ret.clone()),
		};
		let entry_ret = self.canon(&inner).unwrap_or(MTy::Unit);

		let list = {
			let list_ty = self.lang.item(LangItem::ListType).to_string();
			if self.ti.type_ctors.contains_key(&list_ty) {
				let t = Ty::App(Box::new(Ty::Named(list_ty)), Box::new(Ty::Char));
				match self.canon(&t) {
					Ok(MTy::Data(id)) => {
						let d = &self.datas[id];
						match (
							d.tag_of(bare(self.lang.item(LangItem::ListNil))),
							d.tag_of(bare(self.lang.item(LangItem::ListCons))),
						) {
							(Some(nil), Some(cons)) => Some(ListInfo {
								data: id,
								nil,
								cons,
							}),
							_ => None,
						}
					}
					_ => None,
				}
			} else {
				None
			}
		};
		let bool_ty = {
			let bool_name = split_ctor(self.lang.item(LangItem::BoolTrue)).0.to_string();
			if self.ti.type_ctors.contains_key(&bool_name) {
				match self.canon(&Ty::Named(bool_name)) {
					Ok(MTy::Data(id)) => {
						let d = &self.datas[id];
						match (
							d.tag_of(bare(self.lang.item(LangItem::BoolFalse))),
							d.tag_of(bare(self.lang.item(LangItem::BoolTrue))),
						) {
							(Some(f), Some(t)) => Some(BoolInfo {
								data: id,
								false_tag: f,
								true_tag: t,
							}),
							_ => None,
						}
					}
					_ => None,
				}
			} else {
				None
			}
		};
		if !self.errors.is_empty() {
			return Err(std::mem::take(&mut self.errors));
		}
		Ok(MProgram {
			datas: std::mem::take(&mut self.datas),
			funcs: std::mem::take(&mut self.out),
			entry: entry.to_string(),
			entry_kind: kind,
			entry_ret,
			list,
			bool_ty,
			foreign: std::mem::take(&mut self.foreign),
			callbacks: std::mem::take(&mut self.callbacks),
		})
	}

	fn canon(&mut self, t: &Ty) -> Result<MTy, String> {
		let t = self.ti.norm(t);
		Ok(match &t {
			Ty::Unit | Ty::Var(_) => MTy::Unit,
			// a bare index never has a runtime value (R1)
			Ty::Lit(_) => MTy::Unit,
			Ty::Int => MTy::Int,
			Ty::Float => MTy::Float,
			Ty::Char => MTy::Char,
			Ty::Fn(a, b) => MTy::Fn(Box::new(self.canon(a)?), Box::new(self.canon(b)?)),
			Ty::Product(a, b) => MTy::Prod(Box::new(self.canon(a)?), Box::new(self.canon(b)?)),
			Ty::Sum(a, b) => self.intern_sum(&t, a, b)?,
			Ty::Named(_) | Ty::App(..) => {
				let (h, args) = spine(&t);
				match h {
					Ty::Named(n) => {
						// a dependent pair is just its payload product
						if let Some(def) = self.ti.sigma_defs.get(n.as_str())
							&& args.len() == def.nparams
						{
							let mut m: HashMap<u32, Ty> = HashMap::new();
							for (i, a) in args.iter().enumerate() {
								m.insert(crate::typechecker::SIGMA_PARAM + i as u32, (*a).clone());
							}
							let payload = crate::ir::subst_ty(&def.payload, &m);
							return self.canon(&payload);
						}
						// a natural-number singleton is a machine Int
						if n == "SNat" && args.len() == 1 {
							return Ok(MTy::Int);
						}
						if let (true, [a]) =
							(n == self.lang.item(LangItem::IoType), args.as_slice())
						{
							return Ok(MTy::Fn(Box::new(MTy::Unit), Box::new(self.canon(a)?)));
						}
						if self.ti.type_ctors.contains_key(n) {
							// strip type-level indices so `Vec 3 a` and `Vec 4 a` share one layout
							let args: Vec<Ty> = args
								.into_iter()
								.map(|a| {
									if crate::types::is_index_ty(a) || matches!(a, Ty::Var(_)) {
										Ty::Unit
									} else {
										a.clone()
									}
								})
								.collect();
							let n = n.clone();
							return self.intern_data(&n, &args);
						}
						return Err(format!(
							"type `{}` has no runtime representation",
							display_ty(&t)
						));
					}
					_ => return Err(format!("unsupported higher-kinded type {}", display_ty(&t))),
				}
			}
		})
	}

	fn intern_sum(&mut self, whole: &Ty, a: &Ty, b: &Ty) -> Result<MTy, String> {
		let key = display_ty(whole);
		if let Some(id) = self.data_ix.get(&key) {
			return Ok(MTy::Data(*id));
		}
		let id = self.datas.len();
		self.data_ix.insert(key.clone(), id);
		self.datas.push(DataDef {
			name: key,
			ctors: vec![],
		});
		let (ca, cb) = (self.canon(a)?, self.canon(b)?);
		self.datas[id].ctors = vec![
			CtorDef {
				name: self.lang.item(LangItem::SumLeft).to_string(),
				payload: Some(ca),
				packed: vec![],
			},
			CtorDef {
				name: self.lang.item(LangItem::SumRight).to_string(),
				payload: Some(cb),
				packed: vec![],
			},
		];
		Ok(MTy::Data(id))
	}

	fn intern_data(&mut self, name: &str, args: &[Ty]) -> Result<MTy, String> {
		let mut nom = Ty::Named(name.to_string());
		for a in args {
			nom = Ty::App(Box::new(nom), Box::new(a.clone()));
		}
		let key = display_ty(&nom);
		if let Some(id) = self.data_ix.get(&key) {
			return Ok(MTy::Data(*id));
		}
		let arity = self.ti.type_arity.get(name).copied().unwrap_or(0);
		if arity != args.len() {
			return Err(format!(
				"type `{}` expects {} argument(s), got {}",
				name,
				arity,
				args.len()
			));
		}
		let id = self.datas.len();
		self.data_ix.insert(key.clone(), id);
		self.datas.push(DataDef {
			name: key,
			ctors: vec![],
		});
		let mut ctors = Vec::new();
		for cname in self.ti.type_ctors[name].clone() {
			let sch = self.ti.ctor_scheme[&format!("{}:{}", name, cname)].clone();
			let (pay, res) = match &sch.ty {
				Ty::Fn(p, r) => (Some((**p).clone()), (**r).clone()),
				r => (None, r.clone()),
			};
			let mut m: HashMap<u32, Ty> = HashMap::new();
			for (ra, a) in spine(&res).1.iter().zip(args.iter()) {
				if let Ty::Var(v) = ra {
					m.insert(*v, a.clone());
				}
			}
			let payload = match pay {
				Some(p) => Some(self.canon(&crate::ir::subst_ty(&p, &m))?),
				None => None,
			};
			ctors.push(CtorDef {
				name: cname,
				payload,
				packed: vec![],
			});
		}
		self.datas[id].ctors = ctors;
		Ok(MTy::Data(id))
	}

	/// Fill in the run time tags of the enums in a C type laid out as `t`.
	fn resolve_tags(&mut self, c: &mut CTy, t: &MTy) -> Result<(), String> {
		match (c, t) {
			(CTy::Enum { ctors, tags, .. }, MTy::Data(id)) => {
				let d = &self.datas[*id];
				*tags = ctors
					.iter()
					.map(|n| d.tag_of(n).ok_or("a foreign enum does not match its type"))
					.collect::<Result<_, _>>()?;
			}
			(CTy::Struct(fields), t) => {
				let mut t = t;
				let n = fields.len();
				for (k, f) in fields.iter_mut().enumerate() {
					if k + 1 == n {
						self.resolve_tags(f, t)?;
					} else {
						let MTy::Prod(x, y) = t else {
							return Err("a foreign struct does not match its type".into());
						};
						self.resolve_tags(f, x)?;
						t = y;
					}
				}
			}
			(CTy::Enum { .. }, _) => return Err("a foreign enum does not match its type".into()),
			_ => {}
		}
		Ok(())
	}

	/// Split the argument `v : t` into the scalars the wrapper takes.
	fn flatten(
		&mut self,
		c: &mut CTy,
		v: MAtom,
		t: &MTy,
		pre: &mut Pre,
		args: &mut Vec<MAtom>,
	) -> Result<(), String> {
		self.resolve_tags(c, t)?;
		// a pointer is the constructor of `Ptr` around the two halves of the address
		let (v, t) = match (&*c, t) {
			(CTy::Ptr(_) | CTy::Fun(_), MTy::Data(id)) => {
				let payload = self.datas[*id]
					.ctors
					.first()
					.and_then(|c| c.payload.clone())
					.ok_or("a foreign pointer does not match its type")?;
				let name = format!("p{}", pre.len());
				pre.push((
					name.clone(),
					payload.clone(),
					MValue::Unwrap(v, c.address_ctor().unwrap_or(PTR_CTOR).to_string()),
				));
				(MAtom::Var(name), payload)
			}
			(CTy::Ptr(_) | CTy::Fun(_), _) => {
				return Err("a foreign pointer does not match its type".into());
			}
			_ => (v, t.clone()),
		};
		let fields: &mut [CTy] = match c {
			CTy::Struct(fields) => fields,
			CTy::Int64 { .. } | CTy::Ptr(_) | CTy::Fun(_) => &mut [
				CTy::Int {
					bits: 32,
					signed: true,
				},
				CTy::Int {
					bits: 32,
					signed: false,
				},
			],
			_ => {
				args.push(v);
				return Ok(());
			}
		};
		let (mut v, mut t) = (v, t);
		let n = fields.len();
		for (k, f) in fields.iter_mut().enumerate() {
			if k + 1 == n {
				self.flatten(f, v.clone(), &t, pre, args)?;
				break;
			}
			let MTy::Prod(x, y) = t else {
				return Err("a foreign struct does not match its type".into());
			};
			let fst = format!("p{}", pre.len());
			pre.push((
				fst.clone(),
				(*x).clone(),
				MValue::Proj(v.clone(), Side::Fst),
			));
			let rst = format!("p{}", pre.len());
			pre.push((rst.clone(), (*y).clone(), MValue::Proj(v, Side::Rst)));
			self.flatten(f, MAtom::Var(fst), &x, pre, args)?;
			v = MAtom::Var(rst);
			t = *y;
		}
		Ok(())
	}

	/// The MIR function that a trampoline enters: it takes the closure and the scalars of the
	/// callback's arguments, builds the Iota arguments, runs the action and returns the
	/// scalar result.
	fn callback_entry(&mut self, i: usize, c: &mut CTy, clo: &MTy) -> Result<(), String> {
		let CTy::Callback(sig) = c else {
			unreachable!("checked by the caller")
		};
		// `a -> b -> Unit -> r`, where the `Unit ->` is the world
		let mut chain = vec![clo.clone()];
		let mut ptys = Vec::new();
		let mut t = clo.clone();
		for _ in 0..sig.params.len() {
			let MTy::Fn(a, b) = t else {
				return Err("a callback does not match its type".into());
			};
			ptys.push(*a);
			t = *b;
			chain.push(t.clone());
		}
		let MTy::Fn(_, r) = t else {
			return Err("a callback does not match its type".into());
		};
		let rty = *r;
		for (c, t) in sig.params.iter_mut().zip(&ptys) {
			self.resolve_tags(c, t)?;
		}
		self.resolve_tags(&mut sig.ret, &rty)?;

		let mut leaves = Vec::new();
		let mut pre = Vec::new();
		let mut atoms = Vec::new();
		for (c, t) in sig.params.iter().zip(&ptys) {
			atoms.push(self.rebuild(c, t, &mut leaves, &mut pre)?);
		}
		let mut body = MExpr::Ret(MAtom::Var("r".into()));
		let mut lets: Vec<(String, MTy, MValue)> = Vec::new();
		let mut f = MAtom::Var("clo".into());
		for (k, arg) in atoms.iter().enumerate() {
			let name = format!("c{}", k + 1);
			lets.push((
				name.clone(),
				chain[k + 1].clone(),
				MValue::Apply(f, arg.clone()),
			));
			f = MAtom::Var(name);
		}
		lets.push(("r".into(), rty.clone(), MValue::Apply(f, MAtom::Unit)));
		for (n, t, v) in lets.into_iter().rev() {
			body = MExpr::Let(n, t, v, Box::new(body));
		}
		let body = wrap_pre(pre, body);
		let mut params = vec![("clo".to_string(), clo.clone())];
		params.extend(leaves);
		let name = format!("iota.callback.{i}");
		self.out.push(MFunc {
			name: name.clone(),
			borrowed: vec![false; params.len()],
			params,
			ret: rty,
			caf: false,
			body,
			span: None,
		});
		self.callbacks.push((i, name));
		Ok(())
	}

	/// An Iota value of type `t` and C type `c`, made from new parameters that take its
	/// scalars (in the order `scalar_kinds` gives).
	fn rebuild(
		&mut self,
		c: &CTy,
		t: &MTy,
		leaves: &mut Vec<(String, MTy)>,
		pre: &mut Pre,
	) -> Result<MAtom, String> {
		let leaf = |leaves: &mut Vec<(String, MTy)>, t: &MTy| {
			let n = format!("s{}", leaves.len());
			leaves.push((n.clone(), t.clone()));
			MAtom::Var(n)
		};
		let mismatch = || "a callback argument does not match its type".to_string();
		match c {
			CTy::Int64 { .. } => {
				let MTy::Prod(x, y) = t else {
					return Err(mismatch());
				};
				let (hi, lo) = (leaf(leaves, x), leaf(leaves, y));
				let n = format!("v{}", pre.len());
				pre.push((n.clone(), t.clone(), MValue::Pair(hi, lo)));
				Ok(MAtom::Var(n))
			}
			CTy::Ptr(_) | CTy::Fun(_) => {
				let MTy::Data(id) = t else {
					return Err(mismatch());
				};
				let payload = self.datas[*id]
					.ctors
					.first()
					.and_then(|c| c.payload.clone())
					.ok_or_else(mismatch)?;
				let MTy::Prod(x, y) = &payload else {
					return Err(mismatch());
				};
				let (hi, lo) = (leaf(leaves, x), leaf(leaves, y));
				let pair = format!("v{}", pre.len());
				pre.push((pair.clone(), payload.clone(), MValue::Pair(hi, lo)));
				let n = format!("v{}", pre.len());
				pre.push((
					n.clone(),
					t.clone(),
					MValue::Ctor {
						ctor: c.address_ctor().unwrap_or(PTR_CTOR).to_string(),
						payload: Some(MAtom::Var(pair)),
					},
				));
				Ok(MAtom::Var(n))
			}
			CTy::Struct(fields) => {
				let MTy::Prod(x, y) = t else {
					return Err(mismatch());
				};
				let first = self.rebuild(&fields[0], x, leaves, pre)?;
				let rest = if fields.len() == 2 {
					self.rebuild(&fields[1], y, leaves, pre)?
				} else {
					self.rebuild(&CTy::Struct(fields[1..].to_vec()), y, leaves, pre)?
				};
				let n = format!("v{}", pre.len());
				pre.push((n.clone(), t.clone(), MValue::Pair(first, rest)));
				Ok(MAtom::Var(n))
			}
			_ => Ok(leaf(leaves, t)),
		}
	}

	/// A new foreign operation of the runtime's own, which no source declares.
	fn synth(&mut self, symbol: &str, params: Vec<CTy>, ret: CTy) -> Intrinsic {
		let d = Foreign {
			name: format!("iota:{symbol}"),
			lib: "iota".into(),
			symbol: symbol.into(),
			params,
			ret,
			global: false,
		};
		self.foreign.push(Some(d));
		Intrinsic::Foreign((self.foreign.len() - 1) as u16)
	}

	/// Push the arguments of a variadic call into the C frame, in order, and return (an atom
	/// for) the token that depends on all of them. Each push takes the previous one's token,
	/// so they happen in list order whenever the token is demanded.
	fn variadic_frame(
		&mut self,
		i: usize,
		alts: &[VaAlt],
		list: &MTy,
		arg: MAtom,
		pre: &mut Pre,
	) -> Result<MAtom, String> {
		let walker = self.va_walker(i, alts, list)?;
		let begin = match self.va_begin {
			Some(b) => b,
			None => {
				let Intrinsic::Foreign(b) = self.synth("va_begin", vec![], INT) else {
					unreachable!()
				};
				self.va_begin = Some(b as usize);
				b as usize
			}
		};
		let b = format!("va{}", pre.len());
		pre.push((
			b.clone(),
			MTy::Int,
			MValue::Prim(Intrinsic::Foreign(begin as u16), vec![]),
		));
		let f = format!("va{}", pre.len());
		pre.push((
			f.clone(),
			MTy::Int,
			MValue::Call {
				func: walker,
				args: vec![arg, MAtom::Var(b)],
			},
		));
		Ok(MAtom::Var(f))
	}

	/// `walk(list, frame)`: pushes each element of the list and returns the last token.
	fn va_walker(&mut self, i: usize, alts: &[VaAlt], list: &MTy) -> Result<String, String> {
		let name = format!("iota.va.{i}");
		let bad = || "a variadic list does not match its type".to_string();
		let MTy::Data(lid) = list else {
			return Err(bad());
		};
		let cons = self.datas[*lid]
			.ctors
			.iter()
			.find(|c| c.payload.is_some())
			.cloned()
			.ok_or_else(bad)?;
		let nil = self.datas[*lid]
			.ctors
			.iter()
			.find(|c| c.payload.is_none())
			.cloned()
			.ok_or_else(bad)?;
		let MTy::Prod(elem, _) = cons.payload.clone().ok_or_else(bad)? else {
			return Err(bad());
		};
		let MTy::Data(eid) = *elem else {
			return Err(bad());
		};
		let cell = cons.payload.clone().ok_or_else(bad)?;
		let mut arms = Vec::new();
		for alt in alts {
			let payload = self.datas[eid]
				.ctors
				.iter()
				.find(|c| c.name == alt.ctor)
				.and_then(|c| c.payload.clone())
				.ok_or_else(bad)?;
			let mut leaf = alt.ty.clone();
			let mut pre = vec![(
				"y".to_string(),
				payload.clone(),
				MValue::Unwrap(MAtom::Var("h".into()), alt.ctor.clone()),
			)];
			let mut args = vec![MAtom::Var("f".into())];
			self.flatten(
				&mut leaf,
				MAtom::Var("y".into()),
				&payload,
				&mut pre,
				&mut args,
			)?;
			let Intrinsic::Foreign(k) = self.synth("va_push", vec![INT, leaf], INT) else {
				unreachable!()
			};
			let tail = MExpr::Let(
				"nf".into(),
				MTy::Int,
				MValue::Prim(Intrinsic::Foreign(k), args),
				Box::new(MExpr::Let(
					"r".into(),
					MTy::Int,
					MValue::Call {
						func: name.clone(),
						args: vec![MAtom::Var("t".into()), MAtom::Var("nf".into())],
					},
					Box::new(MExpr::Ret(MAtom::Var("r".into()))),
				)),
			);
			arms.push(MArm {
				pat: MPat::Ctor(alt.ctor.clone()),
				body: wrap_pre(pre, tail),
			});
		}
		let by_ctor = MExpr::Case(MAtom::Var("h".into()), arms);
		let on_cons = MExpr::Let(
			"p".into(),
			cell,
			MValue::Unwrap(MAtom::Var("l".into()), cons.name.clone()),
			Box::new(MExpr::Let(
				"h".into(),
				(*elem).clone(),
				MValue::Proj(MAtom::Var("p".into()), Side::Fst),
				Box::new(MExpr::Let(
					"t".into(),
					list.clone(),
					MValue::Proj(MAtom::Var("p".into()), Side::Rst),
					Box::new(by_ctor),
				)),
			)),
		);
		let body = MExpr::Case(
			MAtom::Var("l".into()),
			vec![
				MArm {
					pat: MPat::Ctor(nil.name),
					body: MExpr::Ret(MAtom::Var("f".into())),
				},
				MArm {
					pat: MPat::Ctor(cons.name),
					body: on_cons,
				},
			],
		);
		self.out.push(MFunc {
			name: name.clone(),
			params: vec![("l".into(), list.clone()), ("f".into(), MTy::Int)],
			borrowed: vec![false, false],
			ret: MTy::Int,
			caf: false,
			body,
			span: None,
		});
		Ok(name)
	}

	fn extern_fn(&mut self, x: &Extern) -> Result<(), String> {
		let op = x
			.intrinsic
			.ok_or_else(|| format!("extern `{}` has no implementation in the backend", x.name))?;
		let (ptys, rty) = peel_fn(&x.ty, x.arity);
		let mut params = Vec::new();
		for (i, t) in ptys.iter().enumerate() {
			params.push((format!("a{}", i), self.canon(t)?));
		}
		let ret = self.canon(&rty)?;
		let a = |i: usize| MAtom::Var(format!("a{}", i));
		let r = "r".to_string();
		let ret_r = |t: MTy, v: MValue| {
			MExpr::Let(r.clone(), t, v, Box::new(MExpr::Ret(MAtom::Var(r.clone()))))
		};
		// a closure over `free` running `body` when applied to world
		let action = |free: Vec<(String, MTy)>, body: MExpr| {
			MExpr::Let(
				"f".into(),
				ret.clone(),
				MValue::Lambda {
					param: ("w".into(), MTy::Unit),
					body: Box::new(body),
					free,
				},
				Box::new(MExpr::Ret(MAtom::Var("f".into()))),
			)
		};
		use Intrinsic::*;
		let body = match op {
			IAdd | ISub | NSub | IMul | IDiv | IMod | IEq | INeq | IGr | IGre | ILs | ILse
			| FAdd | FSub | FMul | FDiv | FEq | FNeq | FGr | FGre | FLs | FLse | ShowInt
			| ShowFloat | FloatRepr | IAnd | IOr | IXor | IShl | IShr | ISar | CharOrd
			| CharChr | IToF | FToI => ret_r(
				ret.clone(),
				MValue::Prim(op, (0..params.len()).map(a).collect()),
			),
			PutStr | PutStrLn => {
				let inner = ret_r(MTy::Unit, MValue::Prim(op, vec![a(0)]));
				action(vec![("a0".into(), params[0].1.clone())], inner)
			}
			GetLn => {
				let res = match &ret {
					MTy::Fn(_, b) => (**b).clone(),
					_ => MTy::Unit,
				};
				action(vec![], ret_r(res, MValue::Prim(GetLn, vec![])))
			}
			// the one value of `Unit`
			UnitVal => MExpr::Ret(MAtom::Unit),
			// Every runtime primitive is an `IO` action: building it has no effect, applying
			// the closure to the world token runs the C function.
			Rt(_) => {
				let res = match &ret {
					MTy::Fn(_, b) => (**b).clone(),
					_ => MTy::Unit,
				};
				let args = (0..params.len()).map(a).collect();
				action(params.clone(), ret_r(res, MValue::Prim(op, args)))
			}
			// Like a runtime primitive, but the C function takes scalars: structs and 64-bit
			// integers are taken apart here, so that strictness analysis and reference
			// counting see ordinary projections.
			Foreign(i) => {
				let mut decl = self.decls[i as usize].clone();
				// the address of a C variable or function
				if decl.global {
					self.foreign[i as usize] = Some(decl);
					ret_r(ret.clone(), MValue::Prim(op, vec![]))
				} else {
					let res = match &ret {
						MTy::Fn(_, b) => (**b).clone(),
						_ => MTy::Unit,
					};
					let mut pre = Vec::new();
					let mut args = Vec::new();
					for (k, c) in decl.params.iter_mut().enumerate() {
						let t = params[k].1.clone();
						match c {
							CTy::Callback(_) => {
								self.callback_entry(i as usize, c, &t)?;
								args.push(a(k));
							}
							CTy::Va(alts) => {
								let alts = alts.clone();
								let frame =
									self.variadic_frame(i as usize, &alts, &t, a(k), &mut pre)?;
								args.push(frame);
							}
							_ => self.flatten(c, a(k), &t, &mut pre, &mut args)?,
						}
					}
					self.resolve_tags(&mut decl.ret, &res)?;
					self.foreign[i as usize] = Some(decl);
					let call = ret_r(res, MValue::Prim(op, args));
					action(params.clone(), wrap_pre(pre, call))
				}
			}
			IoReturn => action(vec![("a0".into(), params[0].1.clone())], MExpr::Ret(a(0))),
			IoBind => {
				// `bind f m = \w -> let x = m w; g = f x in g w`
				let (fty, mty) = (params[0].1.clone(), params[1].1.clone());
				let (aty, gty, bty) = match (&fty, &ret) {
					(MTy::Fn(a, g), MTy::Fn(_, b)) => ((**a).clone(), (**g).clone(), (**b).clone()),
					_ => return Err("malformed instance of IO bind".into()),
				};
				let inner = MExpr::Let(
					"x".into(),
					aty,
					MValue::Apply(a(1), MAtom::Unit),
					Box::new(MExpr::Case(
						MAtom::Var("x".into()),
						vec![MArm {
							pat: MPat::Wild,
							body: MExpr::Let(
								"g".into(),
								gty,
								MValue::Apply(a(0), MAtom::Var("x".into())),
								Box::new(ret_r(
									bty,
									MValue::Apply(MAtom::Var("g".into()), MAtom::Unit),
								)),
							),
						}],
					)),
				);
				action(vec![("a0".into(), fty), ("a1".into(), mty)], inner)
			}
			SumLeft | SumRight => {
				let name = self.lang.item(if op == SumLeft {
					LangItem::SumLeft
				} else {
					LangItem::SumRight
				});
				ret_r(
					ret.clone(),
					MValue::Ctor {
						ctor: name.to_string(),
						payload: Some(a(0)),
					},
				)
			}
		};
		let caf = params.is_empty();
		self.out.push(MFunc {
			name: x.name.clone(),
			borrowed: vec![false; params.len()],
			params,
			ret,
			caf,
			body,
			span: Some(x.span),
		});
		Ok(())
	}

	fn func(&mut self, f: &Function) -> Result<(), String> {
		let mut fr = Frame::default();
		let mut params = Vec::new();
		for (p, t) in &f.params {
			let mt = self.canon(t)?;
			fr.tys.insert(p.clone(), mt.clone());
			params.push((p.clone(), mt));
		}
		let ret = self.canon(&f.ret)?;
		let body = self.expr(&mut fr, &f.body)?;
		let caf = params.is_empty();
		self.out.push(MFunc {
			name: f.name.clone(),
			borrowed: vec![false; params.len()],
			params,
			ret,
			caf,
			body: dce(body, false),
			span: Some(f.span),
		});
		Ok(())
	}

	fn fresh(&self, fr: &mut Frame, hint: &str) -> String {
		fr.n += 1;
		format!("%{}{}", hint, fr.n)
	}

	fn push_pre(&self, fr: &mut Frame, pre: &mut Pre, hint: &str, ty: MTy, v: MValue) -> MAtom {
		let x = self.fresh(fr, hint);
		fr.tys.insert(x.clone(), ty.clone());

		pre.push((x.clone(), ty, v));
		MAtom::Var(x)
	}

	fn expr(&mut self, fr: &mut Frame, e: &Expr) -> Result<MExpr, String> {
		match e {
			Expr::Let(x, ty, v, rest) => {
				let mut pre: Pre = Vec::new();
				let mt = self.canon(ty)?;
				let vr = self.value(fr, &mt, v, &mut pre)?;
				let tail = match vr {
					VR::Pap(p) => {
						fr.pap.insert(x.clone(), p);
						self.expr(fr, rest)?
					}
					VR::Val(mv) => {
						fr.tys.insert(x.clone(), mt.clone());
						let r = self.expr(fr, rest)?;
						MExpr::Let(x.clone(), mt, mv, Box::new(r))
					}
				};
				Ok(wrap_pre(pre, tail))
			}
			Expr::Halt(a) => {
				let mut pre: Pre = Vec::new();
				let m = self.atom(fr, a, &mut pre)?;
				Ok(wrap_pre(pre, MExpr::Ret(m)))
			}
			Expr::Case(a, arms) => {
				let mut pre: Pre = Vec::new();
				let ms = self.atom(fr, a, &mut pre)?;
				let mut out = Vec::new();
				// `SZ` is the Int test `0`; `SS` is every other value, so it must come last
				let mut ordered: Vec<&Arm> = arms.iter().collect();
				ordered.sort_by_key(|a| !matches!(&a.pat, CasePat::Ctor(t) if t == "SNat:SZ"));
				for arm in ordered {
					let (pat, ctor) = match &arm.pat {
						CasePat::Ctor(t) if t == "SNat:SZ" => (MPat::Int(0), None),
						CasePat::Ctor(t) if t == "SNat:SS" => (MPat::Wild, Some(t.clone())),
						CasePat::Wild => (MPat::Wild, None),
						CasePat::Lit(Literal::Int(n)) => (MPat::Int(*n), None),
						CasePat::Lit(Literal::Char(c)) => (MPat::Char(*c), None),
						CasePat::Lit(Literal::Float(x)) => (MPat::Float(*x), None),
						CasePat::Lit(other) => {
							return Err(format!("unsupported literal pattern {:?}", other));
						}
						CasePat::Ctor(t) => {
							(MPat::Ctor(bare(t).to_string()), Some(bare(t).to_string()))
						}
					};
					let saved = match (&ctor, known_key(a)) {
						(Some(c), Some(v)) => Some((v.clone(), fr.known.insert(v, c.clone()))),
						_ => None,
					};
					let body = self.expr(fr, &arm.body)?;
					if let Some((v, old)) = saved {
						match old {
							Some(o) => {
								fr.known.insert(v, o);
							}
							None => {
								fr.known.remove(&v);
							}
						}
					}
					out.push(MArm { pat, body });
				}
				Ok(wrap_pre(pre, MExpr::Case(ms, out)))
			}
		}
	}

	fn arity_of(&self, name: &str) -> Option<usize> {
		if let Some(f) = self.funcs.get(name) {
			Some(f.params.len())
		} else {
			self.externs.get(name).map(|x| x.arity)
		}
	}

	fn pap_for(&mut self, name: &str, ty: &Ty) -> Result<Pap, String> {
		let n = self
			.arity_of(name)
			.ok_or_else(|| format!("reference to unknown global `{}`", name))?;
		let conc = self.ti.norm(ty);
		let (ptys, ret) = peel_fn(&conc, n);
		if ptys.len() < n {
			return Err(format!(
				"`{}` takes {} argument(s) but is used at type {}",
				name,
				n,
				display_ty(&conc)
			));
		}
		Ok(Pap {
			func: name.to_string(),
			ptys,
			ret,
			args: Vec::new(),
		})
	}

	fn materialize(&mut self, fr: &mut Frame, p: Pap, pre: &mut Pre) -> Result<MAtom, String> {
		let ty = self.canon(&p.remaining_fn_ty())?;
		Ok(self.push_pre(
			fr,
			pre,
			"pap",
			ty,
			MValue::MakePap {
				func: p.func,
				args: p.args,
			},
		))
	}

	fn global_atom(
		&mut self,
		fr: &mut Frame,
		g: &str,
		ty: &Ty,
		pre: &mut Pre,
	) -> Result<MAtom, String> {
		let p = self.pap_for(g, ty)?;
		if p.ptys.is_empty() {
			// constant, reffed by calling its instance
			let rt = self.canon(&p.ret)?;
			return Ok(self.push_pre(
				fr,
				pre,
				"g",
				rt,
				MValue::Call {
					func: p.func,
					args: vec![],
				},
			));
		}
		self.materialize(fr, p, pre)
	}

	fn atom(&mut self, fr: &mut Frame, a: &Atom, pre: &mut Pre) -> Result<MAtom, String> {
		match a {
			Atom::Lit(Literal::Int(n)) => Ok(MAtom::Int(*n)),
			Atom::Lit(Literal::Float(x)) => Ok(MAtom::Float(*x)),
			Atom::Lit(Literal::Char(c)) => Ok(MAtom::Char(*c)),
			Atom::Lit(other) => Err(format!("unsupported literal atom {:?}", other)),
			Atom::Global(g, t) => self.global_atom(fr, g, t, pre),
			Atom::Method(m, _) => Err(format!(
				"unresolved class method `{}` reached the backend",
				m
			)),
			Atom::Var(n) => {
				if let Some(p) = fr.pap.get(n).cloned() {
					return self.materialize(fr, p, pre);
				}
				if fr.tys.contains_key(n) {
					return Ok(MAtom::Var(n.clone()));
				}
				Err(format!("internal: variable `{}` has no known type", n))
			}
		}
	}

	fn head(&mut self, fr: &mut Frame, f: &Atom, pre: &mut Pre) -> Result<Head, String> {
		match f {
			Atom::Global(g, t) => {
				let p = self.pap_for(g, t)?;
				if p.ptys.is_empty() {
					Ok(Head::Closure(self.global_atom(fr, g, t, pre)?))
				} else {
					Ok(Head::Pap(p))
				}
			}
			Atom::Var(n) => match fr.pap.get(n) {
				Some(p) => Ok(Head::Pap(p.clone())),
				None => Ok(Head::Closure(self.atom(fr, f, pre)?)),
			},
			_ => Err("a literal was applied as a function".into()),
		}
	}

	fn value(&mut self, fr: &mut Frame, mt: &MTy, v: &Value, pre: &mut Pre) -> Result<VR, String> {
		match v {
			Value::Atom(a) => match a {
				Atom::Var(n) if fr.pap.contains_key(n) => Ok(VR::Pap(fr.pap[n].clone())),
				Atom::Global(g, t) => {
					let p = self.pap_for(g, t)?;
					if p.ptys.is_empty() {
						Ok(VR::Val(MValue::Atom(self.atom(fr, a, pre)?)))
					} else {
						Ok(VR::Pap(p))
					}
				}
				_ => Ok(VR::Val(MValue::Atom(self.atom(fr, a, pre)?))),
			},
			Value::Lambda(p, pty, body) => {
				let pt = self.canon(pty)?;
				fr.tys.insert(p.clone(), pt.clone());
				let rt = match mt {
					MTy::Fn(_, r) => (**r).clone(),
					_ => return Err("a lambda has a non-function type".into()),
				};
				let _ = rt;
				let b = self.expr(fr, body)?;
				let mut names: BTreeSet<String> = fv_expr(&b);
				names.remove(p);
				let mut free = Vec::new();
				for n in names {
					let t = fr.tys.get(&n).cloned().ok_or_else(|| {
						format!("internal: captured variable `{}` has no type", n)
					})?;
					free.push((n, t));
				}
				Ok(VR::Val(MValue::Lambda {
					param: (p.clone(), pt),
					body: Box::new(b),
					free,
				}))
			}
			Value::App(f, a) => {
				let head = self.head(fr, f, pre)?;
				let ma = self.atom(fr, a, pre)?;
				match head {
					Head::Pap(mut p) => {
						p.args.push(ma);
						if p.args.len() == p.ptys.len() {
							Ok(VR::Val(MValue::Call {
								func: p.func,
								args: p.args,
							}))
						} else {
							Ok(VR::Pap(p))
						}
					}
					Head::Closure(mf) => Ok(VR::Val(MValue::Apply(mf, ma))),
				}
			}
			Value::Pair(a, b) => {
				let ma = self.atom(fr, a, pre)?;
				let mb = self.atom(fr, b, pre)?;
				Ok(VR::Val(MValue::Pair(ma, mb)))
			}
			Value::Proj(a, side) => {
				let ma = self.atom(fr, a, pre)?;
				Ok(VR::Val(MValue::Proj(ma, *side)))
			}
			Value::Ctor(tag, None) if tag == "SNat:SZ" => Ok(VR::Val(MValue::Atom(MAtom::Int(0)))),
			Value::Ctor(tag, Some(p)) if tag == "SNat:SS" => {
				let mp = self.atom(fr, p, pre)?;
				Ok(VR::Val(MValue::Prim(
					Intrinsic::IAdd,
					vec![mp, MAtom::Int(1)],
				)))
			}
			Value::Ctor(tag, payload) => {
				let pm = match payload {
					Some(a) => Some(self.atom(fr, a, pre)?),
					None => None,
				};
				Ok(VR::Val(MValue::Ctor {
					ctor: bare(tag).to_string(),
					payload: pm,
				}))
			}
			Value::Unwrap(a) => {
				let ma = self.atom(fr, a, pre)?;
				let ctor = known_key(a)
					.and_then(|k| fr.known.get(&k).cloned())
					.ok_or_else(|| {
						"internal: `unwrap` of a value whose constructor is not known".to_string()
					})?;
				if ctor == "SNat:SS" {
					return Ok(VR::Val(MValue::Prim(
						Intrinsic::ISub,
						vec![ma, MAtom::Int(1)],
					)));
				}
				Ok(VR::Val(MValue::Unwrap(ma, ctor)))
			}
			Value::Str(s) => Ok(VR::Val(MValue::Str(s.clone()))),
			Value::Fail(m) => Ok(VR::Val(MValue::Fail(m.clone()))),
		}
	}
}

/// What `Frame::known` is keyed by. The optimizer can inline a global into a `case`
/// scrutinee, so a global that was matched is as good as a variable for a later `unwrap`.
/// (`@` cannot start a variable name, so the two never collide.)
fn known_key(a: &Atom) -> Option<String> {
	match a {
		Atom::Var(n) => Some(n.clone()),
		Atom::Global(g, _) => Some(format!("@{}", g)),
		_ => None,
	}
}

#[allow(dead_code)]
fn _side(_: Side) {}
