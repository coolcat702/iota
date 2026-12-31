//! Parse program file to AST

use std::collections::HashMap;
use std::fmt;
use std::fs;
use std::path::Path;

use crate::diag::Diagnostic;
use ariadne::{Cache, Source};
use logos::Logos;
use serde::Serialize;

pub struct SourceRegistry {
	sources: Vec<(String, String)>,
	cache: HashMap<usize, Source>,
}

impl Default for SourceRegistry {
	fn default() -> Self {
		Self {
			sources: Vec::new(),
			cache: HashMap::new(),
		}
	}
}

impl SourceRegistry {
	pub fn new() -> Self {
		Self::default()
	}

	pub fn add(&mut self, filename: impl Into<String>, content: impl Into<String>) -> usize {
		let id = self.sources.len();
		self.sources.push((filename.into(), content.into()));
		id
	}

	pub fn load_file(&mut self, path: impl AsRef<Path>) -> std::io::Result<(usize, String)> {
		let path = path.as_ref();
		let content = fs::read_to_string(path)?;
		let filename = path.to_string_lossy().into_owned();
		let id = self.add(filename, content.clone());
		Ok((id, content))
	}

	/// how many sources are loaded (ids are `0..len()`)
	pub fn len(&self) -> usize {
		self.sources.len()
	}

	#[allow(unused)]
	pub fn filename(&self, id: usize) -> &str {
		self.sources
			.get(id)
			.map(|(f, _)| f.as_str())
			.unwrap_or("<unknown>")
	}

	pub fn content(&self, id: usize) -> &str {
		self.sources.get(id).map(|(_, c)| c.as_str()).unwrap_or("")
	}
}

impl Cache<usize> for SourceRegistry {
	type Storage = String;

	fn fetch(&mut self, id: &usize) -> Result<&Source<Self::Storage>, impl fmt::Debug> {
		if !self.cache.contains_key(id) {
			let content = self
				.sources
				.get(*id)
				.map(|(_, c)| c.clone())
				.unwrap_or_default();
			self.cache.insert(*id, Source::from(content));
		}
		Ok::<_, String>(&self.cache[id])
	}

	fn display<'a>(&self, id: &'a usize) -> Option<impl fmt::Display + 'a> {
		self.sources.get(*id).map(|(filename, _)| filename.clone())
	}
}

fn decode_escapes(s: &str) -> String {
	let mut out = String::with_capacity(s.len());
	let mut chars = s.chars().peekable();
	while let Some(c) = chars.next() {
		if c != '\\' {
			out.push(c);
			continue;
		}
		match chars.next() {
			Some('n') => out.push('\n'),
			Some('t') => out.push('\t'),
			Some('r') => out.push('\r'),
			Some('0') => out.push('\0'),
			Some('e') => out.push('\x1b'), // ESC, for ANSI escape sequences
			Some('a') => out.push('\x07'),
			// \xHH: exactly two hex digits
			Some('x') => {
				let hex: String = (0..2)
					.filter_map(|_| chars.next_if(|c| c.is_ascii_hexdigit()))
					.collect();
				match (hex.len() == 2)
					.then(|| u32::from_str_radix(&hex, 16).ok())
					.flatten()
				{
					Some(v) => out.push(char::from_u32(v).unwrap_or('\u{FFFD}')),
					None => {
						out.push('x');
						out.push_str(&hex);
					}
				}
			}
			// \u{H...}: any Unicode scalar value
			Some('u') if chars.peek() == Some(&'{') => {
				chars.next();
				let mut hex = String::new();
				while let Some(h) = chars.next_if(|c| c.is_ascii_hexdigit()) {
					hex.push(h);
				}
				let closed = chars.next_if_eq(&'}').is_some();
				match u32::from_str_radix(&hex, 16)
					.ok()
					.filter(|_| closed && !hex.is_empty())
				{
					Some(v) => out.push(char::from_u32(v).unwrap_or('\u{FFFD}')),
					None => out.push('\u{FFFD}'),
				}
			}
			Some('\\') => out.push('\\'),
			Some('\'') => out.push('\''),
			Some('"') => out.push('"'),
			Some(other) => out.push(other),
			None => out.push('\\'),
		}
	}
	out
}

#[derive(Logos, Debug, PartialEq, Clone)]
enum Token {
	#[regex(r"(?:\.\.?/)+[a-zA-Z][a-zA-Z0-9_\-./]*|[a-zA-Z][a-zA-Z0-9_\-./]*", |lex| lex.slice().to_string())]
	Ident(String),

	#[token("let")]
	Let,
	#[token("in")]
	In,
	#[token(";")]
	Semi,
	#[token("class")]
	Class,
	#[token("instance")]
	Instance,
	#[token("module")]
	Module,
	#[token("import")]
	Import,
	#[token("export")]
	Export,
	#[token("?")]
	Question,
	#[token("&")]
	Amp,
	#[token("$")]
	Dollar,
	#[token("@")]
	At,
	#[token("|=")]
	Models,
	#[token(":")]
	Colon,
	#[token("=")]
	Eq,
	#[token("->")]
	Arrow,
	#[token("*")]
	Star,
	#[token("+")]
	Plus,
	#[token("~")]
	Tilde,
	#[token(",")]
	Comma,
	#[token("_")]
	Underscore,

	#[regex(r#""([^"\\]|\\.)*""#, |lex| {
        let slice = lex.slice();
        decode_escapes(&slice[1..slice.len()-1])
    })]
	StringLit(String),

	#[regex(r"[-+]?[0-9]+", |lex| lex.slice().parse::<i32>().map_err(|_| ()))]
	IntLit(i32),

	// An unsigned literal too long for the common case. Value positions accept it only if
	// it fits an i32; type positions read it as u64
	#[regex(r"[0-9]{10,}", priority = 3)]
	WideLit,

	#[regex(r"[-+]?[0-9]*(?:\.[0-9]+)", |lex| lex.slice().parse::<f64>().unwrap())]
	FloatLit(f64),

	#[regex(r"'(\\x[0-9a-fA-F]{2}|\\u\{[0-9a-fA-F]+\}|\\.|[^'\\])'", |lex| {
        let slice = lex.slice();
        let inner = &slice[1..slice.len() - 1];
        decode_escapes(inner).chars().next().unwrap_or_default()
    })]
	CharLit(char),

	#[token("[]")]
	Nil,
	#[token("<")]
	LAngle,
	#[token(">")]
	RAngle,
	#[token("[")]
	LBracket,
	#[token("]")]
	RBracket,
	#[token("(")]
	LParen,
	#[token(")")]
	RParen,

	#[regex(r"#.*?\n", logos::skip)]
	Comment,
	#[regex(r"[ \t\n\r\f]+", logos::skip)]
	Whitespace,
}

impl fmt::Display for Token {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		match self {
			Token::Ident(s) => write!(f, "Identifier '{}'", s),
			Token::Let => write!(f, "Keyword 'let'"),
			Token::In => write!(f, "Keyword 'in'"),
			Token::Semi => write!(f, "Symbol ';'"),
			Token::Class => write!(f, "Keyword 'class'"),
			Token::Instance => write!(f, "Keyword 'instance'"),
			Token::Module => write!(f, "Keyword 'module'"),
			Token::Import => write!(f, "Keyword 'import'"),
			Token::Export => write!(f, "Keyword 'export'"),
			Token::Question => write!(f, "Symbol '?'"),
			Token::Amp => write!(f, "Symbol '&'"),
			Token::Dollar => write!(f, "Symbol '$'"),
			Token::At => write!(f, "Symbol '@'"),
			Token::Models => write!(f, "Symbol '|='"),
			Token::Colon => write!(f, "Symbol ':'"),
			Token::Eq => write!(f, "Symbol '='"),
			Token::Arrow => write!(f, "Symbol '->'"),
			Token::Star => write!(f, "Symbol '*'"),
			Token::Plus => write!(f, "Symbol '+'"),
			Token::Tilde => write!(f, "Symbol '~'"),
			Token::LAngle => write!(f, "Symbol '<'"),
			Token::RAngle => write!(f, "Symbol '>'"),
			Token::Comma => write!(f, "Symbol ','"),
			Token::Underscore => write!(f, "Symbol '_'"),
			Token::StringLit(s) => write!(f, "String Literal \"{}\"", s),
			Token::IntLit(n) => write!(f, "Integer Literal {}", n),
			Token::WideLit => write!(f, "Integer Literal"),
			Token::FloatLit(x) => write!(f, "Float Literal {}", x),
			Token::CharLit(c) => write!(f, "Character Literal {}", c),
			Token::Nil => write!(f, "Nil"),
			Token::LBracket => write!(f, "Symbol '['"),
			Token::RBracket => write!(f, "Symbol ']'"),
			Token::LParen => write!(f, "Symbol '('"),
			Token::RParen => write!(f, "Symbol ')'"),
			Token::Whitespace => write!(f, "Whitespace"),
			Token::Comment => write!(f, "Comment"),
		}
	}
}

#[derive(Debug, Clone, Copy)]
pub struct Span {
	pub source_id: usize,
	pub start: usize,
	pub end: usize,
}

impl Span {
	pub fn new(source_id: usize, start: usize, end: usize) -> Self {
		Self {
			source_id,
			start,
			end,
		}
	}

	pub fn synthetic(source_id: usize) -> Self {
		Self {
			source_id,
			start: 0,
			end: 0,
		}
	}
}

impl ariadne::Span for Span {
	type SourceId = usize;

	fn source(&self) -> &usize {
		&self.source_id
	}

	fn start(&self) -> usize {
		self.start
	}

	fn end(&self) -> usize {
		self.end
	}
}

#[derive(Serialize, Debug, Clone)]
#[serde(transparent)]
pub struct Spanned<T> {
	pub item: T,
	#[serde(skip)]
	pub span: Span,
}

#[derive(Serialize, Debug, Clone)]
pub enum TopLevel {
	Module(Spanned<String>, Vec<Spanned<TopLevel>>),
	ImportFile(String),
	ImportUnqualified(Qualified),
	ImportAlias(Spanned<Qualified>, Spanned<Qualified>),
	Import(Qualified),
	Export(Qualified),
	Binding(Binding),
	TypeDef(
		Spanned<Qualified>,
		Vec<Spanned<String>>,
		Spanned<Type>,
		TypeHeader,
	),
	/// `class Name (param : Super, ...) |= methods ;`: the name, the parameter, the superclasses
	/// of the parameter (`(m : Applicative)`), the methods
	ClassDef(
		Spanned<String>,
		Vec<Spanned<String>>,
		Vec<Spanned<String>>,
		Vec<Spanned<Binding>>,
	),
	Instance(Spanned<String>, Vec<Spanned<Type>>, Vec<Spanned<Binding>>),
}

/// what a class declaration is made of: its name, parameters, superclasses and methods
type ClassParts = (
	Spanned<String>,
	Vec<Spanned<String>>,
	Vec<Spanned<String>>,
	Vec<Spanned<Binding>>,
);

#[derive(PartialEq, Eq, Serialize, Debug, Clone, Hash)]
pub struct Qualified(pub Vec<String>);

fn qualified_string(s: Spanned<String>) -> Spanned<Qualified> {
	let Spanned { item, span } = s;
	Spanned {
		item: Qualified(item.split(":").map(|s| s.to_string()).collect()),
		span,
	}
}

#[derive(Serialize, Debug, Clone)]
pub enum Expr {
	Qualified(Qualified),
	Literal(Literal),
	Fn(Spanned<String>, Box<Spanned<Expr>>),
	App(Box<Spanned<Expr>>, Box<Spanned<Expr>>),
	Match(Vec<(Vec<Spanned<Pattern>>, Spanned<Expr>)>),
	Product(Box<Spanned<Expr>>, Box<Spanned<Expr>>),
	/// `_` as an expression: an inferred term.
	Hole,
	/// A type in term position: `Int -> Int`, `(n : Nat) -> Vec n a`, `A + B`. Types are terms.
	Type(Box<Spanned<Type>>),
	/// `[name = e]` as an argument: passes the implicit parameter `name` of the function it is
	/// applied to, instead of leaving it to unification. Only the parser makes one, and only in
	/// an argument position (`B [as = [Int, Int]] id add`).
	Named(Spanned<String>, Box<Spanned<Expr>>),
	/// `let x = e in body`, or `let x : T = e in body`: a local definition. The body (and the
	/// types in it) sees the value, not only its type.
	Let(
		Spanned<String>,
		Option<Box<Spanned<Type>>>,
		Box<Spanned<Expr>>,
		Box<Spanned<Expr>>,
	),
}

#[derive(Serialize, Debug, Clone)]
pub struct Binding {
	pub name: Spanned<String>,
	pub constraints: Vec<Spanned<Constraint>>,
	pub typ: Spanned<Type>,
	pub value: Option<Spanned<Expr>>,
	pub with_clauses: Vec<Spanned<Binding>>,
	/// `extern "library" "symbol"` before the `let`; `value` is then `None`
	pub foreign: Option<ForeignLink>,
}

/// One `let` or `&` member before we know whether it belongs to a normal group or a data
/// declaration. `has_eq` is false only for a constructor signature `& C : T`.
struct RawMember {
	name: Spanned<String>,
	constraints: Vec<Spanned<Constraint>>,
	typ: Option<Spanned<Type>>,
	value: Option<Spanned<Expr>>,
	has_eq: bool,
	span: Span,
}

/// Where a foreign declaration is implemented.
#[derive(Serialize, Debug, Clone)]
pub struct ForeignLink {
	pub lib: Spanned<String>,
	pub symbol: Spanned<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct Constraint {
	pub type_var: Spanned<String>,
	pub class_names: Vec<Spanned<String>>,
	/// `(0 n : Nat)`: the quantity prefix of a binder. `Omega` when omitted.
	pub quantity: Quantity,
	/// `(f : Type -> Type)`: a kind written out in full. A bare `(n : Nat)` is stored in
	/// `class_names`, because the parser cannot tell a class from a promoted data type; the
	/// kind checker decides
	pub kind: Option<KindAst>,
}

/// How many times a binder may be used at run time. `One` is reserved.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum Quantity {
	Zero,
	One,
	Omega,
}

/// A kind as written in source: `Type`, a promoted data type, `K1 -> K2`, or any other type
/// (`(l : List Int)`, `(xs : Vec n a)`), which is then the binder's type as it stands.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum KindAst {
	Type,
	Data(String),
	Arrow(Box<KindAst>, Box<KindAst>),
	/// a type that is not just a kind or a class name. It may mention the binders before it.
	Term(TypeAnn),
}

/// A full type written as a binder's annotation. Wrapped so that `KindAst` keeps its `Eq`
/// (`Type` has none): two annotations are equal when they were parsed from the same text.
#[derive(Debug, Clone, Serialize)]
#[serde(transparent)]
pub struct TypeAnn(pub Box<Spanned<Type>>);

impl PartialEq for TypeAnn {
	fn eq(&self, other: &Self) -> bool {
		format!("{:?}", self.0) == format!("{:?}", other.0)
	}
}

impl Eq for TypeAnn {}

/// The parts of a `type` declaration header that the old grammar had no room for:
/// `type Vec (n : Nat) a : Type = ...`. Parallel to the declaration's parameter list.
#[derive(Debug, Clone, Default, Serialize)]
pub struct TypeHeader {
	pub param_kinds: Vec<Option<KindAst>>,
	pub param_quantities: Vec<Quantity>,
	pub result_kind: Option<KindAst>,
	/// `extern type T;`: a type with no values, naming what a foreign pointer points to
	pub opaque: bool,
}

#[allow(unused)]
#[derive(Debug, Clone, PartialEq, Serialize)]
pub enum Literal {
	Nil,
	Int(i32),
	Float(f64),
	Char(char),
	String(String),
	Constructor(Qualified),
}

#[derive(Debug, Clone, Serialize)]
pub enum Pattern {
	Hole,
	Variable(String),
	Literal(Literal),
	Constructor(Spanned<Qualified>, Box<Spanned<Pattern>>),
	Product(Box<Spanned<Pattern>>, Box<Spanned<Pattern>>),
	Left(Box<Spanned<Pattern>>),
	Right(Box<Spanned<Pattern>>),
	And(Vec<Spanned<Pattern>>),
}

#[derive(Debug, Clone, Serialize)]
pub enum Type {
	Unit,
	Int,
	Float,
	Char,
	Var(String),
	Fn(Box<Spanned<Type>>, Box<Spanned<Type>>),
	Sum(Box<Spanned<Type>>, Box<Spanned<Type>>),
	Product(Box<Spanned<Type>>, Box<Spanned<Type>>),
	App(Box<Spanned<Type>>, Box<Spanned<Type>>),
	/// An unsigned type-level number, `Vec 3 a`.
	Lit(u64),
	/// `_` in a type-level `@ ?` pattern.
	Hole,
	/// `(q x : A) -> B`: dependent function.
	Pi(Quantity, String, Box<Spanned<Type>>, Box<Spanned<Type>>),
	/// `(q x : A) * B`: dependent pair.
	Sigma(Quantity, String, Box<Spanned<Type>>, Box<Spanned<Type>>),
	/// A constructor with an explicit result type: `IntLit Int : Expr Int`.
	Annot(Box<Spanned<Type>>, Box<Spanned<Type>>),
	/// The clauses of a type-level function: `@ ? p1, p2 -> rhs ? ... ;`.
	#[allow(dead_code)]
	Match(Vec<(Vec<Spanned<Type>>, Spanned<Type>)>),
	/// A term in type position: a lambda, `@ ?`, a char/string/float literal, a list.
	/// Types are terms.
	Term(Box<Spanned<Expr>>),
}

#[derive(Serialize, Debug, Clone)]
pub struct Program(pub Vec<Spanned<TopLevel>>);

/// Reinterpret an expression as a type, using the type node wherever one exists
/// (names, applications, products, unsigned numbers, `_`); anything else is embedded
/// as `Type::Term`.
pub fn expr_to_type(e: Spanned<Expr>) -> Spanned<Type> {
	let span = e.span;
	let item = match e.item {
		Expr::Type(t) => return *t,
		Expr::Qualified(q) => match q.0.as_slice() {
			[n] if n == "Int" => Type::Int,
			[n] if n == "Float" => Type::Float,
			[n] if n == "Char" => Type::Char,
			[n] if n == "Unit" => Type::Unit,
			_ => Type::Var(q.0.join(":")),
		},
		Expr::App(f, a) => Type::App(Box::new(expr_to_type(*f)), Box::new(expr_to_type(*a))),
		Expr::Product(a, b) => {
			Type::Product(Box::new(expr_to_type(*a)), Box::new(expr_to_type(*b)))
		}
		Expr::Literal(Literal::Int(n)) if n >= 0 => Type::Lit(n as u64),
		Expr::Hole => Type::Hole,
		other => Type::Term(Box::new(Spanned { item: other, span })),
	};
	Spanned { item, span }
}

fn type_expr(t: Spanned<Type>) -> Spanned<Expr> {
	let span = t.span;
	Spanned {
		item: Expr::Type(Box::new(t)),
		span,
	}
}

// The two value-level infix operators that may be written without operands.
#[derive(Clone, Copy, PartialEq, Eq)]
enum InfixOp {
	// `~`, function composition. Binds just below application.
	Compose,
	// `*`, pairing. Binds just below `~`.
	Product,
}

impl InfixOp {
	fn token(self) -> Token {
		match self {
			InfixOp::Compose => Token::Tilde,
			InfixOp::Product => Token::Star,
		}
	}

	fn symbol(self) -> &'static str {
		match self {
			InfixOp::Compose => "~",
			InfixOp::Product => "*",
		}
	}

	// The Prelude function that the bare operator stands for.
	fn function(self) -> &'static str {
		match self {
			InfixOp::Compose => "B",
			InfixOp::Product => "pair",
		}
	}
}

struct Parser {
	tokens: Vec<Spanned<Token>>,
	pos: usize,
	debug: bool,
	source_id: usize,
	src: String,
	failed: bool,
	diags: Vec<Diagnostic>,
}

pub fn parse(
	registry: &mut SourceRegistry,
	source_id: usize,
	debug: bool,
) -> Result<Program, Vec<Diagnostic>> {
	let src = registry.content(source_id).to_owned();
	let mut parser = Parser::new(src, source_id, debug);
	match parser.parse(registry) {
		Some(program) => {
			#[cfg(test)]
			dump_ast(registry.filename(source_id), &program);
			let mut diags = Vec::new();
			exports_need_types(&program.0, &mut diags);
			if diags.is_empty() {
				Ok(program)
			} else {
				Err(diags)
			}
		}
		None => {
			if parser.diags.is_empty() {
				parser
					.diags
					.push(Diagnostic::error("the file could not be parsed", None));
			}
			Err(parser.diags)
		}
	}
}

/// An exported binding is part of the module's interface, so its type is written out: a
/// change to its body must not silently change what importers see.
fn exports_need_types(items: &[Spanned<TopLevel>], diags: &mut Vec<Diagnostic>) {
	let exported: Vec<&str> = items
		.iter()
		.filter_map(|it| match &it.item {
			TopLevel::Export(q) => q.0.last().map(String::as_str),
			_ => None,
		})
		.collect();
	for it in items {
		match &it.item {
			TopLevel::Module(_, body) => exports_need_types(body, diags),
			TopLevel::Binding(b)
				if matches!(b.typ.item, Type::Hole) && exported.contains(&b.name.item.as_str()) =>
			{
				diags.push(
					Diagnostic::error(
						format!(
							"`{}` is exported, so its type must be written out",
							b.name.item
						),
						Some(b.name.span),
					)
					.with_help(format!(
						"add `: Type` after the name: `let {} : ... = ...`",
						b.name.item
					)),
				);
			}
			_ => {}
		}
	}
}

/// Test-only: with AST_DUMP_DIR set, write each parsed file's AST (spans removed) as JSON.
/// Used to diff the whole repo's ASTs before and after a grammar change.
#[cfg(test)]
fn dump_ast(filename: &str, program: &Program) {
	if let Ok(dir) = std::env::var("AST_DUMP_DIR") {
		let name: String = filename
			.chars()
			.map(|c| {
				if c.is_ascii_alphanumeric() || c == '.' {
					c
				} else {
					'_'
				}
			})
			.collect();
		let _ = std::fs::create_dir_all(&dir);
		if let Ok(json) = serde_json::to_string_pretty(program) {
			let _ = std::fs::write(format!("{dir}/{name}.json"), json);
		}
	}
}

#[allow(unused)]
pub fn parse_file(
	registry: &mut SourceRegistry,
	path: impl AsRef<Path>,
) -> std::io::Result<Result<Program, Vec<Diagnostic>>> {
	let (source_id, _) = registry.load_file(path)?;
	Ok(parse(registry, source_id, false))
}

fn lexer_error(span: Span, msg: &str) -> Diagnostic {
	Diagnostic::error(format!("Lex error: {}", msg), Some(span)).with_label("Invalid token")
}

impl Parser {
	fn new(src: String, source_id: usize, debug: bool) -> Self {
		Self {
			tokens: Vec::new(),
			pos: 0,
			source_id,
			debug,
			src,
			failed: false,
			diags: Vec::new(),
		}
	}

	fn lex(&mut self, _registry: &mut SourceRegistry) {
		let mut lexer = Token::lexer(&self.src);
		while let Some(tok) = lexer.next() {
			let Ok(tok) = tok else {
				let span = Span::new(self.source_id, lexer.span().start, lexer.span().end);
				let invalid_text = lexer.slice();
				self.failed = true;
				self.diags.push(lexer_error(
					span,
					&format!("Invalid characters: '{}'", invalid_text),
				));
				return;
			};
			let span = Span::new(self.source_id, lexer.span().start, lexer.span().end);
			self.tokens.push(Spanned { item: tok, span });
		}
	}

	fn parse(&mut self, registry: &mut SourceRegistry) -> Option<Program> {
		self.lex(registry);

		if self.debug {
			eprintln!(
				"[parse] Tokens: {:#?}",
				self.tokens
					.iter()
					.map(|x| x.item.clone())
					.collect::<Vec<_>>()
			);
		}

		let mut top_levels = Vec::new();

		let first_item = self.parse_top_level(registry)?;
		match &first_item.item {
			TopLevel::Module(_, _) => {}
			_ => {
				self.error(
					registry,
					"File must start with a module declaration",
					first_item.span,
				);
			}
		}
		top_levels.push(first_item);

		while self.pos < self.tokens.len() {
			let item = self.parse_top_level(registry)?;
			top_levels.push(item);
		}
		if self.failed {
			None
		} else {
			Some(Program(top_levels))
		}
	}
}

#[allow(unused)]
impl Program {
	pub fn json(&self) -> Result<String, serde_json::Error> {
		serde_json::to_string(self)
	}

	pub fn json_pretty(&self) -> Result<String, serde_json::Error> {
		serde_json::to_string_pretty(self)
	}
}

impl Parser {
	fn span_at_pos(&self) -> Span {
		self.peek()
			.map(|t| t.span)
			.unwrap_or_else(|| Span::new(self.source_id, self.pos, self.pos + 1))
	}

	fn peek(&self) -> Option<&Spanned<Token>> {
		self.tokens.get(self.pos)
	}

	fn peek_at(&self, offset: usize) -> Option<&Spanned<Token>> {
		self.tokens.get(self.pos.saturating_add(offset))
	}

	fn next_is(&self, is: &Token) -> bool {
		self.peek().map(|t| &t.item == is).unwrap_or(false)
	}

	fn nth_is(&self, n: usize, is: &Token) -> bool {
		self.peek_at(n).map(|t| &t.item == is).unwrap_or(false)
	}

	fn skip(&mut self) {
		self.pos += 1;
	}

	fn eat(&mut self, registry: &mut SourceRegistry, expected: &Token) -> Option<Span> {
		self.debug_print("eat");
		let tok = match self.peek() {
			Some(t) => t.clone(),
			None => {
				let eof_span = Span::new(self.source_id, self.pos, self.pos + 1);
				self.error(
					registry,
					&format!("Expected {}, got EOF", expected),
					eof_span,
				);
				return None;
			}
		};

		if &tok.item == expected {
			self.skip();
			Some(tok.span)
		} else {
			self.error(
				registry,
				&format!("Expected {}, got {}", expected, tok.item),
				tok.span,
			);
			None
		}
	}

	fn error(&mut self, registry: &mut SourceRegistry, msg: &str, span: Span) {
		self.failed = true;
		let _ = registry;
		self.diags.push(Diagnostic::error(msg, Some(span)));
	}

	fn debug_print(&self, message: &str) -> Option<()> {
		if self.debug {
			eprintln!("[parse] {} at {} {}", message, self.pos, self.peek()?.item);
		}
		Some(())
	}
}

impl Parser {
	fn parse_ident(&mut self, registry: &mut SourceRegistry) -> Option<Spanned<String>> {
		let tok = self.peek()?.clone();
		match tok.item {
			Token::Ident(name) => {
				self.skip();
				Some(Spanned {
					item: name,
					span: tok.span,
				})
			}
			t => {
				self.error(
					registry,
					&format!("Expected identifier, got {:?}", t),
					tok.span,
				);
				None
			}
		}
	}

	fn parse_expr_with_parens(&mut self, registry: &mut SourceRegistry) -> Option<Spanned<Expr>> {
		self.debug_print("parse expr with parens");
		if self.next_is(&Token::LParen) {
			self.eat(registry, &Token::LParen);
			let expr = self.parse_expr(registry)?;
			self.eat(registry, &Token::RParen);
			return Some(expr);
		}
		self.parse_expr(registry)
	}

	// A Prelude function by its fully qualified name, which a local binding cannot shadow.
	fn prelude_var(name: &str, span: Span) -> Spanned<Expr> {
		Spanned {
			item: Expr::Qualified(Qualified(vec!["Prelude".to_string(), name.to_string()])),
			span,
		}
	}

	fn app(func: Spanned<Expr>, arg: Spanned<Expr>, span: Span) -> Spanned<Expr> {
		Spanned {
			item: Expr::App(Box::new(func), Box::new(arg)),
			span,
		}
	}

	fn parse_top_level(&mut self, registry: &mut SourceRegistry) -> Option<Spanned<TopLevel>> {
		self.debug_print("parse top level");
		let start = self.span_at_pos();
		match self.peek().map(|t| &t.item) {
			Some(Token::Module) => self.parse_module(registry),
			Some(Token::Import) => {
				let imp = self.parse_import(registry)?;
				Some(Spanned {
					item: imp.item,
					span: Span::new(self.source_id, start.start, imp.span.end),
				})
			}
			Some(Token::Export) => {
				let item = self.parse_export(registry)?;
				Some(Spanned {
					item: item.item,
					span: Span::new(self.source_id, start.start, item.span.end),
				})
			}
			Some(Token::Let) => self.parse_let_group(registry),
			// `extern` is only special here, where an identifier is otherwise an error
			Some(Token::Ident(word)) if word == "extern" => self.parse_extern(registry),
			Some(Token::Class) => self.parse_class_def(registry).map(
				|Spanned {
				     item: (name, generics, supers, bindings),
				     span,
				 }| Spanned {
					item: TopLevel::ClassDef(name, generics, supers, bindings),
					span,
				},
			),
			Some(Token::Instance) => self.parse_instance(registry).map(
				|Spanned {
				     item: (name, type_args, bindings),
				     span,
				 }| Spanned {
					item: TopLevel::Instance(name, type_args, bindings),
					span,
				},
			),
			Some(found) => {
				let span = self.span_at_pos();
				self.error(
					registry,
					&format!("Expected top-level expression, found {}", found),
					span,
				);
				None
			}
			None => {
				let span = self.span_at_pos();
				self.error(registry, "Expected top-level expression", span);
				None
			}
		}
	}

	/// `extern "library" "symbol" let name : Type = _;`
	fn parse_extern(&mut self, registry: &mut SourceRegistry) -> Option<Spanned<TopLevel>> {
		let start = self.span_at_pos();
		self.skip();
		let mut string = |p: &mut Self, what: &str| match p.peek().cloned() {
			Some(Spanned {
				item: Token::StringLit(s),
				span,
			}) => {
				p.skip();
				Some(Spanned { item: s, span })
			}
			_ => {
				let span = p.span_at_pos();
				p.error(
					registry,
					&format!("Expected the {what} name as a string: extern \"library\" \"symbol\""),
					span,
				);
				None
			}
		};
		let lib = string(self, "library")?;
		let symbol = string(self, "symbol")?;
		let mut binding = self.parse_binding(registry, false, false)?;
		if binding.item.value.is_some() || !binding.item.with_clauses.is_empty() {
			self.error(
				registry,
				"a foreign declaration has no body: write `= _;`",
				binding.item.name.span,
			);
			return None;
		}
		binding.item.foreign = Some(ForeignLink { lib, symbol });
		Some(Spanned {
			item: TopLevel::Binding(binding.item),
			span: Span::new(self.source_id, start.start, binding.span.end),
		})
	}

	fn parse_module(&mut self, registry: &mut SourceRegistry) -> Option<Spanned<TopLevel>> {
		let start = self.peek().unwrap().span;
		self.eat(registry, &Token::Module)?;
		let name = self.parse_ident(registry)?;
		self.eat(registry, &Token::Models)?;

		let mut body = Vec::new();
		while self.pos < self.tokens.len() && !self.next_is(&Token::Semi) {
			let item = self.parse_top_level(registry)?;
			body.push(item);
		}
		if self.next_is(&Token::Semi) {
			self.eat(registry, &Token::Semi)?;
		}

		let end = body.last().map(|t| t.span.end).unwrap_or(start.end);
		Some(Spanned {
			item: TopLevel::Module(name, body),
			span: Span::new(self.source_id, start.start, end),
		})
	}

	/// A top-level `let` group. A bodyless `& Ctor : type` member makes it a data
	/// declaration and lowers it to the existing `TypeDef` AST; otherwise it is a normal
	/// binding with `&` helper clauses.
	fn parse_let_group(&mut self, registry: &mut SourceRegistry) -> Option<Spanned<TopLevel>> {
		let start = self.peek()?.span;
		let head = self.parse_raw_member(registry, true, false)?;
		let mut members = Vec::new();
		while self.next_is(&Token::Amp) {
			members.push(self.parse_raw_member(registry, false, true)?);
		}
		let semi = self.eat(registry, &Token::Semi)?;
		let span = Span::new(self.source_id, start.start, semi.end);

		if members.iter().any(|m| !m.has_eq) {
			return self.build_data_decl(registry, head, members, span);
		}

		let typ = head.typ.unwrap_or_else(|| Spanned {
			item: Type::Hole,
			span: head.name.span,
		});
		let mut with_clauses = Vec::new();
		for m in members {
			let mt = m.typ.unwrap_or_else(|| Spanned {
				item: Type::Hole,
				span: m.name.span,
			});
			with_clauses.push(Spanned {
				item: Binding {
					name: m.name,
					constraints: m.constraints,
					typ: mt,
					value: m.value,
					with_clauses: Vec::new(),
					foreign: None,
				},
				span: m.span,
			});
		}
		Some(Spanned {
			item: TopLevel::Binding(Binding {
				name: head.name,
				constraints: head.constraints,
				typ,
				value: head.value,
				with_clauses,
				foreign: None,
			}),
			span,
		})
	}

	fn parse_raw_member(
		&mut self,
		registry: &mut SourceRegistry,
		is_head: bool,
		is_with: bool,
	) -> Option<RawMember> {
		let start = self.peek()?.span;
		if is_with {
			self.eat(registry, &Token::Amp)?;
		} else {
			self.eat(registry, &Token::Let)?;
		}
		let name = self.parse_ident(registry)?;
		let mut constraints = Vec::new();
		let typ = if self.next_is(&Token::Colon) {
			self.eat(registry, &Token::Colon)?;
			Some(self.parse_signature(registry, &mut constraints)?)
		} else {
			None
		};
		let (value, has_eq) = if is_head {
			self.eat(registry, &Token::Eq)?;
			(self.parse_raw_value(registry)?, true)
		} else if self.next_is(&Token::Eq) {
			self.eat(registry, &Token::Eq)?;
			(self.parse_raw_value(registry)?, true)
		} else {
			(None, false)
		};
		let end = self.peek().map(|t| t.span).unwrap_or(start).end;
		Some(RawMember {
			name,
			constraints,
			typ,
			value,
			has_eq,
			span: Span::new(self.source_id, start.start, end),
		})
	}

	fn parse_raw_value(&mut self, registry: &mut SourceRegistry) -> Option<Option<Spanned<Expr>>> {
		if self.next_is(&Token::At) && !self.nth_is(1, &Token::Question) {
			return Some(Some(self.parse_lambda(registry)?));
		}
		if self.next_is(&Token::Underscore)
			&& matches!(
				self.peek_at(1).map(|t| &t.item),
				Some(Token::Semi | Token::Amp)
			)
		{
			self.skip();
			return Some(None);
		}
		Some(Some(self.parse_expr(registry)?))
	}

	fn build_data_decl(
		&mut self,
		registry: &mut SourceRegistry,
		head: RawMember,
		members: Vec<RawMember>,
		span: Span,
	) -> Option<Spanned<TopLevel>> {
		let typ = match head.typ {
			Some(t) => t,
			None => {
				self.error(registry, "a data declaration needs a type: `let D : Type = ...`", head.name.span);
				return None;
			}
		};
		if !head.constraints.is_empty() {
			self.error(
				registry,
				"data parameters are explicit; write `(a : Type) -> Type` in the data type",
				typ.span,
			);
			return None;
		}
		let params = match self.data_type_params(&typ) {
			Ok(p) => p,
			Err((msg, sp)) => {
				self.error(registry, &msg, sp);
				return None;
			}
		};
		let body = match head.value {
			Some(v) => v,
			None => {
				self.error(registry, "a data declaration needs a constructor sum", head.name.span);
				return None;
			}
		};
		let names = match self.ctor_names(&body) {
			Some(ns) if !ns.is_empty() => ns,
			_ => {
				self.error(
					registry,
					"a data declaration body must be a sum of bare constructor names",
					body.span,
				);
				return None;
			}
		};

		for (i, (name, sp)) in names.iter().enumerate() {
			if names[..i].iter().any(|(n, _)| n == name) {
				self.error(
					registry,
					&format!("constructor `{name}` appears twice in the body"),
					*sp,
				);
				return None;
			}
		}
		for m in &members {
			if m.has_eq {
				self.error(
					registry,
					"a data declaration cannot mix constructors and helpers",
					m.span,
				);
				return None;
			}
			if m.constraints.len() > 0 {
				self.error(
					registry,
					"a constructor type cannot start with implicit binders",
					m.span,
				);
				return None;
			}
			if m.typ.is_none() {
				self.error(
					registry,
					"a constructor signature needs a type: `& C : ...`",
					m.name.span,
				);
				return None;
			}
		}
		for (i, m) in members.iter().enumerate() {
			if members[..i].iter().any(|x| x.name.item == m.name.item) {
				self.error(
					registry,
					&format!("constructor `{}` has more than one `&` signature", m.name.item),
					m.name.span,
				);
				return None;
			}
		}

		let mut arms: Vec<Spanned<Type>> = Vec::new();
		for (name, sp) in &names {
			let member = match members.iter().find(|m| m.name.item == *name) {
				Some(m) => m,
				None => {
					self.error(
						registry,
						&format!("constructor `{name}` has no `&` signature"),
						*sp,
					);
					return None;
				}
			};
			let ct = member.typ.as_ref()?;
			let arm = match self.data_ctor_arm(name, member.name.span, ct) {
				Ok(a) => a,
				Err((msg, s)) => {
					self.error(registry, &msg, s);
					return None;
				}
			};
			arms.push(arm);
		}
		for m in &members {
			if !names.iter().any(|(n, _)| *n == m.name.item) {
				self.error(
					registry,
					&format!("`&` binding `{}` is not in the constructor sum", m.name.item),
					m.name.span,
				);
				return None;
			}
		}

		let mut body_t = arms.remove(0);
		for arm in arms {
			let sp = Span::new(self.source_id, body_t.span.start, arm.span.end);
			body_t = Spanned {
				item: Type::Sum(Box::new(body_t), Box::new(arm)),
				span: sp,
			};
		}
		let mut param_names = Vec::new();
		let mut param_kinds = Vec::new();
		let mut param_quants = Vec::new();
		for (pname, psp, kind, q) in params {
			param_names.push(Spanned { item: pname, span: psp });
			param_kinds.push(Some(kind));
			param_quants.push(q);
		}
		let header = TypeHeader {
			param_kinds,
			param_quantities: param_quants,
			result_kind: Some(KindAst::Type),
			opaque: false,
		};
		Some(Spanned {
			item: TopLevel::TypeDef(qualified_string(head.name), param_names, body_t, header),
			span,
		})
	}

	fn data_type_params(
		&self,
		t: &Spanned<Type>,
	) -> Result<Vec<(String, Span, KindAst, Quantity)>, (String, Span)> {
		let mut out = Vec::new();
		let mut cur = t;
		while let Type::Pi(q, name, dom, rest) = &cur.item {
			if *q == Quantity::One {
				return Err(("linear binders are not supported yet".into(), cur.span));
			}
			out.push((name.clone(), dom.span, self.type_to_kind(dom), *q));
			cur = rest;
		}
		if !matches!(&cur.item, Type::Var(n) if n == "Type") {
			return Err((
				"the result kind of a data type must be `Type`, with explicit `(x : K) ->` parameters".into(),
				cur.span,
			));
		}
		Ok(out)
	}

	fn type_to_plain_kind(&self, t: &Spanned<Type>) -> Option<KindAst> {
		match &t.item {
			Type::Var(n) if n == "Type" => Some(KindAst::Type),
			Type::Var(n) if !n.contains(':') => Some(KindAst::Data(n.clone())),
			Type::Fn(a, b) => Some(KindAst::Arrow(
				Box::new(self.type_to_plain_kind(a)?),
				Box::new(self.type_to_plain_kind(b)?),
			)),
			_ => None,
		}
	}

	fn type_to_kind(&self, t: &Spanned<Type>) -> KindAst {
		self.type_to_plain_kind(t)
			.unwrap_or_else(|| KindAst::Term(TypeAnn(Box::new(t.clone()))))
	}

	fn ctor_names(&self, e: &Spanned<Expr>) -> Option<Vec<(String, Span)>> {
		match &e.item {
			Expr::Qualified(q) if q.0.len() == 1 && !q.0[0].contains(':') => {
				Some(vec![(q.0[0].clone(), e.span)])
			}
			Expr::Type(t) => self.ctor_names_in_type(t),
			_ => None,
		}
	}

	fn ctor_names_in_type(&self, t: &Spanned<Type>) -> Option<Vec<(String, Span)>> {
		match &t.item {
			Type::Var(n) if !n.contains(':') => Some(vec![(n.clone(), t.span)]),
			Type::Sum(a, b) => {
				let mut v = self.ctor_names_in_type(a)?;
				v.extend(self.ctor_names_in_type(b)?);
				Some(v)
			}
			_ => None,
		}
	}

	fn data_ctor_arm(
		&self,
		name: &str,
		name_span: Span,
		ct: &Spanned<Type>,
	) -> Result<Spanned<Type>, (String, Span)> {
		let (field, result): (Option<Spanned<Type>>, Spanned<Type>) = match &ct.item {
			Type::Fn(f, r) => {
				if matches!(r.item, Type::Fn(..)) {
					return Err((
						"a constructor has one field: write a product, or put a function field in parentheses".into(),
						ct.span,
					));
				}
				(Some((**f).clone()), (**r).clone())
			}
			_ => (None, ct.clone()),
		};
		let ctor = Spanned {
			item: Type::Var(name.to_string()),
			span: name_span,
		};
		let inner = match field {
			Some(f) => Spanned {
				span: ct.span,
				item: Type::App(Box::new(ctor), Box::new(f)),
			},
			None => ctor,
		};
		Ok(Spanned {
			item: Type::Annot(Box::new(inner), Box::new(result)),
			span: ct.span,
		})
	}

	fn parse_binding(
		&mut self,
		registry: &mut SourceRegistry,
		in_class_context: bool,
		is_with: bool,
	) -> Option<Spanned<Binding>> {
		self.debug_print("parse binding");
		let start = self.peek()?.span;
		if is_with {
			self.eat(registry, &Token::Amp)?;
		} else {
			self.eat(registry, &Token::Let)?;
		}
		let name = self.parse_ident(registry)?;

		let mut constraints = Vec::new();
		let typ = if self.next_is(&Token::Colon) {
			self.eat(registry, &Token::Colon)?;
			self.parse_signature(registry, &mut constraints)?
		} else if !in_class_context && self.next_is(&Token::Eq) {
			// no annotation: the type is inferred from the body
			Spanned {
				item: Type::Hole,
				span: name.span,
			}
		} else {
			Spanned {
				item: Type::Var(name.item.clone()),
				span: name.span,
			}
		};

		let value = if in_class_context {
			None
		} else {
			self.eat(registry, &Token::Eq)?;
			if self.next_is(&Token::At) && !self.nth_is(1, &Token::Question) {
				let expr = self.parse_lambda(registry)?;
				Some(expr)
			} else if self.next_is(&Token::Underscore)
				&& matches!(
					self.peek_at(1).map(|t| &t.item),
					Some(Token::Semi | Token::Amp)
				) {
				self.eat(registry, &Token::Underscore);
				None
			} else {
				let expr = self.parse_expr(registry)?;
				Some(expr)
			}
		};

		let mut with_clauses = Vec::new();
		if !is_with {
			while self.next_is(&Token::Amp) {
				let clause = self.parse_binding(registry, in_class_context, true)?;
				with_clauses.push(clause);
			}
			self.eat(registry, &Token::Semi)?;
		}

		let end = self.peek().map(|t| t.span).unwrap_or(start).end;
		Some(Spanned {
			item: Binding {
				name,
				constraints,
				typ: typ,
				value,
				with_clauses,
				foreign: None,
			},
			span: Span::new(self.source_id, start.start, end),
		})
	}

	fn parse_type_param(&mut self, registry: &mut SourceRegistry) -> Option<Spanned<Constraint>> {
		self.debug_print("parse type param");

		if !self.next_is(&Token::LParen) {
			let tok = self.peek()?;
			let Spanned {
				item: Token::Ident(type_var),
				span,
			} = tok.clone()
			else {
				self.error(registry, "Expected type parameter name", tok.span);
				return None;
			};
			self.skip();
			return Some(Spanned {
				item: Constraint {
					type_var: Spanned {
						item: type_var,
						span,
					},
					class_names: Vec::new(),
					quantity: Quantity::Omega,
					kind: None,
				},
				span,
			});
		}

		let span_begin = self.pos;
		self.eat(registry, &Token::LParen)?;

		// `(0 n : Nat)`: optional quantity prefix
		let quantity_span = self.span_at_pos();
		let quantity = self.parse_quantity_prefix();
		if quantity == Quantity::One {
			self.error(
				registry,
				"linear binders are not supported yet",
				quantity_span,
			);
			return None;
		}

		let var_tok = self.peek()?;
		let Spanned {
			item: Token::Ident(type_var),
			span: tok_span,
		} = var_tok.clone()
		else {
			self.error(
				registry,
				"Expected identifier in type parameter",
				var_tok.span,
			);
			return None;
		};
		self.skip();

		if !self.next_is(&Token::Colon) {
			self.eat(registry, &Token::RParen)?;
			return Some(Spanned {
				item: Constraint {
					type_var: Spanned {
						item: type_var,
						span: tok_span,
					},
					class_names: Vec::new(),
					quantity,
					kind: None,
				},
				span: Span::new(self.source_id, span_begin, self.pos),
			});
		}

		self.eat(registry, &Token::Colon)?;

		// `(f : Type -> Type)`, `(a : Type)`: a kind. `(l : List Int)`, `(xs : Vec n a)`: any other
		// type, which is the binder's type as written. Only `(x : C)` and `(x : C, D)` are
		// classes (or a promoted data type, which the kind checker tells apart).
		if !self.class_list_ahead() {
			let kind = self.parse_kind(registry)?;
			self.eat(registry, &Token::RParen)?;
			return Some(Spanned {
				item: Constraint {
					type_var: Spanned {
						item: type_var,
						span: tok_span,
					},
					class_names: Vec::new(),
					quantity,
					kind: Some(kind),
				},
				span: Span::new(self.source_id, span_begin, self.pos),
			});
		}

		let first = self.parse_ident(registry)?;
		let mut class_names = vec![first];
		while self
			.peek()
			.map(|t| &t.item == &Token::Comma)
			.unwrap_or(false)
		{
			self.eat(registry, &Token::Comma)?;
			class_names.push(self.parse_ident(registry)?);
		}
		self.eat(registry, &Token::RParen)?;

		Some(Spanned {
			item: Constraint {
				type_var: Spanned {
					item: type_var,
					span: tok_span,
				},
				class_names,
				quantity,
				kind: None,
			},
			span: Span::new(self.source_id, span_begin, self.pos),
		})
	}

	// the source text of the token at `offset`
	fn text_at(&self, offset: usize) -> &str {
		match self.peek_at(offset) {
			Some(t) => self.src.get(t.span.start..t.span.end).unwrap_or(""),
			None => "",
		}
	}

	// `0` or `1` written exactly like that (not `+1`, `-0`, `01`)
	fn is_quantity_literal(&self, offset: usize) -> bool {
		matches!(
			self.peek_at(offset).map(|t| &t.item),
			Some(Token::IntLit(_))
		) && matches!(self.text_at(offset), "0" | "1")
	}

	// consumes `0` / `1` when it is a quantity prefix; `Omega` when there is none
	fn parse_quantity_prefix(&mut self) -> Quantity {
		if self.is_quantity_literal(0) {
			let q = if self.text_at(0) == "0" {
				Quantity::Zero
			} else {
				Quantity::One
			};
			self.skip();
			q
		} else {
			Quantity::Omega
		}
	}

	/// At a binder's annotation: is it `C` or `C, D, ...` followed by the closing `)`, names
	/// that are classes or a promoted data type? `Type` is a kind, not a class.
	fn class_list_ahead(&self) -> bool {
		self.class_list_before(&Token::RParen)
	}

	fn class_list_bracket_ahead(&self) -> bool {
		self.class_list_before(&Token::RBracket)
	}

	fn class_list_before(&self, close: &Token) -> bool {
		let mut i = 0;
		loop {
			match self.peek_at(i).map(|t| &t.item) {
				Some(Token::Ident(n)) if n != "Type" => {}
				_ => return false,
			}
			// `Nat:Succ` is a qualified name written without spaces, so a type
			if self.nth_is(i + 1, &Token::Colon) {
				return false;
			}
			match self.peek_at(i + 1).map(|t| &t.item) {
				Some(t) if t == close => return true,
				Some(Token::Comma) => i += 2,
				_ => return false,
			}
		}
	}

	/// Does a kind (up to the `)` / `]` / `=` / `;` that ends it) consist only of `Type`, names
	/// and `->`, with parentheses just for grouping? `Nat -> Type` and `(Type -> Type) -> Type`
	/// do; `List Int` and `Vec n a -> Type` have an application in them, so they are types.
	fn plain_kind_ahead(&self) -> bool {
		let mut depth = 0usize;
		let mut after_name = false;
		let mut i = 0;
		loop {
			match self.peek_at(i).map(|t| &t.item) {
				Some(Token::Ident(_)) => {
					if after_name {
						return false;
					}
					after_name = true;
				}
				Some(Token::Arrow) => after_name = false,
				Some(Token::LParen) => {
					if after_name {
						return false;
					}
					depth += 1;
				}
				Some(Token::RParen) => {
					if depth == 0 {
						return true;
					}
					depth -= 1;
					after_name = true;
				}
				Some(Token::RBracket | Token::Comma | Token::Eq | Token::Semi) | None
					if depth == 0 =>
				{
					return true;
				}
				_ => return false,
			}
			i += 1;
		}
	}

	// kind ::= atom ('->' kind)?      atom ::= 'Type' | DataName | '(' kind ')'
	/// `[x : K] ->` at the start of a signature: an implicit parameter of kind `K`.
	fn parse_implicit_binder(
		&mut self,
		registry: &mut SourceRegistry,
	) -> Option<Spanned<Constraint>> {
		let begin = self.eat(registry, &Token::LBracket)?.start;
		// a type or kind parameter is erased; any other is passed at run time unless `0` says
		// otherwise (the elaborator erases the first kind whatever is written)
		let quantity = self.parse_quantity_prefix();
		let var = self.parse_ident(registry)?;
		self.eat(registry, &Token::Colon)?;
		let (class_names, kind) = if self.class_list_bracket_ahead() {
			let mut names = vec![self.parse_ident(registry)?];
			while self.next_is(&Token::Comma) {
				self.eat(registry, &Token::Comma)?;
				names.push(self.parse_ident(registry)?);
			}
			(names, None)
		} else {
			(Vec::new(), Some(self.parse_kind(registry)?))
		};
		self.eat(registry, &Token::RBracket)?;
		self.eat(registry, &Token::Arrow)?;
		Some(Spanned {
			item: Constraint {
				type_var: var,
				class_names,
				quantity,
				kind,
			},
			span: Span::new(self.source_id, begin, self.pos),
		})
	}

	fn parse_kind(&mut self, registry: &mut SourceRegistry) -> Option<KindAst> {
		if !self.plain_kind_ahead() {
			let t = self.parse_type(registry)?;
			return Some(KindAst::Term(TypeAnn(Box::new(t))));
		}
		let tok = self.peek()?.clone();
		let left = match tok.item {
			Token::Ident(n) => {
				self.skip();
				if n == "Type" {
					KindAst::Type
				} else {
					KindAst::Data(n)
				}
			}
			Token::LParen => {
				self.skip();
				let k = self.parse_kind(registry)?;
				self.eat(registry, &Token::RParen)?;
				k
			}
			_ => {
				self.error(registry, "Expected a kind", tok.span);
				return None;
			}
		};
		if self.next_is(&Token::Arrow) {
			self.skip();
			let right = self.parse_kind(registry)?;
			Some(KindAst::Arrow(Box::new(left), Box::new(right)))
		} else {
			Some(left)
		}
	}

	fn parse_app(&mut self, registry: &mut SourceRegistry) -> Option<Spanned<Expr>> {
		self.debug_print("parse app");
		let mut expr = self.parse_atom(registry)?;

		loop {
			let starts_arg = matches!(
				self.peek().map(|t| &t.item),
				Some(
					Token::Ident(_)
						| Token::IntLit(_)
						| Token::WideLit
						| Token::FloatLit(_)
						| Token::StringLit(_)
						| Token::CharLit(_)
						| Token::Nil
						| Token::LBracket
						| Token::LParen
						| Token::At
						| Token::Underscore
				)
			) || (self.next_is(&Token::Colon) && self.prefix_ctor_ahead());
			if !starts_arg {
				break;
			}
			let func = Box::new(expr.clone());
			let arg = if self.named_arg_ahead() {
				self.parse_named_arg(registry)?
			} else {
				self.parse_atom(registry)?
			};
			expr = Spanned {
				span: Span::new(self.source_id, expr.span.start, arg.span.end),
				item: Expr::App(func, Box::new(arg)),
			};
		}
		Some(expr)
	}

	/// At `[name = ...`: a named implicit argument, not a list. A list never has a top-level `=`,
	/// so the two cannot be confused.
	fn named_arg_ahead(&self) -> bool {
		self.next_is(&Token::LBracket)
			&& matches!(self.peek_at(1).map(|t| &t.item), Some(Token::Ident(_)))
			&& self.nth_is(2, &Token::Eq)
	}

	/// `[name = expr]`
	fn parse_named_arg(&mut self, registry: &mut SourceRegistry) -> Option<Spanned<Expr>> {
		let start = self.eat(registry, &Token::LBracket)?.start;
		let name = self.parse_ident(registry)?;
		self.eat(registry, &Token::Eq)?;
		let value = self.parse_expr(registry)?;
		let end = self.eat(registry, &Token::RBracket)?.end;
		Some(Spanned {
			item: Expr::Named(name, Box::new(value)),
			span: Span::new(self.source_id, start, end),
		})
	}

	// Does the next token begin an operand of `op`? Atoms do. `*` also takes a `~` expression
	// as an operand, so `a * ~ b` is `a * (~ b)`.
	fn starts_operand(&self, op: InfixOp) -> bool {
		matches!(
			self.peek().map(|t| &t.item),
			Some(
				Token::Ident(_)
					| Token::IntLit(_)
					| Token::WideLit
					| Token::FloatLit(_)
					| Token::StringLit(_)
					| Token::CharLit(_)
					| Token::Nil
					| Token::LBracket
					| Token::LParen
					| Token::At
					| Token::Underscore
			)
		) || (op == InfixOp::Product && self.next_is(&Token::Tilde))
	}

	fn parse_operand(
		&mut self,
		registry: &mut SourceRegistry,
		op: InfixOp,
	) -> Option<Spanned<Expr>> {
		match op {
			InfixOp::Compose => self.parse_app(registry),
			InfixOp::Product => self.parse_infix(registry, InfixOp::Compose),
		}
	}

	// Parses a chain of the infix operator `op`: `~` (composition, tighter) or `*` (pairing).
	// Both are right-associative: `a ~ b ~ c` is `a ~ (b ~ c)`, `a * b * c` is `a * (b * c)`.
	//
	//   f ~ g        B f g        (f ~ g) x = f (g x)        a * b       Product a b
	//   f ~          B f          fn g -> f ~ g end          a *         pair a
	//   ~ g          C B g        fn f -> f ~ g end          * b         C pair b
	//   ~            B                                       *           pair
	//
	// The operator needs no operands: a missing operand makes it a section, and with no
	// operands at all it is the function itself. A missing operand is only allowed at the
	// start or the end of a chain, and not both at once unless there is nothing in between,
	// so `f ~ g ~` is `B (f ~ g)` and `~ f ~ g` is `C B (f ~ g)`, but `~ f ~` is an error.
	//
	// Everything is desugared to Prelude functions written fully qualified, so that a local
	// binding called `B`, `C` or `pair` cannot capture them and no fresh variable is invented.
	fn parse_infix(&mut self, registry: &mut SourceRegistry, op: InfixOp) -> Option<Spanned<Expr>> {
		self.debug_print("parse infix op");
		let first = if self.starts_operand(op) {
			Some(self.parse_operand(registry, op)?)
		} else {
			None
		};
		if first.is_none() && !self.next_is(&op.token()) {
			// Not an expression at all: the operand parser reports what is wrong.
			return self.parse_operand(registry, op);
		}

		let mut items = vec![first];
		let mut ops: Vec<Span> = Vec::new();
		while self.next_is(&op.token()) {
			ops.push(self.eat(registry, &op.token())?);
			let item = if self.starts_operand(op) {
				Some(self.parse_operand(registry, op)?)
			} else {
				None
			};
			items.push(item);
		}
		if ops.is_empty() {
			return items.pop().flatten();
		}

		let n = items.len();
		let open_left = items[0].is_none();
		let open_right = items[n - 1].is_none();
		let start = items[0].as_ref().map_or(ops[0].start, |e| e.span.start);
		let end = items[n - 1]
			.as_ref()
			.map_or(ops[ops.len() - 1].end, |e| e.span.end);
		let whole = Span::new(self.source_id, start, end);

		// The operands between the (possibly missing) first and last ones must all be there.
		let lo = if open_left { 1 } else { 0 };
		let hi = if open_right { n - 1 } else { n };
		let mut operands = Vec::new();
		for item in items.drain(lo..hi) {
			match item {
				Some(e) => operands.push(e),
				None => {
					let msg = format!("missing operand of `{}`", op.symbol());
					self.error(registry, &msg, whole);
					return None;
				}
			}
		}
		if open_left && open_right && !operands.is_empty() {
			let msg = format!(
				"`{0}` can be missing its first or its last operand, but not both (`{0}` on its own is fine)",
				op.symbol()
			);
			self.error(registry, &msg, whole);
			return None;
		}

		// Join the present operands, right-associatively.
		let mut joined: Option<Spanned<Expr>> = None;
		while let Some(left) = operands.pop() {
			joined = Some(match joined {
				None => left,
				Some(right) => {
					let span = Span::new(self.source_id, left.span.start, right.span.end);
					match op {
						InfixOp::Product => Spanned {
							item: Expr::Product(Box::new(left), Box::new(right)),
							span,
						},
						InfixOp::Compose => {
							let partial = Self::app(Self::prelude_var("B", span), left, span);
							Self::app(partial, right, span)
						}
					}
				}
			});
		}

		let function = Self::prelude_var(op.function(), whole);
		Some(match (joined, open_left, open_right) {
			// the operator on its own
			(None, _, _) => function,
			// `a ~ b`, `a * b`
			(Some(e), false, false) => e,
			// `a ~` is `B a`, `a *` is `pair a`
			(Some(e), false, true) => Self::app(function, e, whole),
			// `~ b` is `C B b`, `* b` is `C pair b`
			(Some(e), true, false) => {
				let flip = Self::prelude_var("C", whole);
				Self::app(Self::app(flip, function, whole), e, whole)
			}
			(Some(_), true, true) => unreachable!("rejected above"),
		})
	}

	// let ::= 'let' name (':' type)? '=' expr 'in' expr
	//       | 'let' pattern '=' expr 'in' expr
	// The body goes as far as an expression does, so it ends at the `;` or `)` that closes the
	// expression around the `let`.
	fn parse_let_in(&mut self, registry: &mut SourceRegistry) -> Option<Spanned<Expr>> {
		self.debug_print("parse let in");
		let start = self.eat(registry, &Token::Let)?.start;
		let simple = matches!(
			self.peek().map(|t| &t.item),
			Some(Token::Ident(s)) if s.chars().next().is_some_and(|c| c.is_lowercase())
		) && matches!(
			self.peek_at(1).map(|t| &t.item),
			Some(Token::Eq | Token::Colon)
		);
		if !simple {
			// `let (a * b) = e in body` is `(@? (a * b) -> body ;) e`
			let pat = self.parse_pattern(registry)?;
			self.eat(registry, &Token::Eq)?;
			let value = self.parse_expr(registry)?;
			self.eat(registry, &Token::In)?;
			let body = self.parse_expr(registry)?;
			let span = Span::new(self.source_id, start, body.span.end);
			let arms = Spanned {
				item: Expr::Match(vec![(vec![pat], body)]),
				span,
			};
			return Some(Spanned {
				item: Expr::App(Box::new(arms), Box::new(value)),
				span,
			});
		}
		let name = self.parse_ident(registry)?;
		let ann = if self.next_is(&Token::Colon) {
			self.eat(registry, &Token::Colon)?;
			Some(Box::new(self.parse_type(registry)?))
		} else {
			None
		};
		self.eat(registry, &Token::Eq)?;
		let value = self.parse_expr(registry)?;
		self.eat(registry, &Token::In)?;
		let body = self.parse_expr(registry)?;
		let span = Span::new(self.source_id, start, body.span.end);
		Some(Spanned {
			item: Expr::Let(name, ann, Box::new(value), Box::new(body)),
			span,
		})
	}

	fn parse_app_op(&mut self, registry: &mut SourceRegistry) -> Option<Spanned<Expr>> {
		if self.next_is(&Token::Let) {
			return self.parse_let_in(registry);
		}
		let expr = self.parse_infix(registry, InfixOp::Product)?;

		if self.next_is(&Token::LAngle) {
			self.eat(registry, &Token::LAngle)?;
			let right = self.parse_app_op(registry)?;
			return Some(Spanned {
				span: Span::new(self.source_id, expr.span.start, right.span.end),
				item: Expr::App(Box::new(expr), Box::new(right)),
			});
		}
		Some(expr)
	}

	fn parse_expr(&mut self, registry: &mut SourceRegistry) -> Option<Spanned<Expr>> {
		self.debug_print("parse expr");
		let mut expr = self.parse_app_op(registry)?;

		while self
			.peek()
			.map(|t| &t.item == &Token::RAngle)
			.unwrap_or(false)
		{
			self.eat(registry, &Token::RAngle)?;
			let right = self.parse_app_op(registry)?;
			expr = Spanned {
				span: Span::new(self.source_id, expr.span.start, right.span.end),
				item: Expr::App(Box::new(right), Box::new(expr)),
			};
		}

		// `A + B` and `A -> B` after any expression: a type in term position
		if self.next_is(&Token::Plus) || self.next_is(&Token::Arrow) {
			let left = expr_to_type(expr);
			let sum = self.parse_type_sum_rest(registry, left)?;
			let typ = self.parse_type_arrow_rest(registry, sum)?;
			return Some(type_expr(typ));
		}
		Some(expr)
	}

	fn parse_atom(&mut self, registry: &mut SourceRegistry) -> Option<Spanned<Expr>> {
		self.debug_print("parse atom");
		let tok = self.peek()?.clone();
		let span = tok.span;

		match &tok.item {
			Token::Ident(_) => self.parse_ident_atom(registry),
			Token::Colon if self.prefix_ctor_ahead() => {
				let name = self.parse_prefix_ctor_name(registry)?;
				Some(Spanned {
					span: name.span,
					item: Expr::Qualified(Qualified(vec![name.item])),
				})
			}

			Token::IntLit(_) | Token::WideLit | Token::FloatLit(_) | Token::CharLit(_) => {
				let Spanned { item: lit, span } = self.parse_literal()?;
				Some(Spanned {
					item: Expr::Literal(lit),
					span,
				})
			}

			Token::Nil => {
				self.skip();
				Some(Spanned {
					item: Self::build_list_expr(Vec::new(), span),
					span,
				})
			}

			Token::StringLit(_) => self.parse_string_literal_expr(registry),

			Token::LParen if self.dep_binder_ahead() => {
				// `(x : A) -> B`, `(x : A) * B`
				let t = self.parse_dep_type(registry)?;
				Some(type_expr(t))
			}
			Token::LParen => self.parse_expr_with_parens(registry),
			Token::LBracket => self.parse_list(registry),
			Token::At if self.nth_is(1, &Token::Question) => self.parse_match(registry, span.start),
			Token::At => self.parse_lambda(registry),
			Token::Underscore => {
				self.skip();
				Some(Spanned {
					item: Expr::Hole,
					span,
				})
			}

			_ => {
				self.error(registry, "Unexpected token in atom", span);
				return None;
			}
		}
	}

	fn parse_ident_atom(&mut self, registry: &mut SourceRegistry) -> Option<Spanned<Expr>> {
		self.debug_print("parse ident atom");
		let tok = self.peek()?;
		let Spanned {
			item: Token::Ident(_),
			span,
		} = tok.clone()
		else {
			unreachable!()
		};
		let name = self.parse_qualified(registry)?.item;
		Some(Spanned {
			item: Expr::Qualified(name),
			span,
		})
	}

	fn parse_literal(&mut self) -> Option<Spanned<Literal>> {
		self.debug_print("parse literal");
		let tok = self.peek()?.clone();
		let span = tok.span;
		let lit = match &tok.item {
			Token::IntLit(n) => {
				self.skip();
				Literal::Int(*n)
			}
			Token::WideLit => {
				let text = self.text_at(0).to_string();
				self.skip();
				match text.parse::<i32>() {
					Ok(n) => Literal::Int(n),
					Err(_) => {
						self.failed = true;
						self.diags.push(Diagnostic::error(
							format!("integer literal {} does not fit in 32 bits", text),
							Some(span),
						));
						Literal::Int(0)
					}
				}
			}
			Token::FloatLit(x) => {
				self.skip();
				Literal::Float(*x)
			}
			Token::CharLit(c) => {
				self.skip();
				Literal::Char(*c)
			}
			_ => return None,
		};
		Some(Spanned { item: lit, span })
	}

	/// At the start of an atom: `:Ctor`, with no space between `:` and the name.
	fn prefix_ctor_ahead(&self) -> bool {
		let Some(colon) = self.peek() else { return false };
		if colon.item != Token::Colon {
			return false;
		}
		matches!(self.peek_at(1), Some(Spanned { item: Token::Ident(_), span })
			if span.start == colon.span.end)
	}

	fn parse_prefix_ctor_name(
		&mut self,
		registry: &mut SourceRegistry,
	) -> Option<Spanned<String>> {
		let colon = self.eat(registry, &Token::Colon)?;
		let tok = self.peek()?.clone();
		let Spanned {
			item: Token::Ident(name),
			span,
		} = tok
		else {
			return None;
		};
		self.skip();
		Some(Spanned {
			item: format!(":{name}"),
			span: Span::new(self.source_id, colon.start, span.end),
		})
	}

	fn parse_qualified(&mut self, registry: &mut SourceRegistry) -> Option<Spanned<Qualified>> {
		self.debug_print("parse qualified");
		let Spanned {
			item: Token::Ident(first),
			span: span0,
		} = self.peek()?.clone()
		else {
			return None;
		};
		self.skip();

		let mut span1 = span0;

		let mut segments = vec![first];
		// `Vec : [n : Nat] -> Type` is a name and a signature, `Nat:Succ` a qualified name
		while self.next_is(&Token::Colon)
			&& !matches!(self.peek_at(1).map(|t| &t.item), Some(Token::LBracket))
			&& self.peek().is_some_and(|c| c.span.start == span1.end)
			&& self
				.peek_at(1)
				.is_some_and(|n| n.span.start == self.peek().map_or(0, |c| c.span.end))
		{
			self.eat(registry, &Token::Colon)?;
			let tok1 = self.peek()?.clone();
			span1 = tok1.span;
			let Spanned {
				item: Token::Ident(seg),
				..
			} = tok1
			else {
				self.error(registry, "Expected identifier after ':'", span1);
				return None;
			};
			segments.push(seg);
			self.skip();
		}

		Some(Spanned {
			item: Qualified(segments),
			span: Span {
				source_id: self.source_id,
				start: span0.start,
				end: span1.end,
			},
		})
	}

	fn build_list_expr(items: Vec<Spanned<Expr>>, span: Span) -> Expr {
		let nil = Expr::Qualified(Qualified(vec!["List".to_string(), "Nil".to_string()]));
		items.into_iter().rev().fold(nil, |acc, item| {
			Expr::App(
				Box::new(Spanned {
					item: Expr::Qualified(Qualified(vec!["List".to_string(), "Cons".to_string()])),
					span,
				}),
				Box::new(Spanned {
					item: Expr::Product(Box::new(item), Box::new(Spanned { item: acc, span })),
					span,
				}),
			)
		})
	}

	fn build_list_pattern(items: Vec<Spanned<Pattern>>, span: Span) -> Pattern {
		let nil = Pattern::Literal(Literal::Constructor(Qualified(vec![
			"List".to_string(),
			"Nil".to_string(),
		])));
		items.into_iter().rev().fold(nil, |acc, item| {
			Pattern::Constructor(
				Spanned {
					item: Qualified(vec!["List".to_string(), "Cons".to_string()]),
					span,
				},
				Box::new(Spanned {
					item: Pattern::Product(Box::new(item), Box::new(Spanned { item: acc, span })),
					span,
				}),
			)
		})
	}

	fn parse_string_literal_expr(
		&mut self,
		registry: &mut SourceRegistry,
	) -> Option<Spanned<Expr>> {
		self.debug_print("parse string literal expr");
		let tok = self.peek()?.clone();
		let span = tok.span;
		let Token::StringLit(s) = tok.item else {
			self.error(registry, "Expected string literal", span);
			return None;
		};
		self.skip();

		let char_items: Vec<Spanned<Expr>> = s
			.chars()
			.map(|c| Spanned {
				item: Expr::Literal(Literal::Char(c)),
				span,
			})
			.collect();

		Some(Spanned {
			item: Self::build_list_expr(char_items, span),
			span,
		})
	}

	fn parse_list(&mut self, registry: &mut SourceRegistry) -> Option<Spanned<Expr>> {
		self.debug_print("parse list");
		let start = self.peek().unwrap().span;
		self.eat(registry, &Token::LBracket)?;
		let mut items = Vec::new();

		while !self.next_is(&Token::RBracket) {
			items.push(self.parse_expr_with_parens(registry)?);
			if !self.next_is(&Token::Comma) {
				break;
			}
			self.eat(registry, &Token::Comma);
		}
		self.eat(registry, &Token::RBracket)?;
		let end = self.peek().map(|t| t.span.end).unwrap_or(start.end);
		let full_span = Span::new(self.source_id, start.start, end);

		Some(Spanned {
			item: Self::build_list_expr(items, full_span),
			span: full_span,
		})
	}

	fn parse_match(
		&mut self,
		registry: &mut SourceRegistry,
		match_start: usize,
	) -> Option<Spanned<Expr>> {
		self.debug_print("parse match");
		// `@ ? p1, p2 -> e ? p3, p4 -> e ;`: the `@`, then a `?` before each clause, one `;` at the end
		self.eat(registry, &Token::At)?;
		let mut cases = Vec::new();
		let mut fresh = 0usize;

		if !self.next_is(&Token::Question) {
			self.eat(registry, &Token::Question)?;
		}
		while self.pos < self.tokens.len() && self.next_is(&Token::Question) {
			self.debug_print("Top of parse_match while loop");
			self.eat(registry, &Token::Question)?;
			let mut pats = Vec::new();
			while !self.next_is(&Token::Arrow) {
				pats.push(self.parse_pattern(registry)?);
				if !self.next_is(&Token::Arrow) {
					self.eat(registry, &Token::Comma)?;
				}
			}
			self.eat(registry, &Token::Arrow)?;
			let mut body = self.parse_expr(registry)?;
			let mut passed = Vec::new();
			for p in pats.iter_mut() {
				if let Pattern::Left(inner) | Pattern::Right(inner) = &mut p.item
					&& matches!(inner.item, Pattern::Hole)
				{
					let name = format!("sum${}", fresh);
					fresh += 1;
					inner.item = Pattern::Variable(name.clone());
					passed.push((name, inner.span));
				}
			}
			for (name, span) in passed {
				let sp = Span::new(
					body.span.source_id,
					body.span.start,
					span.end.max(body.span.end),
				);
				let arg = Spanned {
					item: Expr::Qualified(Qualified(vec![name])),
					span,
				};
				body = Spanned {
					item: Expr::App(Box::new(body), Box::new(arg)),
					span: sp,
				};
			}
			cases.push((pats, body));
		}

		self.eat(registry, &Token::Semi)?;
		let end = self.peek().map(|t| t.span.end).unwrap_or(match_start);

		Some(Spanned {
			item: Expr::Match(cases),
			span: Span::new(self.source_id, match_start, end),
		})
	}

	fn parse_pattern(&mut self, registry: &mut SourceRegistry) -> Option<Spanned<Pattern>> {
		self.debug_print("parse pattern");
		let first = self.parse_pattern_atom(registry)?;
		if !self.next_is(&Token::Dollar) {
			return Some(first);
		}
		let mut parts = vec![first];
		while self.next_is(&Token::Dollar) {
			self.eat(registry, &Token::Dollar)?;
			parts.push(self.parse_pattern_atom(registry)?);
		}
		let span = Span::new(
			self.source_id,
			parts[0].span.start,
			parts.last().map_or(parts[0].span.end, |p| p.span.end),
		);
		Some(Spanned {
			item: Pattern::And(parts),
			span,
		})
	}

	fn parse_pattern_atom(&mut self, registry: &mut SourceRegistry) -> Option<Spanned<Pattern>> {
		self.debug_print("parse pattern atom");
		if self.prefix_ctor_ahead() {
			let name = self.parse_prefix_ctor_name(registry)?;
			return self.finish_ctor_pattern(registry, Qualified(vec![name.item]), name.span);
		}
		if self.nth_is(1, &Token::Colon) {
			let Spanned {
				item: ctor_name,
				span,
			} = self.parse_qualified(registry)?;
			return self.finish_ctor_pattern(registry, ctor_name, span);
		}

		let tok = self.peek()?.clone();
		let span = tok.span;
		self.skip();

		match tok.item {
			Token::Underscore => Some(Spanned {
				item: Pattern::Hole,
				span,
			}),
			Token::Ident(name) => Some(Spanned {
				item: Pattern::Variable(name),
				span,
			}),
			Token::IntLit(n) => Some(Spanned {
				item: Pattern::Literal(Literal::Int(n)),
				span,
			}),
			Token::WideLit => {
				let text = self.src.get(span.start..span.end).unwrap_or("").to_string();
				match text.parse::<i32>() {
					Ok(n) => Some(Spanned {
						item: Pattern::Literal(Literal::Int(n)),
						span,
					}),
					Err(_) => {
						self.error(
							registry,
							&format!("integer literal {} does not fit in 32 bits", text),
							span,
						);
						None
					}
				}
			}
			Token::FloatLit(x) => Some(Spanned {
				item: Pattern::Literal(Literal::Float(x)),
				span,
			}),
			Token::CharLit(c) => Some(Spanned {
				item: Pattern::Literal(Literal::Char(c)),
				span,
			}),
			Token::Nil => Some(Spanned {
				item: Self::build_list_pattern(Vec::new(), span),
				span,
			}),
			Token::StringLit(s) => {
				let char_items: Vec<Spanned<Pattern>> = s
					.chars()
					.map(|c| Spanned {
						item: Pattern::Literal(Literal::Char(c)),
						span,
					})
					.collect();
				Some(Spanned {
					item: Self::build_list_pattern(char_items, span),
					span,
				})
			}
			Token::LParen => {
				if self.next_is(&Token::Plus) {
					self.eat(registry, &Token::Plus)?;
					let inner = self.parse_pattern(registry)?;
					let close = self.peek().map(|t| t.span.end).unwrap_or(inner.span.end);
					self.eat(registry, &Token::RParen)?;
					return Some(Spanned {
						span: Span::new(self.source_id, span.start, close),
						item: Pattern::Right(Box::new(inner)),
					});
				}
				let left = self.parse_pattern(registry)?;
				if self.next_is(&Token::Plus) {
					self.eat(registry, &Token::Plus)?;
					let close = self.peek().map(|t| t.span.end).unwrap_or(left.span.end);
					self.eat(registry, &Token::RParen)?;
					return Some(Spanned {
						span: Span::new(self.source_id, span.start, close),
						item: Pattern::Left(Box::new(left)),
					});
				}
				if self.next_is(&Token::Star) {
					// `(a * b * c)` is `(a * (b * c))`
					let mut items = vec![left];
					while self.next_is(&Token::Star) {
						self.eat(registry, &Token::Star)?;
						items.push(self.parse_pattern(registry)?);
					}
					self.eat(registry, &Token::RParen)?;
					let mut pat = items.pop()?;
					while let Some(l) = items.pop() {
						pat = Spanned {
							span: Span::new(self.source_id, span.start, pat.span.end),
							item: Pattern::Product(Box::new(l), Box::new(pat)),
						};
					}
					Some(pat)
				} else {
					self.eat(registry, &Token::RParen)?;
					Some(left)
				}
			}
			_ => {
				self.error(registry, "Expected pattern", span);
				None
			}
		}
	}

	fn finish_ctor_pattern(
		&mut self,
		registry: &mut SourceRegistry,
		ctor_name: Qualified,
		span: Span,
	) -> Option<Spanned<Pattern>> {
		let arg = match self.peek() {
			Some(Spanned {
				item:
					Token::Arrow
					| Token::Comma
					| Token::Semi
					| Token::RParen
					| Token::Star
					| Token::Plus
					| Token::Dollar,
				span: _,
			}) => None,
			_ => Some(self.parse_pattern_atom(registry)?),
		};
		Some(Spanned {
			item: match arg {
				Some(p) => Pattern::Constructor(
					Spanned {
						item: ctor_name,
						span,
					},
					Box::new(p),
				),
				None => Pattern::Literal(Literal::Constructor(ctor_name)),
			},
			span,
		})
	}

	fn parse_lambda(&mut self, registry: &mut SourceRegistry) -> Option<Spanned<Expr>> {
		self.debug_print("parse lambda");
		self.eat(registry, &Token::At)?;
		let start = self.peek().unwrap().span;
		// `fn x, y -> M end` is `fn x -> fn y -> M end end`
		let mut params = vec![self.parse_ident(registry)?];
		while self.next_is(&Token::Comma) {
			self.eat(registry, &Token::Comma)?;
			params.push(self.parse_ident(registry)?);
		}
		self.eat(registry, &Token::Arrow)?;
		let mut body = self.parse_expr_with_parens(registry)?;
		self.eat(registry, &Token::Semi)?;

		let end = self.peek().map(|t| t.span.end).unwrap_or(start.end);
		let span = Span::new(self.source_id, start.start, end);
		for arg in params.into_iter().rev() {
			body = Spanned {
				item: Expr::Fn(arg, Box::new(body)),
				span,
			};
		}
		Some(body)
	}

	// type ::= sum ('->' type)?          `->` is the lowest and right-associative
	fn parse_type(&mut self, registry: &mut SourceRegistry) -> Option<Spanned<Type>> {
		self.debug_print("parse type");
		let left = self.parse_type_sum(registry)?;
		self.parse_type_arrow_rest(registry, left)
	}

	/// whether the next tokens are `[x : K]` or `[0 x : K]`
	fn at_implicit_binder(&self) -> bool {
		self.next_is(&Token::LBracket) && {
			let q = usize::from(self.is_quantity_literal(1));
			matches!(self.peek_at(1 + q).map(|t| &t.item), Some(Token::Ident(_)))
				&& self.nth_is(2 + q, &Token::Colon)
		}
	}

	/// The type of a binding. `[x : K] ->` may appear anywhere along its arrow spine, not only
	/// first: the kind `K` is closed, and implicit arguments are never written at a use, so a
	/// binder is the same parameter wherever it stands and is hoisted into `constraints`.
	/// (A binder inside parentheses is a different, higher-rank, thing and is not accepted.)
	fn parse_signature(
		&mut self,
		registry: &mut SourceRegistry,
		constraints: &mut Vec<Spanned<Constraint>>,
	) -> Option<Spanned<Type>> {
		let mut parts = Vec::new();
		loop {
			while self.at_implicit_binder() {
				constraints.push(self.parse_implicit_binder(registry)?);
			}
			parts.push(self.parse_type_sum(registry)?);
			if !self.next_is(&Token::Arrow) {
				break;
			}
			self.eat(registry, &Token::Arrow)?;
		}
		let mut t = parts.pop()?;
		while let Some(l) = parts.pop() {
			t = Spanned {
				span: Span::new(self.source_id, l.span.start, t.span.end),
				item: Type::Fn(Box::new(l), Box::new(t)),
			};
		}
		Some(t)
	}

	fn parse_type_arrow_rest(
		&mut self,
		registry: &mut SourceRegistry,
		left: Spanned<Type>,
	) -> Option<Spanned<Type>> {
		if !self.next_is(&Token::Arrow) {
			return Some(left);
		}
		self.eat(registry, &Token::Arrow)?;
		let right = self.parse_type(registry)?;
		Some(Spanned {
			span: Span::new(self.source_id, left.span.start, right.span.end),
			item: Type::Fn(Box::new(left), Box::new(right)),
		})
	}

	// sum ::= product ('+' sum)*     `a + b + c` is `a + (b + c)`
	fn parse_type_sum(&mut self, registry: &mut SourceRegistry) -> Option<Spanned<Type>> {
		let typ = self.parse_type_prod(registry)?;
		self.parse_type_sum_rest(registry, typ)
	}

	fn parse_type_sum_rest(
		&mut self,
		registry: &mut SourceRegistry,
		mut typ: Spanned<Type>,
	) -> Option<Spanned<Type>> {
		while self.next_is(&Token::Plus) {
			self.eat(registry, &Token::Plus)?;
			let right = self.parse_type_sum(registry)?;
			typ = Spanned {
				span: Span::new(self.source_id, typ.span.start, right.span.end),
				item: Type::Sum(Box::new(typ), Box::new(right)),
			};
		}
		Some(typ)
	}

	// product ::= item ('*' item)*        `a * b * c` is `a * (b * c)`
	fn parse_type_prod(&mut self, registry: &mut SourceRegistry) -> Option<Spanned<Type>> {
		let mut items = vec![self.parse_type_prod_item(registry)?];
		while self.next_is(&Token::Star) {
			self.eat(registry, &Token::Star)?;
			items.push(self.parse_type_prod_item(registry)?);
		}
		let mut typ = items.pop()?;
		while let Some(left) = items.pop() {
			typ = Spanned {
				span: Span::new(self.source_id, left.span.start, typ.span.end),
				item: Type::Product(Box::new(left), Box::new(typ)),
			};
		}
		Some(typ)
	}

	fn parse_type_prod_item(&mut self, registry: &mut SourceRegistry) -> Option<Spanned<Type>> {
		if self.dep_binder_ahead() {
			return self.parse_dep_type(registry);
		}
		self.parse_type_app(registry)
	}

	// `(x : A)` or `(0 x : A)` at the cursor: a dependent binder, not a parenthesised type
	fn dep_binder_ahead(&self) -> bool {
		if !self.next_is(&Token::LParen) {
			return false;
		}
		let o = if self.is_quantity_literal(1) { 2 } else { 1 };
		if !matches!(self.peek_at(o).map(|t| &t.item), Some(Token::Ident(_)))
			|| !self.nth_is(o + 1, &Token::Colon)
		{
			return false;
		}
		// `(Nat:Succ n)`: a qualified name, written without spaces around the colon
		let (Some(id), Some(colon)) = (self.peek_at(o), self.peek_at(o + 1)) else {
			return false;
		};
		let glued_left = colon.span.start == id.span.end;
		let glued_right = self
			.peek_at(o + 2)
			.is_some_and(|n| matches!(n.item, Token::Ident(_)) && n.span.start == colon.span.end);
		!(glued_left && glued_right)
	}

	// `(q x : A) -> B` (pi) or `(q x : A) * B` (sigma)
	fn parse_dep_type(&mut self, registry: &mut SourceRegistry) -> Option<Spanned<Type>> {
		let start = self.eat(registry, &Token::LParen)?.start;
		let quantity_span = self.span_at_pos();
		let quantity = self.parse_quantity_prefix();
		let name = self.parse_ident(registry)?;
		self.eat(registry, &Token::Colon)?;
		let dom = self.parse_type(registry)?;
		self.eat(registry, &Token::RParen)?;
		let is_pi = if self.next_is(&Token::Arrow) {
			true
		} else if self.next_is(&Token::Star) {
			false
		} else {
			let span = self.span_at_pos();
			self.error(
				registry,
				"Expected `->` or `*` after a dependent binder `(x : A)`",
				span,
			);
			return None;
		};
		if quantity == Quantity::One && !is_pi {
			self.error(
				registry,
				"a linear dependent pair is not supported yet",
				quantity_span,
			);
			return None;
		}
		self.skip();
		let cod = self.parse_type(registry)?;
		let span = Span::new(self.source_id, start, cod.span.end);
		let (d, c) = (Box::new(dom), Box::new(cod));
		Some(Spanned {
			item: if is_pi {
				Type::Pi(quantity, name.item, d, c)
			} else {
				Type::Sigma(quantity, name.item, d, c)
			},
			span,
		})
	}

	// an unsigned literal can start a type argument, a signed one (`+3`) can't: it is
	// the next summand of a sum type, or an error
	fn unsigned_literal_ahead(&self) -> bool {
		match self.peek().map(|t| &t.item) {
			Some(Token::IntLit(_)) => self.text_at(0).chars().all(|c| c.is_ascii_digit()),
			Some(Token::WideLit) => true,
			_ => false,
		}
	}

	fn starts_type_atom(&self) -> bool {
		matches!(
			self.peek().map(|t| &t.item),
			Some(
				Token::Ident(_)
					| Token::LParen | Token::Underscore
					// terms in type position
					| Token::At
					| Token::StringLit(_)
					| Token::CharLit(_)
					| Token::FloatLit(_)
					| Token::LBracket
					| Token::Nil
			)
		) || self.unsigned_literal_ahead()
			|| (self.next_is(&Token::Colon) && self.prefix_ctor_ahead())
	}

	fn parse_type_app(&mut self, registry: &mut SourceRegistry) -> Option<Spanned<Type>> {
		let mut typ = self.parse_type_atom(registry)?;

		while self.starts_type_atom() && !self.dep_binder_ahead() {
			// `f [n = 2]` in a type (`Equal T (lift [as = [A]] g x) y`): a named implicit argument
			let arg = if self.named_arg_ahead() {
				let e = self.parse_named_arg(registry)?;
				Spanned {
					span: e.span,
					item: Type::Term(Box::new(e)),
				}
			} else {
				self.parse_type_atom(registry)?
			};
			typ = Spanned {
				span: Span::new(self.source_id, typ.span.start, arg.span.end),
				item: Type::App(Box::new(typ), Box::new(arg)),
			};
		}
		Some(typ)
	}

	fn parse_type_atom(&mut self, registry: &mut SourceRegistry) -> Option<Spanned<Type>> {
		self.debug_print("parse type atom");
		let tok = self.peek()?.clone();
		let span = tok.span;

		match tok.item {
			Token::Colon if self.prefix_ctor_ahead() => {
				let name = self.parse_prefix_ctor_name(registry)?;
				Some(Spanned {
					span: name.span,
					item: Type::Var(name.item),
				})
			}
			Token::Ident(mut name) => {
				self.skip();
				let mut span = span;
				// `Nat:Succ`: a qualified name, written without spaces around the colon
				while self.next_is(&Token::Colon)
					&& self.peek().is_some_and(|c| c.span.start == span.end)
					&& matches!(self.peek_at(1).map(|t| &t.item), Some(Token::Ident(_)))
					&& self
						.peek_at(1)
						.is_some_and(|n| n.span.start == span.end + 1)
				{
					self.skip();
					let Some(Spanned {
						item: Token::Ident(seg),
						span: seg_span,
					}) = self.peek().cloned()
					else {
						break;
					};
					self.skip();
					name = format!("{}:{}", name, seg);
					span = Span::new(self.source_id, span.start, seg_span.end);
				}
				Some(Spanned {
					item: match name.as_str() {
						"Int" => Type::Int,
						"Float" => Type::Float,
						"Char" => Type::Char,
						"Unit" => Type::Unit,
						_ => Type::Var(name),
					},
					span,
				})
			}
			Token::Underscore => {
				self.skip();
				Some(Spanned {
					item: Type::Hole,
					span,
				})
			}
			// a term in type position
			Token::At
			| Token::StringLit(_)
			| Token::CharLit(_)
			| Token::FloatLit(_)
			| Token::LBracket
			| Token::Nil => {
				let e = self.parse_atom(registry)?;
				Some(Spanned {
					span: e.span,
					item: Type::Term(Box::new(e)),
				})
			}
			Token::IntLit(_) | Token::WideLit => {
				let text = self.text_at(0).to_string();
				if !text.chars().all(|c| c.is_ascii_digit()) {
					self.skip();
					self.error(
						registry,
						"type-level numbers are unsigned: remove the sign",
						span,
					);
					return None;
				}
				self.skip();
				match text.parse::<u64>() {
					Ok(n) => Some(Spanned {
						item: Type::Lit(n),
						span,
					}),
					Err(_) => {
						self.error(registry, "type-level number is too large", span);
						None
					}
				}
			}
			Token::LParen => {
				self.skip();
				let inner = self.parse_type(registry)?;
				self.eat(registry, &Token::RParen)?;
				Some(inner)
			}
			_ => {
				self.skip();
				self.error(registry, "Expected type", span);
				None
			}
		}
	}

	/// `class Name p |= ... ;`, or with superclasses `class Name (p : Super, Other) |= ... ;`
	/// (the same binder syntax as a constraint: every instance of `Name` needs an instance of
	/// each superclass, and a `(p : Name)` constraint also provides them).
	fn parse_class_def(&mut self, registry: &mut SourceRegistry) -> Option<Spanned<ClassParts>> {
		self.debug_print("parse class def");
		let start = self.eat(registry, &Token::Class)?.start;
		let name = self.parse_ident(registry)?;

		let mut params = Vec::new();
		let mut supers: Vec<Spanned<String>> = Vec::new();
		loop {
			match self.peek().map(|t| &t.item) {
				Some(Token::Ident(_)) => params.push(self.parse_ident(registry)?),
				Some(Token::LParen) => {
					let p = self.parse_type_param(registry)?;
					if p.item.kind.is_some() || p.item.quantity != Quantity::Omega {
						self.error(
							registry,
							"a class parameter is written `p` or `(p : Superclass, ...)`; \
							 kinds and quantities are inferred",
							p.span,
						);
						return None;
					}
					params.push(p.item.type_var.clone());
					supers.extend(p.item.class_names.clone());
				}
				_ => break,
			}
		}
		self.eat(registry, &Token::Models)?;

		let mut bindings = Vec::new();
		while !self.next_is(&Token::Semi) {
			bindings.push(self.parse_binding(registry, true, false)?);
		}
		self.eat(registry, &Token::Semi)?;

		let end = self.peek().map(|t| t.span.end).unwrap_or(start);
		Some(Spanned {
			item: (name, params, supers, bindings),
			span: Span::new(self.source_id, start, end),
		})
	}

	fn parse_instance(
		&mut self,
		registry: &mut SourceRegistry,
	) -> Option<Spanned<(Spanned<String>, Vec<Spanned<Type>>, Vec<Spanned<Binding>>)>> {
		self.debug_print("parse instance");
		let start = self.eat(registry, &Token::Instance)?.start;
		let class_name = self.parse_ident(registry)?;

		let mut type_args = Vec::new();
		while matches!(self.peek()?.item, Token::Ident(_) | Token::LParen) {
			type_args.push(self.parse_type(registry)?);
		}
		self.eat(registry, &Token::Models)?;

		let mut bindings = Vec::new();
		while !self.next_is(&Token::Semi) {
			bindings.push(self.parse_binding(registry, false, false)?);
		}
		self.eat(registry, &Token::Semi)?;

		let end = self.peek().map(|t| t.span.end).unwrap_or(start);
		Some(Spanned {
			item: (class_name, type_args, bindings),
			span: Span::new(self.source_id, start, end),
		})
	}

	fn parse_import(&mut self, registry: &mut SourceRegistry) -> Option<Spanned<TopLevel>> {
		self.debug_print("parse import");
		let start = self.eat(registry, &Token::Import)?.start;

		// `import x.iota`: any target ending in `.iota` is a file
		if let Some(Token::Ident(name)) = self.peek().map(|t| t.item.clone())
			&& name.ends_with(".iota")
		{
			self.parse_ident(registry)?;
			let end = self.peek().map(|t| t.span.end).unwrap_or(start);
			return Some(Spanned {
				item: TopLevel::ImportFile(name),
				span: Span::new(self.source_id, start, end),
			});
		}

		// `import * x`: import x's names unqualified
		if self.next_is(&Token::Star) {
			self.eat(registry, &Token::Star)?;
			let mod_name = self.parse_ident(registry)?;
			let end = self.peek().map(|t| t.span.end).unwrap_or(start);
			return Some(Spanned {
				item: TopLevel::ImportUnqualified(qualified_string(mod_name).item),
				span: Span::new(self.source_id, start, end),
			});
		}

		let path = self.parse_qualified(registry)?;
		if self.next_is(&Token::Ident("as".to_string())) {
			self.eat(registry, &Token::Ident("as".to_string()))?;
			let local_name = self.parse_ident(registry)?;
			let end = self.peek().map(|t| t.span.end).unwrap_or(path.span.end);
			return Some(Spanned {
				span: Span::new(self.source_id, path.span.start, end),
				item: TopLevel::ImportAlias(path, qualified_string(local_name)),
			});
		}

		let end = self.peek().map(|t| t.span.end).unwrap_or(start);
		Some(Spanned {
			item: TopLevel::Import(path.item),
			span: Span::new(self.source_id, start, end),
		})
	}

	fn parse_export(&mut self, registry: &mut SourceRegistry) -> Option<Spanned<TopLevel>> {
		self.debug_print("parse export");
		let start = self.eat(registry, &Token::Export)?.start;
		let Spanned { item: name, span } = self.parse_qualified(registry)?;

		let end = self.peek().map(|t| t.span.end).unwrap_or(span.end);

		Some(Spanned {
			item: TopLevel::Export(name),

			span: Span::new(self.source_id, start, end),
		})
	}
}

#[cfg(test)]
mod ast_dump {
	use super::*;

	/// `AST_DUMP_DIR=out cargo test ast_dump_repo` parses every .iota file in the repo.
	/// Files that do not parse (the known pre-existing breakage) are skipped.
	#[test]
	fn ast_dump_repo() {
		if std::env::var("AST_DUMP_DIR").is_err() {
			return;
		}
		fn walk(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
			let Ok(rd) = std::fs::read_dir(dir) else {
				return;
			};
			for e in rd.flatten() {
				let p = e.path();
				if p.is_dir() {
					if !matches!(
						p.file_name().and_then(|n| n.to_str()),
						Some("target" | "build" | ".git")
					) {
						walk(&p, out);
					}
				} else if p.extension().is_some_and(|x| x == "iota") {
					out.push(p);
				}
			}
		}
		let mut files = Vec::new();
		walk(std::path::Path::new(env!("CARGO_MANIFEST_DIR")), &mut files);
		files.sort();
		let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
		for f in files {
			let mut reg = SourceRegistry::new();
			let rel = f.strip_prefix(root).unwrap().to_string_lossy().into_owned();
			let Ok((id, _)) = reg.load_file(&f) else {
				continue;
			};
			// register under the repo-relative name so dumps compare across checkouts
			let content = reg.content(id).to_owned();
			let id = reg.add(rel, content);
			let _ = parse(&mut reg, id, false);
		}
	}
}

#[cfg(test)]
mod unified_grammar {
	use super::*;

	fn parse_src(src: &str) -> Program {
		let mut reg = SourceRegistry::new();
		let id = reg.add("test.iota", src.to_string());
		match parse(&mut reg, id, false) {
			Ok(p) => p,
			Err(ds) => panic!(
				"parse failed for {src:?}: {:?}",
				ds.iter().map(|d| &d.message).collect::<Vec<_>>()
			),
		}
	}

	fn parses(src: &str) -> bool {
		let mut reg = SourceRegistry::new();
		let id = reg.add("test.iota", src.to_string());
		parse(&mut reg, id, false).is_ok()
	}

	/// the first binding of the module in `src`
	fn binding(src: &str) -> Binding {
		let p = parse_src(&format!("module T |=\n{src}\n"));
		match &p.0[0].item {
			TopLevel::Module(_, body) => body
				.iter()
				.find_map(|i| match &i.item {
					TopLevel::Binding(b) => Some(b.clone()),
					_ => None,
				})
				.expect("a binding"),
			_ => panic!("no module"),
		}
	}

	fn ty(src: &str) -> Type {
		binding(&format!("let x\n    : {src}\n    = _\n;")).typ.item
	}

	fn val(src: &str) -> Expr {
		binding(&format!("let x\n    : Int\n    = {src}\n;"))
			.value
			.expect("a value")
			.item
	}

	fn var(t: &Type, name: &str) -> bool {
		matches!(t, Type::Var(n) if n == name)
	}

	// ---- precedence: -> lowest and right-associative, then +, then *, then application ----

	#[test]
	fn arrow_is_lowest() {
		// A * B -> C  is  (A * B) -> C
		let Type::Fn(a, c) = ty("A * B -> C") else {
			panic!("not a function")
		};
		assert!(matches!(a.item, Type::Product(..)));
		assert!(var(&c.item, "C"));
		// A -> B + C  is  A -> (B + C)
		let Type::Fn(a, bc) = ty("A -> B + C") else {
			panic!()
		};
		assert!(var(&a.item, "A"));
		assert!(matches!(bc.item, Type::Sum(..)));
		// A -> B -> C  is  A -> (B -> C)
		let Type::Fn(_, rest) = ty("A -> B -> C") else {
			panic!()
		};
		assert!(matches!(rest.item, Type::Fn(..)));
	}

	#[test]
	fn sum_binds_looser_than_product() {
		// A + B * C  is  A + (B * C)
		let Type::Sum(a, bc) = ty("A + B * C") else {
			panic!()
		};
		assert!(var(&a.item, "A"));
		assert!(matches!(bc.item, Type::Product(..)));
		// application binds tightest
		let Type::Product(l, _) = ty("F a * G b") else {
			panic!()
		};
		assert!(matches!(l.item, Type::App(..)));
	}

	#[test]
	fn data_declaration_lowers_to_type_def() {
		let p = parse_src(
			"module T |=\nlet Vec : (n : Nat) -> (a : Type) -> Type\n    = Nil + Cons\n& Nil : Vec 0 a\n& Cons : (a * Vec n a) -> Vec (:Succ n) a\n;\n",
		);
		let TopLevel::Module(_, body) = &p.0[0].item else { panic!() };
		let TopLevel::TypeDef(_, ps, t, h) = &body[0].item else {
			panic!("not a type def: {:?}", body[0].item)
		};
		assert_eq!(ps.iter().map(|p| p.item.as_str()).collect::<Vec<_>>(), ["n", "a"]);
		assert_eq!(h.param_kinds.len(), 2);
		let Type::Sum(l, r) = &t.item else { panic!() };
		assert!(matches!(l.item, Type::Annot(..)));
		assert!(matches!(r.item, Type::Annot(..)));
	}

	#[test]
	fn inferred_constructor_syntax_uses_a_colon_prefix() {
		assert!(matches!(val(":Nil"), Expr::Qualified(q) if q.0 == [":Nil"]));
		let Type::App(f, _) = ty(":Succ n") else { panic!() };
		assert!(var(&f.item, ":Succ"));
		let p = parse_src(
			"module T |=\nlet f : Maybe Int -> Int = @ ? :Nil -> 0 ? :Val x -> x ; ;\n",
		);
		assert!(matches!(p.0[0].item, TopLevel::Module(..)));
	}

	// ---- types are terms ----

	#[test]
	fn arrow_and_plus_after_any_expression() {
		// `Int -> Int` in term position is a type, with the builtin nodes
		let Expr::Type(t) = val("Int -> Int") else {
			panic!("not a type")
		};
		let Type::Fn(a, b) = t.item else { panic!() };
		assert!(matches!(a.item, Type::Int) && matches!(b.item, Type::Int));
		// the same text in type position is the same tree
		assert_eq!(
			serde_json::to_string(&ty("Int -> Int")).unwrap(),
			serde_json::to_string(&Type::Fn(a, b)).unwrap()
		);
		// `A + B`, with a product on the left
		let Expr::Type(t) = val("A * B + C") else {
			panic!()
		};
		let Type::Sum(l, _) = t.item else { panic!() };
		assert!(matches!(l.item, Type::Product(..)));
		// application on both sides
		let Expr::Type(t) = val("F x -> G y") else {
			panic!()
		};
		let Type::Fn(l, r) = t.item else { panic!() };
		assert!(matches!(l.item, Type::App(..)) && matches!(r.item, Type::App(..)));
	}

	#[test]
	fn one_plus_two_parses_as_a_type() {
		// it is the checker that rejects it (tests/fail/syntax/value_infix_operator.iota)
		let Expr::Type(t) = val("1 + 2") else {
			panic!()
		};
		assert!(matches!(t.item, Type::Sum(..)));
	}

	#[test]
	fn dependent_binders_in_term_position() {
		let Expr::Type(t) = val("(n : Nat) -> Vec n a") else {
			panic!()
		};
		assert!(matches!(t.item, Type::Pi(Quantity::Omega, ..)));
		let Expr::Type(t) = val("(n : Nat) * Vec n a") else {
			panic!()
		};
		assert!(matches!(t.item, Type::Sigma(Quantity::Omega, ..)));
		let Expr::Type(t) = val("(0 n : Nat) -> Vec n a -> a") else {
			panic!()
		};
		assert!(matches!(t.item, Type::Pi(Quantity::Zero, ..)));
		// and as an argument
		assert!(matches!(val("f ((n : Nat) -> T n)"), Expr::App(..)));
	}

	#[test]
	fn terms_in_type_position() {
		// an application whose argument is itself an application
		let Type::App(_, arg) = ty("Vec (add n m)") else {
			panic!()
		};
		assert!(matches!(arg.item, Type::App(..)));
		// char, string and float literals, lists, lambdas and `@ ?` are terms
		for src in [
			"F 'a'",
			"F \"hi\"",
			"F 1.5",
			"F [1, 2]",
			"F []",
			"F (@ x -> x ;)",
			"F (@ ? Bool:True -> A ? Bool:False -> B ;)",
		] {
			let Type::App(_, arg) = ty(src) else {
				panic!("{src}")
			};
			assert!(matches!(arg.item, Type::Term(_)), "{src}: {:?}", arg.item);
		}
		// a bare one, as the whole type
		assert!(matches!(ty("'a'"), Type::Term(_)));
		// numbers in types stay numbers
		assert!(matches!(ty("Vec 3 a"), Type::App(..)));
	}

	#[test]
	fn hole_is_an_expression() {
		let Expr::App(f, x) = val("f _") else {
			panic!()
		};
		assert!(matches!(f.item, Expr::Qualified(_)) && matches!(x.item, Expr::Hole));
		assert!(matches!(val("f _ _"), Expr::App(..)));
	}

	#[test]
	fn extern_names_a_library_and_symbol() {
		let b = binding("extern \"raylib\" \"CloseWindow\" let close : IO Unit = _;");
		let link = b.foreign.expect("a foreign declaration");
		assert_eq!(link.lib.item, "raylib");
		assert_eq!(link.symbol.item, "CloseWindow");
		assert!(b.value.is_none());
	}

	#[test]
	fn opaque_type_is_a_binding() {
		let p = parse_src("module T |=\nlet File : Type = _;\n");
		let TopLevel::Module(_, body) = &p.0[0].item else {
			panic!("no module")
		};
		assert!(matches!(&body[0].item, TopLevel::Binding(b) if b.value.is_none()));
		assert!(!parses("module T |=\nextern type File;\n"));
	}

	#[test]
	fn implicit_binders_in_a_signature_are_parameters() {
		let b = binding("let pair : [a : Type] -> [0 n : Nat] -> a -> a = @ x -> x ;;");
		let names: Vec<&str> = b
			.constraints
			.iter()
			.map(|c| c.item.type_var.item.as_str())
			.collect();
		assert_eq!(names, ["a", "n"]);
		assert_eq!(b.constraints[0].item.kind, Some(KindAst::Type));
		assert!(b.constraints[1].item.kind.is_none());
		assert_eq!(b.constraints[1].item.class_names[0].item, "Nat");
		// `[a : Type]` is erased by the elaborator whatever is written; `0` erases the other kinds
		assert_eq!(b.constraints[1].item.quantity, Quantity::Zero);
		let relevant = binding("let f : [n : Nat] -> Nat = @ x -> n ;;");
		assert_eq!(relevant.constraints[0].item.quantity, Quantity::Omega);
		assert!(matches!(b.typ.item, Type::Fn(..)));
	}

	#[test]
	fn implicit_binders_may_follow_explicit_arguments() {
		let b = binding("let f : a -> [n : Nat] -> [0 m : Nat] -> n = @ x -> x ;;");
		let names: Vec<&str> = b
			.constraints
			.iter()
			.map(|c| c.item.type_var.item.as_str())
			.collect();
		assert_eq!(names, ["n", "m"]);
		assert!(matches!(b.typ.item, Type::Fn(..)));
	}

	#[test]
	fn data_and_type_aliases_are_distinct() {
		let defs = |src: &str| match &parse_src(src).0[0].item {
			TopLevel::Module(_, body) => body.clone(),
			_ => panic!("a module"),
		};
		let data = "module T |=\nlet List : (a : Type) -> Type\n    = Nil + Cons\n& Nil : List a\n& Cons : (a * List a) -> List a\n;\n";
		let TopLevel::TypeDef(n, ps, _, h) = &defs(data)[0].item else {
			panic!("a data type definition")
		};
		assert_eq!(n.item.0.join(":"), "List");
		assert_eq!(ps[0].item, "a");
		assert_eq!(h.result_kind, Some(KindAst::Type));
		// aliases, type functions and opaque types are normal bindings now
		for src in [
			"module T |=\nlet String : Type = List Char;\n",
			"module T |=\nlet Tuple : (n : Nat) -> (a : Type) -> Type = @ ? Nat:Zero, _ -> Unit ? Nat:Succ k, a -> a * Tuple k a ; ;\n",
			"module T |=\nlet C : Type = R + G;\n",
		] {
			assert!(matches!(&defs(src)[0].item, TopLevel::Binding(_)), "{src}");
		}
		// old syntax is gone
		assert!(!parses("module T |=\ntype Vec (n : Nat) a : Type = Nil : Vec 0 a;\n"));
		assert!(!parses("module T |=\nlet I a : a -> a = @ x -> x ;;\n"));
		// matching constructor names, one-field rule, no mixing
		assert!(!parses("module T |=\nlet D : Type = A + B & A : D;\n"));
		assert!(!parses("module T |=\nlet D : Type = A & A : D & B : D;\n"));
		assert!(!parses("module T |=\nlet D : Type = A + A & A : D;\n"));
		assert!(!parses("module T |=\nlet D : Type = A & A : Int -> Int -> D;\n"));
		assert!(!parses("module T |=\nlet D : Type = A & A : D & B : D = B;\n"));
	}

	#[test]
	fn a_missing_annotation_is_inferred() {
		let b = binding("let s = \"hello\";");
		assert!(matches!(b.typ.item, Type::Hole));
	}

	#[test]
	fn an_exported_binding_needs_its_type() {
		assert!(!parses("module M |=\nexport s\nlet s = 1;\n"));
		assert!(parses("module M |=\nexport s\nlet s : Int = 1;\n"));
	}

	#[test]
	fn extern_is_still_an_identifier() {
		assert_eq!(binding("let extern : Int = 1;").name.item, "extern");
	}

	#[test]
	fn undefined_definition_is_still_none() {
		let b = binding("let x\n    : Int\n    = _\n;");
		assert!(b.value.is_none());
	}

	// ---- patterns ----

	#[test]
	fn nullary_constructor_before_star_or_plus() {
		assert!(parses(
			"module T |=\nlet f\n    : (Maybe Int * Int) -> Int\n    = @ ? (Maybe:Nil * x) -> x ? (Maybe:Val y * x) -> x\n    ;\n;\n"
		));
		assert!(parses(
			"module T |=\nlet f\n    : (Maybe Int + Int) -> Int\n    = @ ? (Maybe:Nil +) -> 0 ? (+ Maybe:Nil) -> 1 ? (Maybe:Val y +) -> y ? (+ Maybe:Val z) -> z\n    ;\n;\n"
		));
	}

	// ---- binder annotations and named implicit arguments ----

	/// the annotation of the first implicit binder of `let f : [<binder>] -> Int = _;`
	fn first_binder(header: &str) -> Constraint {
		binding(&format!("let f : [{header}] -> Int = _;")).constraints[0]
			.item
			.clone()
	}

	#[test]
	fn a_binder_annotation_may_be_any_type() {
		// a class, a promoted data type and a kind are what they were
		let c = first_binder("m : Monad");
		assert!(c.kind.is_none() && c.class_names.len() == 1);
		let c = first_binder("a : Eq, Ord");
		assert!(c.kind.is_none() && c.class_names.len() == 2);
		assert_eq!(first_binder("a : Type").kind, Some(KindAst::Type));
		assert!(matches!(
			first_binder("f : Type -> Type").kind,
			Some(KindAst::Arrow(..))
		));
		assert!(matches!(
			first_binder("f : (Type -> Type) -> Type").kind,
			Some(KindAst::Arrow(..))
		));
		// anything with an application in it is a type of its own
		for src in [
			"l : List Int",
			"xs : Vec n a",
			"p : (Int * Int)",
			"g : Int -> List Int",
			"h : List (List Int) -> Nat",
		] {
			let c = first_binder(src);
			assert!(
				matches!(c.kind, Some(KindAst::Term(_))) && c.class_names.is_empty(),
				"{src}"
			);
		}
		// as an implicit binder in a signature too
		assert!(parses(
			"module T |=\nlet f : [xs : List Int] -> Int = _;\n;\n"
		));
		// old header parameters are rejected
		assert!(!parses("module T |=\nlet f (l : List Int) : Int = _;\n;\n"));
	}

	#[test]
	fn a_named_argument_is_not_a_list() {
		// `[n = 2]` names a parameter; `[n, 2]` and `[2]` are still lists
		let Expr::App(f, arg) = val("g [n = 2]") else {
			panic!("not an application")
		};
		assert!(matches!(f.item, Expr::Qualified(_)));
		assert!(matches!(&arg.item, Expr::Named(n, _) if n.item == "n"));
		let Expr::App(_, arg) = val("g [n, 2]") else {
			panic!("not an application")
		};
		assert!(!matches!(arg.item, Expr::Named(..)));
		// several, between explicit arguments, with a full expression as the value
		let Expr::App(_, last) = val("B [as = [Int, Int]] [b = Int] id add") else {
			panic!("not an application")
		};
		assert!(matches!(last.item, Expr::Qualified(_)));
		// in a type, as the argument of an application
		assert!(parses(
			"module T |=\nlet x : Equal Nat (f [n = 2] 1) 3 = Equal:Refl;\n;\n"
		));
		// not a parameter list: a name and `=` must both be there
		assert!(!parses("module T |=\nlet x : Int = g [n = ];\n;\n"));
		assert!(!parses("module T |=\nlet x : Int = g [n = 2;\n;\n"));
	}

	// ---- what must still be rejected ----

	#[test]
	fn missing_operands_are_still_errors() {
		assert!(!parses("module T |=\nlet x\n    : Int\n    = Int ->\n;\n"));
		assert!(!parses("module T |=\nlet x\n    : Int\n    = + Int\n;\n"));
		assert!(!parses("module T |=\nlet x\n    : -> Int\n    = _\n;\n"));
	}
}
