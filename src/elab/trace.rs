//! `-e` / `--elaborate-debug`: progress output for the elaborator, on stderr.
//!
//! Every line starts with `[elab +<seconds since the trace started>]`. A watchdog thread reports
//! the item that is being elaborated while it is still running, so a definition that never
//! finishes is named without waiting for it to return (the usual "where does it hang?" question).
//! The elaborator only pays for a `None` check when the flag is off.

use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

use crate::parser::Span;

/// How long an item runs before the watchdog first mentions it, and how often after that.
const WATCHDOG_AFTER: Duration = Duration::from_secs(2);
const WATCHDOG_TICK: Duration = Duration::from_millis(250);

/// What the elaborator is doing right now, as shown by the watchdog.
#[derive(Default)]
struct Current {
	/// the nest of items being elaborated, outermost first, each with its start time
	stack: Vec<(String, Instant)>,
	/// a free-form note about the step inside the innermost item
	note: String,
}

pub struct Trace {
	t0: Instant,
	current: Arc<Mutex<Current>>,
	stop: Arc<AtomicBool>,
	/// per source id: file name and the byte offset at which each line starts
	sources: Vec<(String, Vec<usize>)>,
}

impl Trace {
	pub fn new() -> Trace {
		let t0 = Instant::now();
		let current = Arc::new(Mutex::new(Current::default()));
		let stop = Arc::new(AtomicBool::new(false));
		{
			let current = Arc::clone(&current);
			let stop = Arc::clone(&stop);
			thread::spawn(move || {
				let mut last: Option<(String, Instant)> = None;
				while !stop.load(Ordering::Relaxed) {
					thread::sleep(WATCHDOG_TICK);
					let snap = match current.lock() {
						Ok(c) => c.stack.last().cloned().map(|s| (s, c.note.clone())),
						Err(_) => None,
					};
					let Some(((label, started), note)) = snap else {
						last = None;
						continue;
					};
					let age = started.elapsed();
					if age < WATCHDOG_AFTER {
						continue;
					}
					// at most one line per `WATCHDOG_AFTER` for the same item
					let due = match &last {
						Some((l, at)) if *l == label => at.elapsed() >= WATCHDOG_AFTER,
						_ => true,
					};
					if due {
						let note = if note.is_empty() {
							String::new()
						} else {
							format!("  ({note})")
						};
						eprintln!(
							"[elab +{:.3}s] ... still in `{}` after {:.1}s{}",
							t0.elapsed().as_secs_f64(),
							label,
							age.as_secs_f64(),
							note
						);
						last = Some((label, Instant::now()));
					}
				}
			});
		}
		Trace {
			t0,
			current,
			stop,
			sources: Vec::new(),
		}
	}

	/// the source files, indexed by `Span::source_id`, so `loc` can name `file:line`
	pub fn set_sources(&mut self, sources: impl IntoIterator<Item = (String, String)>) {
		self.sources = sources
			.into_iter()
			.map(|(name, text)| {
				let mut starts = vec![0];
				starts.extend(text.match_indices('\n').map(|(i, _)| i + 1));
				(name, starts)
			})
			.collect();
	}

	/// `file:line` of a span (the file is shortened to its last two path components)
	pub fn loc(&self, span: Span) -> String {
		let Some((name, starts)) = self.sources.get(span.source_id) else {
			return format!("#{}@{}", span.source_id, span.start);
		};
		let line = starts.partition_point(|&s| s <= span.start);
		let short: Vec<&str> = name.rsplit('/').take(2).collect();
		let short = short.into_iter().rev().collect::<Vec<_>>().join("/");
		format!("{short}:{line}")
	}

	/// one progress line
	pub fn line(&self, msg: impl AsRef<str>) {
		eprintln!(
			"[elab +{:.3}s] {}",
			self.t0.elapsed().as_secs_f64(),
			msg.as_ref()
		);
	}

	/// start of an item; pair with `leave`
	pub fn enter(&self, label: impl Into<String>) {
		if let Ok(mut c) = self.current.lock() {
			c.stack.push((label.into(), Instant::now()));
			c.note.clear();
		}
	}

	/// end of the innermost item; returns how long it ran
	pub fn leave(&self) -> Duration {
		match self.current.lock() {
			Ok(mut c) => {
				c.note.clear();
				c.stack.pop().map(|(_, t)| t.elapsed()).unwrap_or_default()
			}
			Err(_) => Duration::ZERO,
		}
	}

	/// what the innermost item is doing, for the watchdog
	pub fn note(&self, note: impl Into<String>) {
		if let Ok(mut c) = self.current.lock() {
			c.note = note.into();
		}
	}
}

impl Drop for Trace {
	fn drop(&mut self) {
		self.stop.store(true, Ordering::Relaxed);
	}
}

pub fn ms(d: Duration) -> String {
	format!("{:.1}ms", d.as_secs_f64() * 1000.0)
}
