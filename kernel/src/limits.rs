//! Lean's limits on a declaration check: the heartbeat budget, recursion depth and cancellation token `addDecl` passes.
//! As stock's kernel calls `check_system` when it infers a type, takes a weak head step or compares
//! two terms, the engine takes a heartbeat at each type inference, head reduction step and conversion step, from the
//! [`Budget`] it checks the declaration with. Once the budget is spent or the check is cancelled, every heartbeat fails,
//! and the check of the declaration fails with `deterministicTimeout` or `interrupted` whatever the engine made of the
//! failures: a limit only rejects.
use crate::error::{Diagnostic, Error, KernelException};
use std::cell::Cell;
use std::sync::atomic::{AtomicBool, Ordering};

pub(crate) const DEFAULT_NAT_MAX_SIZE: u64 = 128 * 1024 * 1024;

/// Lean uses strtoull in base 10, checks the end pointer and ignores errno.
/// A representable negative magnitude wraps, but either sign of overflow saturates.
fn parse_nat_max_size(mut text: &[u8]) -> u64 {
    while let [b' ' | b'\t'..=b'\r', rest @ ..] = text {
        text = rest;
    }
    let negative = text.first() == Some(&b'-');
    if negative || text.first() == Some(&b'+') {
        text = &text[1..];
    }
    if text.is_empty() || !text.iter().all(u8::is_ascii_digit) {
        return DEFAULT_NAT_MAX_SIZE;
    }
    let mut value = 0u64;
    for &digit in text {
        let Some(next) = value.checked_mul(10).and_then(|n| n.checked_add(u64::from(digit - b'0'))) else {
            return u64::MAX;
        };
        value = next;
    }
    if negative { value.wrapping_neg() } else { value }
}

fn process_nat_max_size() -> u64 {
    static SIZE: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    *SIZE.get_or_init(|| match std::env::var_os("LEAN_NAT_MAX_SIZE") {
        Some(text) => parse_nat_max_size(text.as_encoded_bytes()),
        None => DEFAULT_NAT_MAX_SIZE,
    })
}

static NEVER: AtomicBool = AtomicBool::new(false);

thread_local! {
    /// The limits of the declarations this thread declares.
    static DECLARING: Cell<Limits> = Cell::new(Limits {
        nat_max_size: process_nat_max_size(),
        ..Limits::none()
    });
}

#[derive(Clone, Copy)]
enum Exceeded { Heartbeats, Cancelled }

/// Declare with a budget of `heartbeats` and `max_rec_depth` for each declaration's check, none with 0,
/// cancelled once `cancel` is set (an async-signal-safe store, so a signal handler can set it): the checks of the
/// definitions, theorems, opaque constants and axioms `f` declares, on whichever thread checks them.
pub fn with_limits<T>(heartbeats: u64, max_rec_depth: u32, cancel: &'static AtomicBool, f: impl FnOnce() -> T) -> T {
    struct Restore(Limits);
    impl Drop for Restore {
        fn drop(&mut self) { DECLARING.set(self.0) }
    }
    let limits = Limits {
        heartbeats: if heartbeats == 0 { u64::MAX } else { heartbeats },
        max_rec_depth,
        cancel: CancelToken(cancel),
        nat_max_size: DECLARING.get().nat_max_size,
    };
    let _restore = Restore(DECLARING.replace(limits));
    f()
}

/// A check's cancellation flag, which a signal handler can set while the check runs.
#[derive(Clone, Copy)]
pub(crate) struct CancelToken(&'static AtomicBool);

impl CancelToken {
    /// The flag no one sets.
    pub(crate) const fn never() -> Self {
        CancelToken(&NEVER)
    }

    /// Whether the flag is set at this poll: each poll reads it afresh, since a signal handler can set it between two.
    pub(crate) fn poll(&mut self) -> bool {
        self.0.load(Ordering::Relaxed)
    }
}

/// The limits of a declaration's check.
#[derive(Clone, Copy)]
pub(crate) struct Limits {
    heartbeats: u64,
    max_rec_depth: u32,
    pub(crate) nat_max_size: u64,
    cancel: CancelToken,
}

impl Limits {
    /// No limit and no cancellation.
    pub(crate) const fn none() -> Self {
        Limits { heartbeats: u64::MAX, max_rec_depth: 0, nat_max_size: DEFAULT_NAT_MAX_SIZE, cancel: CancelToken::never() }
    }

    /// Those of the declarations this thread declares now.
    pub(crate) fn declaring() -> Self {
        DECLARING.get()
    }

    pub(crate) fn max_rec_depth(self) -> u32 {
        self.max_rec_depth
    }

}

/// What is left of a check's limits: the heartbeats left, its cancellation flag, and the limit it reached.
pub(crate) struct Budget {
    left: u64,
    cancel: CancelToken,
    reached: Option<Exceeded>,
}

impl Budget {
    /// No limit: what an engine checks with outside a declaration's check.
    pub(crate) const fn unlimited() -> Self {
        Budget { left: u64::MAX, cancel: CancelToken::never(), reached: None }
    }

    /// `heartbeats` heartbeats, never cancelled.
    pub(crate) const fn fixed(heartbeats: u64) -> Self {
        Budget { left: heartbeats, cancel: CancelToken::never(), reached: None }
    }

    /// Spend what is left: every later heartbeat fails.
    pub(crate) fn stop(&mut self) {
        self.left = 0;
    }

    /// Whether every heartbeat fails from now on: the budget is spent, stopped or cancelled.
    pub(crate) fn spent(&self) -> bool {
        self.left == 0 || self.reached.is_some()
    }

    /// A declaration check's budget within `limits`.
    pub(crate) fn from(limits: Limits) -> Self {
        Budget { left: limits.heartbeats, cancel: limits.cancel, reached: None }
    }

    /// Take a heartbeat: the error that stops the check, if it is cancelled or its budget is spent.
    #[inline]
    pub(crate) fn beat(&mut self) -> Result<(), Error> {
        let limit = if self.cancel.poll() {
            Exceeded::Cancelled
        } else {
            match self.left {
                0 => Exceeded::Heartbeats,
                u64::MAX => return Ok(()),
                left => {
                    self.left = left - 1;
                    return Ok(());
                }
            }
        };
        self.reached = Some(limit);
        Err(exceeded(limit))
    }

    /// The check's verdict `r`, or the limit it reached, which overrides the verdict.
    pub(crate) fn finish<T>(&self, r: crate::check::Result<T>) -> crate::check::Result<T> {
        match self.reached {
            None => r,
            Some(limit) => Err(exceeded(limit)),
        }
    }
}

/// The NBE engine's nesting limit for a check. Lean permits sixteen kernel frames per configured
/// elaborator recursion level; the engine's physical ceiling still bounds its stack use.
pub(crate) fn recursion_limit(configured: u32, physical: u32) -> u32 {
    if configured == 0 { physical } else { physical.min(configured.saturating_mul(16)) }
}

fn exceeded(limit: Exceeded) -> Error {
    let (exception, message) = match limit {
        Exceeded::Heartbeats => (KernelException::DeterministicTimeout, "deterministic timeout"),
        Exceeded::Cancelled => (KernelException::Interrupted, "interrupted"),
    };
    Error::Unsupported(Diagnostic::resource(exception, message))
}

#[cfg(test)]
include!("../tests/unit/limits.rs");
