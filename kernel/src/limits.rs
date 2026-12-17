//! Lean's limits on a declaration check: the heartbeat budget, recursion depth and cancellation token `addDecl` passes.
//! As stock's kernel calls `check_system` when it infers a type, takes a weak head step or compares
//! two terms, the engine takes a heartbeat at each type inference, head reduction step and conversion step, from the
//! [`Budget`] it checks the declaration with. Once the budget is spent or the check is cancelled, every heartbeat fails,
//! and the limit overrides the verdict. The engine also checks the live size of its store on its first
//! successful heartbeat and every 4096 heartbeats thereafter. Exceeding five GiB stops the engine.
//! The first limit reached determines the diagnostic.
use crate::error::{Diagnostic, Error, KernelException};
use std::cell::Cell;
use std::sync::atomic::{AtomicBool, Ordering};

static NEVER: AtomicBool = AtomicBool::new(false);

thread_local! {
    /// The limits of the declarations this thread declares.
    static DECLARING: Cell<Limits> = const { Cell::new(Limits::none()) };
}

#[derive(Clone, Copy)]
enum Exceeded { Heartbeats, Cancelled, Memory }

/// Declare with a budget of `heartbeats` and `max_rec_depth` for each declaration's check, none with 0,
/// cancelled once `cancel` is set (an async-signal-safe store, so a signal handler can set it): the checks of the
/// definitions, theorems, opaque constants and axioms `f` declares, on whichever thread checks them.
pub fn with_limits<T>(heartbeats: u64, max_rec_depth: u32, cancel: &'static AtomicBool, f: impl FnOnce() -> T) -> T {
    struct Restore(Limits);
    impl Drop for Restore {
        fn drop(&mut self) { DECLARING.set(self.0) }
    }
    let limits = Limits { heartbeats: if heartbeats == 0 { u64::MAX } else { heartbeats }, max_rec_depth, cancel: CancelToken(cancel) };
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
    cancel: CancelToken,
}

impl Limits {
    /// No limit and no cancellation.
    pub(crate) const fn none() -> Self {
        Limits { heartbeats: u64::MAX, max_rec_depth: 0, cancel: CancelToken::never() }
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
    until_sample: u32,
}

impl Budget {
    /// Unlimited heartbeats and no cancellation. The store limit still applies.
    pub(crate) const fn unlimited() -> Self {
        Budget { left: u64::MAX, cancel: CancelToken::never(), reached: None, until_sample: 0 }
    }

    /// `heartbeats` heartbeats, never cancelled.
    pub(crate) const fn fixed(heartbeats: u64) -> Self {
        Budget { left: heartbeats, cancel: CancelToken::never(), reached: None, until_sample: 0 }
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
        Budget { left: limits.heartbeats, cancel: limits.cancel, reached: None, until_sample: 0 }
    }

    /// Poll on the first successful heartbeat and every 4096 thereafter, even with unlimited heartbeats.
    #[inline]
    pub(crate) fn sample_due(&mut self) -> bool {
        if self.until_sample == 0 {
            self.until_sample = 4095;
            true
        } else {
            self.until_sample -= 1;
            false
        }
    }

    /// The live rows of one evaluator store at a poll. This excludes spare capacity,
    /// heap payloads such as large numerals, and allocations between polls.
    pub(crate) fn check_store(&mut self, live: usize) -> Result<(), Error> {
        if live > 5 << 30 {
            return Err(self.exhaust_memory());
        }
        Ok(())
    }

    pub(crate) fn exhaust_memory(&mut self) -> Error {
        if let Some(reached) = self.reached {
            return exceeded(reached);
        }
        self.reached = Some(Exceeded::Memory);
        exceeded(Exceeded::Memory)
    }

    pub(crate) fn memory_exceeded(&self) -> bool {
        matches!(self.reached, Some(Exceeded::Memory))
    }

    /// Only the synthetic stop for a missing native verdict can request a retry.
    pub(crate) fn may_retry(&self) -> bool {
        !matches!(self.reached, Some(Exceeded::Memory | Exceeded::Cancelled))
    }

    /// Take a heartbeat: the error that stops the check, if it is cancelled or its budget is spent.
    #[inline]
    pub(crate) fn beat(&mut self) -> Result<(), Error> {
        let cancelled = self.cancel.poll();
        let limit = if let Some(reached) = self.reached {
            reached
        } else if cancelled {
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
        Exceeded::Memory => (KernelException::ExcessiveMemory, "evaluator memory limit exceeded"),
        Exceeded::Heartbeats => (KernelException::DeterministicTimeout, "deterministic timeout"),
        Exceeded::Cancelled => (KernelException::Interrupted, "interrupted"),
    };
    Error::Unsupported(Diagnostic::resource(exception, message))
}

#[cfg(test)]
include!("../tests/unit/limits.rs");
