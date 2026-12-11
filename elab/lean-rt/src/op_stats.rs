//! Operations the interpreter ran per program, in `op-stats` builds: the measure of the interpreter's own work per
//! function that compiled code would replace.
use std::cell::RefCell;

thread_local! {
    static RAN: RefCell<rustc_hash::FxHashMap<usize, u64>> = RefCell::new(Default::default());
}

/// `n` operations run in the program at `prog`.
pub(crate) fn add(prog: usize, n: u64) {
    if n != 0 {
        RAN.with_borrow_mut(|m| *m.entry(prog).or_insert(0) += n);
    }
}

/// The operations run on this thread per program address since the last call.
pub fn take() -> Vec<(usize, u64)> {
    RAN.with_borrow_mut(|m| std::mem::take(m).into_iter().collect())
}
