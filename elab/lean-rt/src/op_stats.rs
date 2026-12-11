//! Operations the interpreter ran per program, in `op-stats` builds: the measure of the interpreter's own work per
//! function that compiled code would replace, on every thread of the process.
use std::sync::Mutex;

static RAN: Mutex<Option<rustc_hash::FxHashMap<usize, u64>>> = Mutex::new(None);

/// `n` operations run in the program at `prog`.
pub(crate) fn add(prog: usize, n: u64) {
    if n != 0 {
        *RAN.lock().unwrap().get_or_insert_with(Default::default).entry(prog).or_insert(0) += n;
    }
}

/// The operations run per program address since the last call.
pub fn take() -> Vec<(usize, u64)> {
    RAN.lock().unwrap().take().map(|m| m.into_iter().collect()).unwrap_or_default()
}
