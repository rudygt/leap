//! The faults the checkpoint tests inject into a build, compiled only into their binary (the `fault-injection` feature,
//! which the `checkpoints` test target requires): a module that faults once after it built (`LEAP_TEST_CRASH_MODULE`,
//! marked in `LEAP_TEST_CRASH_DIR`), and the build's kernel process killed once after a module whose `#eval` asked for
//! it (`killed` in `LEAP_TEST_KILL_KERNEL_ONCE`).

/// Whether module `m`, just built, faults: the first time it is `LEAP_TEST_CRASH_MODULE`'s, recorded as its module
/// thread's fault.
pub(super) fn crash(m: &str) -> bool {
    let (Some(target), Some(dir)) = (std::env::var_os("LEAP_TEST_CRASH_MODULE"), std::env::var_os("LEAP_TEST_CRASH_DIR")) else {
        return false;
    };
    let marker = std::path::Path::new(&dir).join("crashed");
    if target != m || marker.is_file() {
        return false;
    }
    std::fs::write(&marker, b"").expect("mark the injected crash");
    super::threads::record_module_fault(format!("LEAP_TEST_CRASH_MODULE: {m}"));
    true
}

/// After a module whose `#eval` asked for it, the first time: the kernel process serving the module's session killed,
/// by the process id the session's endpoint names.
pub(super) fn kill_kernel(kernel: Option<&crate::kernel::worker::BuildKernel>) {
    let Some(dir) = std::env::var_os("LEAP_TEST_KILL_KERNEL_ONCE") else { return };
    let dir = std::path::PathBuf::from(dir);
    let done = dir.join("kernel_killed");
    if !dir.join("killed").is_file() || done.is_file() {
        return;
    }
    let pid = kernel.and_then(|k| k.worker_pid()).expect("the module's kernel session");
    std::fs::write(&done, b"").expect("mark the injected kernel kill");
    leap_sys::process::kill(pid as i32, false).expect("kill the build's kernel process");
}
