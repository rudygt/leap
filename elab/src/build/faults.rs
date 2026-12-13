//! The faults the checkpoint tests inject into a build, compiled only into a binary built with the `fault-injection`
//! feature (the tests' gate builds one in a target directory of its own): each names the module it acts after and
//! acts once, its marker created exclusively, so no other module and no second thread can take it.
//! - `LEAP_TEST_CRASH_MODULE` (marker `crashed` in `LEAP_TEST_CRASH_DIR`): the module faults after it built;
//! - `LEAP_TEST_KILL_KERNEL_MODULE` (marker `kernel_killed` in `LEAP_TEST_KILL_KERNEL_DIR`, holding the process id it
//!   killed): after the module built, the kernel process serving its session is killed.
use std::io::Write;

/// Create `dir`'s `marker` holding `content`; whether this call created it (none had before).
fn claim(dir: &std::ffi::OsStr, marker: &str, content: &str) -> bool {
    match std::fs::OpenOptions::new().write(true).create_new(true).open(std::path::Path::new(dir).join(marker)) {
        Ok(mut file) => {
            file.write_all(content.as_bytes()).expect("write an injected fault's marker");
            true
        }
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => false,
        Err(e) => panic!("create an injected fault's marker {marker}: {e}"),
    }
}

/// Whether module `m`, just built, faults: once, when it is `LEAP_TEST_CRASH_MODULE`, recorded as its module thread's
/// fault.
pub(super) fn crash(m: &str) -> bool {
    let (Some(target), Some(dir)) = (std::env::var_os("LEAP_TEST_CRASH_MODULE"), std::env::var_os("LEAP_TEST_CRASH_DIR")) else {
        return false;
    };
    if target != m || !claim(&dir, "crashed", m) {
        return false;
    }
    super::threads::record_module_fault(format!("LEAP_TEST_CRASH_MODULE: {m}"));
    true
}

/// After module `m` built: once, when it is `LEAP_TEST_KILL_KERNEL_MODULE`, the kernel process serving its session
/// killed, by the process id the session's endpoint names.
pub(super) fn kill_kernel(m: &str, kernel: Option<&crate::kernel::worker::BuildKernel>) {
    let (Some(target), Some(dir)) = (std::env::var_os("LEAP_TEST_KILL_KERNEL_MODULE"), std::env::var_os("LEAP_TEST_KILL_KERNEL_DIR")) else {
        return;
    };
    if target != m {
        return;
    }
    let pid = kernel.and_then(|k| k.worker_pid()).expect("the module's kernel session");
    if claim(&dir, "kernel_killed", &pid.to_string()) {
        leap_sys::process::kill(pid as i32, false).expect("kill the build's kernel process");
    }
}
