//! Stop a build or kernel worker when the process supervising it dies.
use std::process::Command;

#[cfg(target_os = "linux")]
pub fn configure(command: &mut Command) {
    use std::os::unix::process::CommandExt;
    let parent = std::process::id() as libc::pid_t;
    unsafe {
        command.pre_exec(move || {
            if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) != 0 {
                return Err(std::io::Error::last_os_error());
            }
            if libc::getppid() != parent { libc::_exit(1); }
            Ok(())
        });
    }
}

#[cfg(target_os = "macos")]
pub fn configure(command: &mut Command) {
    command.env("LEAP_SUPERVISOR_PID", std::process::id().to_string());
}

#[cfg(target_os = "macos")]
pub fn watch_parent() {
    let Ok(value) = std::env::var("LEAP_SUPERVISOR_PID") else { return };
    let parent = value.parse::<libc::pid_t>().expect("supervisor pid");
    std::thread::spawn(move || loop {
        if unsafe { libc::getppid() } != parent { unsafe { libc::_exit(1); } }
        std::thread::sleep(std::time::Duration::from_millis(250));
    });
}
