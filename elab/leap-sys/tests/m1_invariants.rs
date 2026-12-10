//! Integration test verifying forked-lane `PROT_NONE` reservation over the zygote's private arena
//! (Astra Finding #9 / Fable Finding 2.2) and cleared `is_priv_ptr` classification.
#![forbid(unsafe_code)]

#[test]
fn forked_lane_reserves_old_private_arena_prot_none_and_clears_classification() {
    leap_sys::allocator::freeze_base();
    let (priv_lo, priv_hi) = leap_sys::allocator::private_arena();
    assert!(priv_lo != 0 && priv_hi > priv_lo, "zygote private arena must be mapped");
    assert!(leap_sys::allocator::is_priv_ptr(priv_lo as *const u8));

    match leap_sys::process::fork_process().expect("fork") {
        None => {
            leap_sys::allocator::after_fork();
            assert_eq!(leap_sys::allocator::private_arena(), (0, 0));
            assert!(!leap_sys::allocator::is_priv_ptr(priv_lo as *const u8));
            assert!(leap_sys::allocator::is_old_priv_ptr(priv_lo as *const u8));
            assert_eq!(leap_sys::allocator::old_private_arena(), (priv_lo, priv_hi));

            // Confirm `[priv_lo, priv_hi)` is explicitly reserved as `---p` (`PROT_NONE`) in `/proc/self/maps`.
            let maps = std::fs::read_to_string("/proc/self/maps").expect("read /proc/self/maps");
            let mut found = false;
            for line in maps.lines() {
                let mut parts = line.split_whitespace();
                let Some(range) = parts.next() else { continue };
                let Some(perms) = parts.next() else { continue };
                let Some((a, b)) = range.split_once('-') else { continue };
                let (Ok(start), Ok(end)) = (usize::from_str_radix(a, 16), usize::from_str_radix(b, 16)) else {
                    continue;
                };
                if start <= priv_lo && end >= priv_hi {
                    assert_eq!(perms, "---p", "old priv_arena [{priv_lo:#x}..{priv_hi:#x}) must be PROT_NONE, got {line}");
                    found = true;
                    break;
                }
            }
            assert!(found, "old priv_arena [{priv_lo:#x}..{priv_hi:#x}) missing from child /proc/self/maps");
            leap_sys::process::exit_now(0);
        }
        Some(pid) => {
            let raw = leap_sys::process::wait(pid).expect("waitpid");
            assert_eq!(raw, 0, "child failed PROT_NONE guard check with wait status {raw:#x}");
        }
    }
}
