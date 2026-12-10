//! Post-fork lane root validation (`LEAP_CHECK_ROOTS=1`, plan.md Risk 11 / Astra 8).
//!
//! After a forked lane installs its own child-local state and before it touches inherited project
//! data, verify that no lane-visible root or reachable allocation points into the pre-fork
//! zygote-private (`MADV_DONTFORK`, now `PROT_NONE`) address range.
#![forbid(unsafe_code)]

use crate::build::driver::Cx;

fn check_ptr(addr: usize, lo: usize, hi: usize, label: &str) {
    assert!(
        !(addr >= lo && addr < hi),
        "LEAP_CHECK_ROOTS: lane-visible root `{label}` points into pre-fork zygote-private range {addr:#x} in [{lo:#x}, {hi:#x})",
    );
}

/// Traverse lane-visible roots in `cx` and the meta runtime and abort if any pointer lies in
/// `leap_sys::allocator::old_private_arena()`.
pub(super) fn verify_lane_roots(cx: &Cx) {
    let (lo, hi) = leap_sys::allocator::old_private_arena();
    if lo == 0 || lo >= hi {
        return;
    }
    check_ptr(std::ptr::from_ref(cx) as usize, lo, hi, "Cx");
    check_ptr(std::ptr::from_ref(&cx.e) as usize, lo, hi, "Cx.e");
    check_ptr(std::ptr::from_ref(&cx.e.m) as usize, lo, hi, "Cx.e.m");
    check_ptr(std::ptr::from_ref(&*cx.ps) as usize, lo, hi, "Cx.ps");
    if let Some(boot) = &cx.parser_boot {
        check_ptr(std::ptr::from_ref(&**boot) as usize, lo, hi, "Cx.parser_boot");
    }
    for v in cx.renamed.values() {
        check_ptr(v.as_ptr() as usize, lo, hi, "Cx.renamed[]");
    }
    if let Err((addr, what)) = crate::elab::lean_meta::check_lane_roots(lo, hi) {
        panic!(
            "LEAP_CHECK_ROOTS: lane-visible meta root `{what}` points into pre-fork zygote-private range {addr:#x} in [{lo:#x}, {hi:#x})",
        );
    }
}
