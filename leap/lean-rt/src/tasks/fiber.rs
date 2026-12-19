//! Fibers: a machine stack and a saved context, switched on one OS thread (x86-64 System V, AArch64 AAPCS64).
//!
//! A suspended fiber's context is its stack pointer: [`switch`] pushes the callee-saved registers and the floating-point
//! control words on the running stack, saves the stack pointer, and restores another fiber's the same way. A new
//! fiber's stack is laid out as if it had been suspended at the start of [`trampoline`], which calls its entry.
use std::arch::naked_asm;

/// A fiber's stack, as large as the elaboration thread's: deep elaborations run on fibers too.
pub const STACK_BYTES: usize = 1 << 30;
/// The inaccessible pages below a stack, which turn an overflow into a fault rather than a write past it.
const GUARD_BYTES: usize = 1 << 16;

/// A reserved stack (`STACK_BYTES`, committed as it is touched) with a guard below it.
pub struct Stack {
    base: *mut u8,
}

impl Stack {
    pub fn new() -> Stack {
        let size = STACK_BYTES + GUARD_BYTES;
        let base = unsafe {
            libc::mmap(std::ptr::null_mut(), size, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE, -1, 0)
        };
        assert!(base != libc::MAP_FAILED, "reserving a fiber's stack");
        unsafe { libc::mprotect(base, GUARD_BYTES, libc::PROT_NONE) };
        Stack { base: base as *mut u8 }
    }
    /// The stack's highest address, where it starts.
    pub fn top(&self) -> usize {
        self.base as usize + GUARD_BYTES + STACK_BYTES
    }
    /// The guard below the stack, `[low, high)`.
    pub fn guard(&self) -> (usize, usize) {
        (self.base as usize, self.base as usize + GUARD_BYTES)
    }
    /// Give the pages a finished fiber touched back to the system, keeping the reservation.
    pub fn release(&self) {
        unsafe { libc::madvise(self.base.add(GUARD_BYTES) as *mut libc::c_void, STACK_BYTES, libc::MADV_DONTNEED) };
    }
}

impl Drop for Stack {
    fn drop(&mut self) {
        unsafe { libc::munmap(self.base as *mut libc::c_void, STACK_BYTES + GUARD_BYTES) };
    }
}

/// A suspended fiber's stack pointer.
pub type Sp = *mut u8;

/// Suspend the running fiber, saving its stack pointer at `save`, and resume the one suspended at `to`.
///
/// # Safety
/// `to` is a stack pointer [`switch`] saved or [`prepare`] made, of a fiber not running.
#[cfg(target_arch = "x86_64")]
#[unsafe(naked)]
pub unsafe extern "C" fn switch(save: *mut Sp, to: Sp) {
    naked_asm!(
        "push rbp",
        "push rbx",
        "push r12",
        "push r13",
        "push r14",
        "push r15",
        "sub rsp, 8",
        "stmxcsr [rsp]",
        "fnstcw [rsp + 4]",
        "mov [rdi], rsp",
        "mov rsp, rsi",
        "ldmxcsr [rsp]",
        "fldcw [rsp + 4]",
        "add rsp, 8",
        "pop r15",
        "pop r14",
        "pop r13",
        "pop r12",
        "pop rbx",
        "pop rbp",
        "ret",
    )
}

/// A new fiber's first code: its entry (`r13`) with its argument (`r12`). The entry never returns.
#[cfg(target_arch = "x86_64")]
#[unsafe(naked)]
unsafe extern "C" fn trampoline() {
    naked_asm!("mov rdi, r12", "call r13", "ud2")
}

/// The stack pointer of a fiber on `stack` that, switched to, runs `entry(arg)`.
#[cfg(target_arch = "x86_64")]
pub fn prepare(stack: &Stack, entry: extern "C" fn(usize) -> !, arg: usize) -> Sp {
    // From the stack pointer up: the control words, r15, r14, r13, r12, rbx, rbp, the return address.
    let top = stack.top() & !15;
    let sp = (top - 64) as *mut u64;
    unsafe {
        // MXCSR's and the x87 control word's defaults.
        *sp = 0x1f80 | (0x037f << 32);
        *sp.add(1) = 0;
        *sp.add(2) = 0;
        *sp.add(3) = entry as usize as u64;
        *sp.add(4) = arg as u64;
        *sp.add(5) = 0;
        *sp.add(6) = 0;
        *sp.add(7) = trampoline as *const () as usize as u64;
    }
    sp as Sp
}

/// Suspend the running fiber, saving its stack pointer at `save`, and resume the one suspended at `to`.
///
/// The frame, from the stack pointer up (176 bytes, keeping it 16-byte aligned): x19-x28, x29 (frame pointer), x30
/// (the return address), d8-d15 (the low halves of v8-v15, which AAPCS64 makes callee-saved), FPCR, and a pad.
///
/// # Safety
/// `to` is a stack pointer [`switch`] saved or [`prepare`] made, of a fiber not running.
#[cfg(target_arch = "aarch64")]
#[unsafe(naked)]
pub unsafe extern "C" fn switch(save: *mut Sp, to: Sp) {
    naked_asm!(
        "sub sp, sp, #176",
        "stp x19, x20, [sp, #0]",
        "stp x21, x22, [sp, #16]",
        "stp x23, x24, [sp, #32]",
        "stp x25, x26, [sp, #48]",
        "stp x27, x28, [sp, #64]",
        "stp x29, x30, [sp, #80]",
        "stp d8, d9, [sp, #96]",
        "stp d10, d11, [sp, #112]",
        "stp d12, d13, [sp, #128]",
        "stp d14, d15, [sp, #144]",
        "mrs x9, fpcr",
        "str x9, [sp, #160]",
        "mov x9, sp",
        "str x9, [x0]",
        "mov sp, x1",
        "ldr x9, [sp, #160]",
        "msr fpcr, x9",
        "ldp x19, x20, [sp, #0]",
        "ldp x21, x22, [sp, #16]",
        "ldp x23, x24, [sp, #32]",
        "ldp x25, x26, [sp, #48]",
        "ldp x27, x28, [sp, #64]",
        "ldp x29, x30, [sp, #80]",
        "ldp d8, d9, [sp, #96]",
        "ldp d10, d11, [sp, #112]",
        "ldp d12, d13, [sp, #128]",
        "ldp d14, d15, [sp, #144]",
        "add sp, sp, #176",
        "ret",
    )
}

/// A new fiber's first code: its entry (`x20`) with its argument (`x19`). The entry never returns.
#[cfg(target_arch = "aarch64")]
#[unsafe(naked)]
unsafe extern "C" fn trampoline() {
    naked_asm!("mov x0, x19", "blr x20", "brk #1")
}

/// The stack pointer of a fiber on `stack` that, switched to, runs `entry(arg)`.
#[cfg(target_arch = "aarch64")]
pub fn prepare(stack: &Stack, entry: extern "C" fn(usize) -> !, arg: usize) -> Sp {
    // `switch`'s frame (22 words): x19 = arg, x20 = entry, x21-x28, x29 = 0 (the end of the frame chain),
    // x30 = trampoline (where `ret` goes), d8-d15, FPCR = 0 (round to nearest, no traps: the default), the pad.
    let top = stack.top() & !15;
    let sp = (top - 176) as *mut u64;
    unsafe {
        for i in 0..22 {
            *sp.add(i) = 0;
        }
        *sp = arg as u64;
        *sp.add(1) = entry as usize as u64;
        *sp.add(11) = trampoline as *const () as usize as u64;
    }
    sp as Sp
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::hint::black_box;

    const ROUNDS: u64 = 200_000;

    /// What the main loop and the fiber share: their stack pointers, and the fiber's running totals.
    struct Shared {
        main: Sp,
        fiber: Sp,
        n: u64,
        x: f64,
    }

    /// One step of the fiber's own work: enough live integers and floats that the compiler keeps them in callee-saved
    /// registers across `switch` (it clobbers the caller-saved ones), so a register `switch` fails to save or restore
    /// shows in the totals.
    fn fiber_step(a: &mut [u64; 10], f: &mut [f64; 8], n: &mut u64, x: &mut f64) {
        for (i, v) in a.iter_mut().enumerate() {
            *v = v.wrapping_mul(6364136223846793005).wrapping_add(i as u64 + 1);
        }
        for (i, v) in f.iter_mut().enumerate() {
            *v = *v * 0.5 + i as f64 + 0.25;
        }
        *n = n.wrapping_add(a.iter().fold(0, |p, q| p ^ q));
        *x += f.iter().sum::<f64>();
    }

    extern "C" fn entry(arg: usize) -> ! {
        let sh = unsafe { &mut *(arg as *mut Shared) };
        let (mut a, mut f) = (black_box([3u64; 10]), black_box([1.0f64; 8]));
        loop {
            fiber_step(&mut a, &mut f, &mut sh.n, &mut sh.x);
            unsafe { switch(&mut sh.fiber, sh.main) };
        }
    }

    /// The main loop's state, updated around each switch: twelve integers and eight floats in scalars.
    macro_rules! main_step {
        ($i:ident, $f:ident, $k:expr) => {
            for j in 0..12 {
                $i[j] = $i[j].rotate_left(7) ^ ($k + j as u64);
            }
            for j in 0..8 {
                $f[j] = $f[j] * 0.75 + ($k % 13) as f64 + j as f64;
            }
        };
    }

    #[test]
    fn switching_keeps_callee_saved_registers() {
        let stack = Stack::new();
        let mut sh = Shared { main: std::ptr::null_mut(), fiber: std::ptr::null_mut(), n: 0, x: 0.0 };
        sh.fiber = prepare(&stack, entry, &mut sh as *mut Shared as usize);
        let (mut ints, mut floats) = (black_box([5u64; 12]), black_box([2.0f64; 8]));
        for k in 0..ROUNDS {
            main_step!(ints, floats, k);
            unsafe { switch(&mut sh.main, sh.fiber) };
            main_step!(ints, floats, k + 1);
        }
        // The same work without fibers.
        let (mut ri, mut rf) = ([5u64; 12], [2.0f64; 8]);
        let (mut a, mut f, mut n, mut x) = ([3u64; 10], [1.0f64; 8], 0u64, 0.0f64);
        for k in 0..ROUNDS {
            main_step!(ri, rf, k);
            fiber_step(&mut a, &mut f, &mut n, &mut x);
            main_step!(ri, rf, k + 1);
        }
        assert_eq!(ints, ri, "the main loop's integers");
        assert_eq!(floats.map(f64::to_bits), rf.map(f64::to_bits), "the main loop's floats");
        assert_eq!((sh.n, sh.x.to_bits()), (n, x.to_bits()), "the fiber's totals");
    }
}
