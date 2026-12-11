//! Fibers: a machine stack and a saved context, switched on one OS thread (x86-64, System V).
//!
//! A suspended fiber's context is its stack pointer: [`switch`] pushes the callee-saved registers and the floating-point
//! control words on the running stack, saves the stack pointer, and restores another fiber's the same way. A new
//! fiber's stack is laid out as if it had been suspended at the start of [`trampoline`], which calls its entry.
use std::arch::naked_asm;

/// A fiber's stack, as large as the elaboration thread's: deep elaborations run on fibers too.
pub const STACK_BYTES: usize = 1 << 30;
/// The inaccessible pages below a stack, which turn an overflow into a fault rather than a write past it.
const GUARD_BYTES: usize = 1 << 16;

const FIBER_WARM_BYTES: usize = 256 << 10;
const MAX_POOLED_FIBER_STACKS: usize = 16;

static FIBER_STACK_POOL: std::sync::Mutex<Vec<usize>> = std::sync::Mutex::new(Vec::new());

fn unmap_fiber_stack(base: *mut u8) {
    unsafe { libc::munmap(base as *mut libc::c_void, STACK_BYTES + GUARD_BYTES) };
}

fn trim_fiber_stack(base: *mut u8, len: usize) {
    unsafe { libc::madvise(base.add(GUARD_BYTES) as *mut libc::c_void, len, libc::MADV_DONTNEED) };
}

/// Unmap every pooled fiber stack (called at build end so process mappings stay flat).
pub fn drain_fiber_stack_pool() {
    let drained = {
        let _host = leap_sys::allocator::enter_process_heap();
        let mut pool = FIBER_STACK_POOL.lock().unwrap_or_else(|e| e.into_inner());
        std::mem::take(&mut *pool)
    };
    for base in drained {
        unmap_fiber_stack(base as *mut u8);
    }
}

/// A reserved stack (`STACK_BYTES`, committed as it is touched) with a guard below it.
pub struct Stack {
    base: *mut u8,
}

impl Stack {
    pub fn new() -> Stack {
        if leap_sys::allocator::in_module_thread() {
            let popped = {
                let _host = leap_sys::allocator::enter_process_heap();
                FIBER_STACK_POOL.lock().unwrap_or_else(|e| e.into_inner()).pop()
            };
            if let Some(base) = popped {
                return Stack { base: base as *mut u8 };
            }
        }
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
    /// In threaded builds, intra-module fiber reuse skips the per-fiber `MADV_DONTNEED` TLB shootdown;
    /// excess pages beyond the 2 MiB warm top are released once when the stack returns to the pool.
    pub fn release(&self) {
        if leap_sys::allocator::in_module_thread() {
            return;
        }
        trim_fiber_stack(self.base, STACK_BYTES);
    }
}

impl Drop for Stack {
    fn drop(&mut self) {
        if leap_sys::allocator::in_module_thread() {
            // Trim only pages below the 2 MiB warm top; if the fiber stayed within 2 MiB,
            // Linux finds zero PTEs in this range and issues zero TLB shootdowns.
            trim_fiber_stack(self.base, STACK_BYTES - FIBER_WARM_BYTES);
            let mut returned = false;
            {
                let _host = leap_sys::allocator::enter_process_heap();
                let mut pool = FIBER_STACK_POOL.lock().unwrap_or_else(|e| e.into_inner());
                if pool.len() < MAX_POOLED_FIBER_STACKS {
                    pool.push(self.base as usize);
                    returned = true;
                }
            }
            if returned {
                return;
            }
        }
        unmap_fiber_stack(self.base);
    }
}

/// A suspended fiber's stack pointer.
pub type Sp = *mut u8;

/// Suspend the running fiber, saving its stack pointer at `save`, and resume the one suspended at `to`.
///
/// # Safety
/// `to` is a stack pointer [`switch`] saved or [`prepare`] made, of a fiber not running.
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
#[unsafe(naked)]
unsafe extern "C" fn trampoline() {
    naked_asm!("mov rdi, r12", "call r13", "ud2")
}

/// The stack pointer of a fiber on `stack` that, switched to, runs `entry(arg)`.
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
