-- Reviewed external type interface for `Kernel.Types`.
-- Pure foreign library types are linked from `KernelModel.*Types` before `Kernel.Types` elaborates.
-- Raw Aeneas template is preserved separately in `TypesExternal_Template.lean`.
module
public import Aeneas
public import KernelModel.PollToken
public import KernelModel.PackedTypes
public import KernelModel.BigUintTypes
public import KernelModel.StdTypes
public import KernelModel.CollectionsTypes
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

/-! ### Remaining external types -/

/-- [core::mem::alignment::Alignment]
    Source: '/rustc/library/core/src/mem/alignment.rs', lines 17:0-17:20
    Name pattern: [core::mem::alignment::Alignment]
    Visibility: public -/
@[rust_type "core::mem::alignment::Alignment"]
axiom core.mem.alignment.Alignment : Type

/-- [core::cell::Cell]
    Source: '/rustc/library/core/src/cell.rs', lines 315:0-315:26
    Name pattern: [core::cell::Cell]
    Visibility: public -/
@[rust_type "core::cell::Cell"]
axiom core.cell.Cell (T : Type _) : Type

/-- [leap_kernel::storage::page_cache::Pages]
    Source: 'src/storage/page_cache.rs', lines 32:0-34:1 -/
axiom storage.page_cache.Pages (T : Type _) : Type

/-- [leap_kernel::limits::CancelToken]
    Source: 'src/limits.rs', lines 36:0-36:51 -/
abbrev limits.CancelToken := KernelModel.PollToken

/-- [leap_kernel::parse::checkers::Handle]
    Source: 'src/parse/checkers.rs', lines 10:0-10:41
    Visibility: public -/
axiom parse.checkers.Handle (T : Type _) : Type

/-- [std::sync::once_lock::OnceLock]
    Source: '/rustc/library/std/src/sync/once_lock.rs', lines 109:0-109:22
    Name pattern: [std::sync::once_lock::OnceLock]
    Visibility: public -/
@[rust_type "std::sync::once_lock::OnceLock"]
axiom std.sync.once_lock.OnceLock (T : Type _) : Type

/-- [std::sync::poison::mutex::Mutex]
    Source: '/rustc/library/std/src/sync/poison/mutex.rs', lines 227:0-227:27
    Name pattern: [std::sync::poison::mutex::Mutex]
    Visibility: public -/
@[rust_type "std::sync::poison::mutex::Mutex"]
axiom std.sync.poison.mutex.Mutex (T : Type _) : Type

/-- [core::sync::atomic::private::Align1]
    Source: '/rustc/library/core/src/sync/atomic.rs', lines 261:4-261:24
    Name pattern: [core::sync::atomic::private::Align1]
    Visibility: public -/
@[rust_type "core::sync::atomic::private::Align1"]
axiom core.sync.atomic.private.Align1 (T : Type _) : Type

/-- [core::sync::atomic::private::Align8]
    Source: '/rustc/library/core/src/sync/atomic.rs', lines 270:4-270:24
    Name pattern: [core::sync::atomic::private::Align8]
    Visibility: public -/
@[rust_type "core::sync::atomic::private::Align8"]
axiom core.sync.atomic.private.Align8 (T : Type _) : Type

universe u v

/-- Each named static inhabits its own element and storage indices. Lifting the
indices preserves the universe-polymorphic signature of the Rust template. -/
inductive KernelModel.AtomicStatic : Type u → Type v → Type where
  | checkpoints : AtomicStatic (ULift.{u} U64) (ULift.{v} (core.sync.atomic.private.Align8 U64))
  | neverCancel : AtomicStatic (ULift.{u} Bool) (ULift.{v} (core.sync.atomic.private.Align1 U8))

/-- Static lookups alias by symbol. Caller references alias by location. -/
inductive KernelModel.AtomicHandle (T : Type u) (Storage : Type v) : Type where
  | processStatic (symbol : KernelModel.AtomicStatic (ULift.{0} T) (ULift.{0} Storage))
  | caller (location : Nat)

/-- [core::sync::atomic::Atomic]
    Source: '/rustc/library/core/src/sync/atomic.rs', lines 384:0-384:37
    Name pattern: [core::sync::atomic::Atomic]
    Visibility: public -/
@[rust_type "core::sync::atomic::Atomic"]
abbrev core.sync.atomic.Atomic (T : Type _) (Clause0_Storage : Type _) :=
  KernelModel.AtomicHandle T Clause0_Storage

/-- [std::sync::mpsc::Receiver]
    Source: '/rustc/library/std/src/sync/mpsc.rs', lines 181:0-181:22
    Name pattern: [std::sync::mpsc::Receiver]
    Visibility: public -/
@[rust_type "std::sync::mpsc::Receiver"]
axiom std.sync.mpsc.Receiver (T : Type _) : Type

/-- [std::sync::mpsc::SyncSender]
    Source: '/rustc/library/std/src/sync/mpsc.rs', lines 399:0-399:24
    Name pattern: [std::sync::mpsc::SyncSender]
    Visibility: public -/
@[rust_type "std::sync::mpsc::SyncSender"]
axiom std.sync.mpsc.SyncSender (T : Type _) : Type

/-- [std::thread::local::LocalKey]
    Source: '/rustc/library/std/src/thread/local.rs', lines 115:0-115:31
    Name pattern: [std::thread::local::LocalKey]
    Visibility: public -/
@[rust_type "std::thread::local::LocalKey"]
axiom std.thread.local.LocalKey (T : Type _) : Type

/-- Identity of a shared image backing, retained with every loaded section. -/
axiom flat.Mapped : Type

axiom std.path.Path : Type

axiom std.fs.File : Type

axiom std.path.PathBuf : Type

axiom alloc.io.buffered.bufwriter.BufWriter (W : Type _) : Type

axiom snapshot.Staged : Type

axiom snapshot.Backing : Type
