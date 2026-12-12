module

public import LeapRefinement.Host.Transfer.Exclusive
public import LeapRefinement.Host.Transfer.EnvBranches

/-!
# Body-level chains and capacity rows (`host-interface.md:225, 227-230`, `frame.md` §3)

Covers all items that wait on `c34cd01426` / `kernel-proof-fixes-1` / W3's regenerated
`Host/Generated.lean`:
1. The 11-function `save_decls` body-level chain from `declaration.Input.declare` down to
   `env.Environment.save_decls` (`host-interface.md:225`).
2. The `pages_mut` / `Pages.trim` / `Pages.is_shared` / `shared_page_bytes` body-level chain
   under `parse.Input.release_checking_memory` (`host-interface.md:225, 227`), plus the
   `Arc::ptr_eq` snapshot-writer leaves (`host-interface.md:228`).
3. The capacity rows after `kernel-proof-fixes-1` (`74e4d1ff68`):
   - branch-confluent transfers for `storage.Base.append`, `verified_cache.Cache.release`, and
     `verified_interner.Interner.clear_local`, plus the freeze callers using `baseAppendBody`;
   - `[kernel-proof-fixes-1]` `Engine` reads zero capacities (`observe_whnf_transfer_post_train`),
     leaving `nbe.Store.size` feeding only `parse.check_one`'s worker budget
     (`check_one_budget_capacity_body_sim`).
-/

@[expose] public section
noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Host Leap.Host.Occurrence Leap.Host.Generated

namespace Leap.Host.Transfer

/-! ### 1. The 11-function `save_decls` chain from `declaration.Input.declare` (`host-interface.md:225`)

Verified forward-from-`declaration.Input.declare` ∩ reverse-from-`env.Environment.save_decls`
against W3's preview `Funs.lean` (exact 11 functions):
1. `env.Environment.save_decls` (`env.rs:870`, body-level leaf: matched `Arc::get_mut` returns undo
   mark when exclusive vs held `Arc::clone` when shared; `[c34cd01426]` adds the `Arc::get_mut`
   branch and `saved_decls_undo`);
2. `parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1` (monomorphized
   instance of `parse.Input.with_saved_decls`, `parse.rs:2863`; `[c34cd01426]`);
3. `inductive.generate_nested` (`inductive.rs:3664`);
4. `inductive.check_block_with_store` (`inductive.rs:774`, `[c34cd01426]`);
5. `inductive.check_block` (`inductive.rs:762`);
6. `inductive.add_typed_loop0` (`inductive.rs:721` outer loop);
7. `inductive.add_typed` (`inductive.rs:721`);
8. `declaration.Input.declare_inner` (`declaration.rs:257`);
9. `declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once`;
10. `core.result.Result.and_thenTupleErrorDiagnosticTupledeclareclosure_1`;
11. `declaration.Input.declare` (`declaration.rs:223`, ABI arm `Call.declare`).

Every other callee of these 11 functions keeps its `HasTransfer` transfer. Inside `with_saved_decls`'s
callback, the two `save_decls` branches differ in the ledger hold and `Map.undo` mark (and
`saved_decls_undo` at `c34cd01426`), so the chain is stated directly on generated bodies under
`CursorContractsOK` modulo `EnvLogicalEq` / `InputLogicalEq`. -/

/-- Logical agreement between two `env.Environment` states modulo `save_decls` bookkeeping
(`decls_ledger`, `decls.undo`, and `[c34cd01426]` `saved_decls_undo`). -/
def EnvLogicalEq (ev₁ ev₂ : env.Environment) : Prop :=
  ev₁.names = ev₂.names ∧ ev₁.name_keys = ev₂.name_keys ∧ ev₁.name_map = ev₂.name_map ∧
  ev₁.name_intern = ev₂.name_intern ∧ ev₁.decls.flat = ev₂.decls.flat ∧
  ev₁.decls.local = ev₂.decls.local ∧ ev₁.decls.removed = ev₂.decls.removed

/-- Logical agreement between two `parse.Input` states modulo `save_decls` bookkeeping and
decoded-page residency. -/
def InputLogicalEq (a b : parse.Input) : Prop :=
  a.t = b.t ∧ EnvLogicalEq a.env b.env ∧ a.count = b.count ∧ a.jobs = b.jobs ∧
  a.views = b.views ∧ a.transaction = b.transaction ∧ a.transaction_failed = b.transaction_failed

/-- Chain 1/11 (leaf): `env.Environment.save_decls` (`env.rs:870`, `[c34cd01426]` adds matched
`Arc::get_mut` on `self.decls`). -/
theorem save_decls_body_frame
    {ev ev' : env.Environment} {saved : env.SavedDecls}
    {q rest : Cursor signature}
    (saveDeclsBody : BodyImplementation Generated.sourceCall (env.Environment.save_decls ev))
    (hrun : saveDeclsBody.implementation.core q = ok ((saved, ev'), rest))
    (hq : CursorContractsOK q) :
    EnvLogicalEq ev ev' := by
  sorry

/-- Chain 2/11: `parse.Input.with_saved_decls` (`parse.rs:2863`; at `c34cd01426`, monomorphized
on the `declare` chain as
`parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1`). -/
theorem with_saved_decls_body_sim (harc : ArcGetMutIsModel)
    {T T1 : Type _}
    (fnInst : core.ops.function.FnOnce T1 parse.Input
      ((core.result.Result T (error_ast.Error error.Diagnostic)) × parse.Input))
    {inp inp' : parse.Input} {f : T1}
    {r : core.result.Result T (error_ast.Error error.Diagnostic)}
    {q rest : Cursor signature}
    (body : BodyImplementation Generated.sourceCall (parse.Input.with_saved_decls fnInst inp f))
    (hrun : body.implementation.core q = ok ((r, inp'), rest))
    (hq : CursorContractsOK q) :
    (∀ e, r = .Err e →
      inp'.env.decls.flat = inp.env.decls.flat ∧
      inp'.env.decls.local = inp.env.decls.local ∧
      inp'.env.decls.removed = inp.env.decls.removed) ∧
    ∃ inp₀, parse.Input.with_saved_decls fnInst inp f = ok (r, inp₀) ∧
      InputLogicalEq inp' inp₀ := by
  sorry

/-- Chain 3/11: `inductive.generate_nested` (`inductive.rs:3664`). -/
theorem generate_nested_body_sim (harc : ArcGetMutIsModel)
    {inp inp' : parse.Input} {checks checks' : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice Std.U32} {records : inductive.BlockRecords}
    {res : core.result.Result ((alloc.vec.Vec env.Decl) × Bool × Bool × Std.Usize × Std.U32 ×
      (alloc.vec.Vec Std.U32)) (error_ast.Error error.Diagnostic)}
    {q rest : Cursor signature}
    (body : BodyImplementation Generated.sourceCall (inductive.generate_nested inp checks inds ctors recnames records))
    (hrun : body.implementation.core q = ok ((res, inp', checks'), rest))
    (hq : CursorContractsOK q) :
    ∃ inp₀ checks₀,
      inductive.generate_nested inp checks inds ctors recnames records = ok (res, inp₀, checks₀) ∧
      InputLogicalEq inp' inp₀ := by
  sorry

/-- Chain 4/11: `inductive.check_block_with_store` (`inductive.rs:774`). -/
theorem check_block_with_store_body_sim (harc : ArcGetMutIsModel)
    {inp inp' : parse.Input} {checks checks' : nbe.Store}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {recursors : inductive.BlockRecords}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Cursor signature}
    (body : BodyImplementation Generated.sourceCall (inductive.check_block_with_store inp checks inds ctors header recursors))
    (hrun : body.implementation.core q = ok ((res, inp', checks'), rest))
    (hq : CursorContractsOK q) :
    ∃ inp₀ checks₀,
      inductive.check_block_with_store inp checks inds ctors header recursors = ok (res, inp₀, checks₀) ∧
      InputLogicalEq inp' inp₀ := by
  sorry

/-- Chain 5/11: `inductive.check_block` (`inductive.rs:762`). -/
theorem check_block_body_sim (harc : ArcGetMutIsModel)
    {inp inp' : parse.Input}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {recursors : inductive.BlockRecords}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Cursor signature}
    (body : BodyImplementation Generated.sourceCall (inductive.check_block inp inds ctors header recursors))
    (hrun : body.implementation.core q = ok ((res, inp'), rest))
    (hq : CursorContractsOK q) :
    ∃ inp₀, inductive.check_block inp inds ctors header recursors = ok (res, inp₀) ∧
      InputLogicalEq inp' inp₀ := by
  sorry

/-- Chain 6/11: `inductive.add_typed_loop0` (`inductive.rs:721` outer loop). -/
theorem add_typed_loop0_body_sim (harc : ArcGetMutIsModel)
    {iter : alloc.vec.into_iter.IntoIter declaration.Inductive}
    {inp inp' : parse.Input} {i : Std.U32}
    {names : alloc.vec.Vec Std.U32} {inds : alloc.vec.Vec inductive.Ind}
    {ctors : alloc.vec.Vec inductive.Ctor}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Cursor signature}
    (body : BodyImplementation Generated.sourceCall (inductive.add_typed_loop0 iter inp i names inds ctors))
    (hrun : body.implementation.core q = ok ((res, inp'), rest))
    (hq : CursorContractsOK q) :
    ∃ inp₀, inductive.add_typed_loop0 iter inp i names inds ctors = ok (res, inp₀) ∧
      InputLogicalEq inp' inp₀ := by
  sorry

/-- Chain 7/11: `inductive.add_typed` (`inductive.rs:721`). -/
theorem add_typed_body_sim (harc : ArcGetMutIsModel)
    {inp inp' : parse.Input} {block : declaration.InductiveBlock}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Cursor signature}
    (body : BodyImplementation Generated.sourceCall (inductive.add_typed inp block))
    (hrun : body.implementation.core q = ok ((res, inp'), rest))
    (hq : CursorContractsOK q) :
    ∃ inp₀, inductive.add_typed inp block = ok (res, inp₀) ∧
      InputLogicalEq inp' inp₀ := by
  sorry

/-- Chain 8/11: `declaration.Input.declare_inner` (`declaration.rs:257`). -/
theorem declare_inner_body_sim (harc : ArcGetMutIsModel)
    {inp inp' : parse.Input} {decl : declaration.Declaration}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Cursor signature}
    (body : BodyImplementation Generated.sourceCall (declaration.Input.declare_inner inp decl))
    (hrun : body.implementation.core q = ok ((res, inp'), rest))
    (hq : CursorContractsOK q) :
    ∃ inp₀, declaration.Input.declare_inner inp decl = ok (res, inp₀) ∧
      InputLogicalEq inp' inp₀ := by
  sorry

/-- Chain 9/11: `declaration.Input.declare.closure_1` `call_once` (and `call_once_loop`). -/
theorem declare_closure1_body_sim (harc : ArcGetMutIsModel)
    {c c' : declaration.Input.declare.closure_1}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Cursor signature}
    (body : BodyImplementation
      (declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once
        c ()))
    (hrun : body.implementation.core q = ok ((res, c'), rest))
    (hq : CursorContractsOK q) :
    ∃ c₀,
      declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once
        c () = ok (res, c₀) ∧
      InputLogicalEq c'.2.2.1 c₀.2.2.1 := by
  sorry

/-- Chain 10/11: `core.result.Result.and_thenTupleErrorDiagnosticTupledeclareclosure_1`. -/
theorem declare_and_then_body_sim (harc : ArcGetMutIsModel)
    {r₀ res : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {op op' : declaration.Input.declare.closure_1}
    {q rest : Cursor signature}
    (body : BodyImplementation
      (core.result.Result.and_thenTupleErrorDiagnosticTupledeclareclosure_1 r₀ op))
    (hrun : body.implementation.core q = ok ((res, op'), rest))
    (hq : CursorContractsOK q) :
    ∃ op₀,
      core.result.Result.and_thenTupleErrorDiagnosticTupledeclareclosure_1 r₀ op = ok (res, op₀) ∧
      InputLogicalEq op'.2.2.1 op₀.2.2.1 := by
  sorry

/-- Chain 11/11 (ABI arm `Call.declare`): `declaration.Input.declare` (`declaration.rs:223`). -/
theorem declare_body_sim (harc : ArcGetMutIsModel)
    {inp inp' : parse.Input} {decl : declaration.Declaration}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Cursor signature}
    (body : BodyImplementation Generated.sourceCall (declaration.Input.declare inp decl))
    (hrun : body.implementation.core q = ok ((res, inp'), rest))
    (hq : CursorContractsOK q) :
    ∃ inp₀, declaration.Input.declare inp decl = ok (res, inp₀) ∧
      InputLogicalEq inp' inp₀ := by
  sorry

/-! ### 2. The `pages_mut` / `Pages.trim` / `Arc::strong_count` page-trim chain (`host-interface.md:225, 227-228`)

Verified chain from `parse.Input.release_checking_memory` down to the matched `Arc::get_mut` /
`Pages::trim` / `Arc::strong_count` leaves in W3's preview `Funs.lean`:
- Leaves: `alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut` (`storage.rs:412, 425`),
  `storage.page_cache.Pages.trim` (`storage/page_cache.rs:81`),
  `storage.page_cache.Pages.is_shared` (`storage/page_cache.rs:76`, `Arc::strong_count`),
  `storage.Map.shared_page_bytes` (`storage.rs:488`, `Arc::strong_count`, also reached on freeze
  of a thaw at `snapshot/thaw.rs:45`).
- Intermediate wrappers: `{storage.Base, verified_arena.Arena}.Insts.Leap_kernelStoragePageCache.pages_mut`,
  `{storage.Map, verified_interner.Interner}.Insts.Leap_kernelStoragePageCachePair.pages_mut`,
  `parse.pages.Budget.visit`, `scope_backend.Storage.trim_pass` (`[c34cd01426]`),
  `env.Environment.trim_pass` (`[c34cd01426]`), `parse.pages.Budget.visit_input`,
  `parse.pages.trim`, `parse.pages.trim_decoded_pages`.
- ABI arm: `parse.Input.release_checking_memory` (`parse.rs:2623`, `Call.releaseMem`).
- Also `[c34cd01426]` `Arc::ptr_eq` snapshot-writer leaves (`host-interface.md:228`):
  `scope_backend.Storage.image_prefix_all` (`scope_backend.rs:1046-1050, 1061`) and
  `snapshot.encode.shared_base_image` (`snapshot/encode.rs:46-49`), handled in M6
  `Layered/Stateful/Module.lean` (`snapshot_encode_sim`). -/

/-- Leaf: `alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut` (`storage.rs:412, 425`). -/
theorem arc_pages_mut_body_frame
    {C Record : Type _} (inst : storage.PageCache C Record)
    {arc : alloc.sync.Arc C}
    {o : Option (storage.page_cache.Pages Record)}
    {back : Option (storage.page_cache.Pages Record) → alloc.sync.Arc C}
    {q rest : Cursor signature}
    (body : BodyImplementation
      (alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut inst arc))
    (hrun : body.implementation.core q = ok ((o, back), rest))
    (hq : CursorContractsOK q) :
    o = none → back none = arc := by
  sorry

/-- Leaf (`Arc::strong_count`, unconstrained reply): `storage.Map.shared_page_bytes`
(`storage.rs:488`, freeze of a thaw `snapshot/thaw.rs:45` and page trim). -/
theorem map_shared_page_bytes_body_frame
    {K V : Type _}
    (hHash : core.hash.Hash K) (hEq : core.cmp.Eq K) (hSH : storage.StableHash K)
    {m : storage.Map K V} {bytes : Std.Usize}
    {q rest : Cursor signature}
    (body : BodyImplementation Generated.sourceCall (storage.Map.shared_page_bytes hHash hEq hSH m))
    (hrun : body.implementation.core q = ok (bytes, rest))
    (hq : CursorContractsOK q) :
    ∃ n : Nat, bytes.val = n := by
  sorry

/-- Generic `parse.pages.Budget.visit` body-level frame over `pages_mut`, `Pages.is_shared`, and
`Pages.trim`. -/
theorem pages_budget_visit_body_frame
    {T0 Record : Type _} (inst : storage.PageCache T0 Record)
    (P : T0 → Prop)
    (htrim : ∀ c o back p p' target,
      inst.pages_mut c = ok (o, back) → o = some p →
      storage.page_cache.Pages.trim p target = ok p' → P c → P (back (some p')))
    (hnone : ∀ c o back, inst.pages_mut c = ok (o, back) → o = none → P c → P (back none))
    {b b' : parse.pages.Budget} {c c' : T0}
    {q rest : Cursor signature}
    (body : BodyImplementation Generated.sourceCall (parse.pages.Budget.visit inst b c))
    (hrun : body.implementation.core q = ok ((b', c'), rest))
    (hq : CursorContractsOK q) (hP : P c) :
    P c' := by
  sorry

/-- `parse.pages.Budget.visit_input` body-level frame (`[c34cd01426]` delegates to
`scope_backend.Storage.trim_pass` and `env.Environment.trim_pass`). -/
theorem pages_budget_visit_input_body_frame
    {b b' : parse.pages.Budget} {inp inp' : parse.Input}
    {q rest : Cursor signature}
    (body : BodyImplementation Generated.sourceCall (parse.pages.Budget.visit_input b inp))
    (hrun : body.implementation.core q = ok ((b', inp'), rest))
    (hq : CursorContractsOK q) :
    inp'.count = inp.count ∧ inp'.jobs = inp.jobs ∧ inp'.views = inp.views ∧
    inp'.transaction = inp.transaction ∧ inp'.transaction_failed = inp.transaction_failed := by
  sorry

/-- `parse.pages.trim_decoded_pages` (`parse/pages.rs:10`) body-level preservation frame. -/
theorem pages_trim_decoded_pages_body_frame
    {inp inp' : parse.Input} {q rest : Cursor signature}
    (body : BodyImplementation Generated.sourceCall (parse.pages.trim_decoded_pages inp))
    (hrun : body.implementation.core q = ok (inp', rest))
    (hq : CursorContractsOK q) :
    inp'.count = inp.count ∧ inp'.jobs = inp.jobs ∧ inp'.views = inp.views ∧
    inp'.transaction = inp.transaction ∧ inp'.transaction_failed = inp.transaction_failed := by
  sorry

/-- ABI arm `Call.releaseMem`: `parse.Input.release_checking_memory` (`parse.rs:2623`). -/
theorem release_checking_memory_body_frame
    {inp inp' : parse.Input}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Cursor signature}
    (body : BodyImplementation Generated.sourceCall (parse.Input.release_checking_memory inp))
    (hrun : body.implementation.core q = ok ((res, inp'), rest))
    (hq : CursorContractsOK q) :
    inp'.count = inp.count ∧ inp'.jobs = inp.jobs ∧ inp'.views = inp.views ∧
    inp'.transaction = inp.transaction ∧ inp'.transaction_failed = inp.transaction_failed := by
  sorry

/-! ### 2b. Page-cache body-level statements over generic `OnceLock`/`Mutex`/`unlock`/`decodedBytes` (`host-interface.md:232-248`) -/

/-- `storage.page_cache.take_slot` (`storage/page_cache.rs`) body-level frame: under the
`OnceLock::get_mut` borrow-end write-back and `OnceLock::take` contracts, `sub1 = sub` and the
outer super-block cell remains unchanged (`host-interface.md:247`). -/
theorem take_slot_body_preserves_super
    {T : Type _}
    {cache cache' : Slice (std.sync.once_lock.OnceLock (Slice (std.sync.once_lock.OnceLock (Slice T))))}
    {page : Std.Usize} {taken : Option (Slice T)}
    {q rest : Cursor signature}
    (body : BodyImplementation Generated.sourceCall (storage.page_cache.take_slot cache page))
    (hrun : body.implementation.core q = ok ((taken, cache'), rest))
    (hq : CursorContractsOK q) :
    cache'.val.length = cache.val.length := by
  sorry

/-- `storage.page_cache.Pages.get` (`storage/page_cache.rs:52`) body-level transfer: under the
generic `OnceLock`/`Mutex`/`unlock`/`decodedBytes` host rows and the cache invariant that every
initialized slot and parked page holds the decoding of its page, a returning `Pages.get` body
agrees with `PageRecord.decode` on the backing image (`host-interface.md:248`). -/
theorem pages_get_body_transfer
    {T : Type _} (inst : storage.PageRecord T)
    {p : storage.page_cache.Pages T} {i : Std.Usize} {v : T}
    {q rest : Cursor signature}
    (body : BodyImplementation Generated.sourceCall (storage.page_cache.Pages.get inst p i))
    (hrun : body.implementation.core q = ok (v, rest))
    (hq : CursorContractsOK q) :
    inst.decode p.cache.image i = ok v := by
  sorry

/-- `storage.page_cache.Cache.trim` (`storage/page_cache.rs`) body-level frame: preserves the
backing image, record length, page count, and super-block slice length (`host-interface.md:248`). -/
theorem cache_trim_body_frame
    {T : Type _} {c c' : storage.page_cache.Cache T} {limit : Std.Usize}
    {q rest : Cursor signature}
    (body : BodyImplementation Generated.sourceCall (storage.page_cache.Cache.trim c limit))
    (hrun : body.implementation.core q = ok (c', rest))
    (hq : CursorContractsOK q) :
    c'.image = c.image ∧ c'.len = c.len ∧ c'.num_pages = c.num_pages ∧
    c'.cache.val.length = c.cache.val.length := by
  sorry

/-! ### 3. Capacity rows after `kernel-proof-fixes-1` (`host-interface.md:229-230`, `frame.md` §3) -/

/-- Branch-confluent capacity transfer for `storage.Base.append` (`storage.rs:192`, already wired
in `Host/Generated.lean`). -/
theorem baseAppendBody_transfer (k : ArenaVector)
    (base : storage.Base k.Element) (tail : alloc.vec.Vec k.Element) :
    HasTransfer (baseAppendBody k base tail).implementation.core
      (storage.Base.append base tail) := by
  sorry

/-- Branch-confluent capacity transfer for `verified_cache.Cache.release` (`verified_cache.rs:60`). -/
theorem cacheReleaseBody_transfer
    (c : verified_cache.Cache)
    (body : BodyImplementation Generated.sourceCall (verified_cache.Cache.release c)) :
    HasTransfer body.implementation.core (verified_cache.Cache.release c) := by
  sorry

/-- Branch-confluent capacity transfer for `verified_interner.Interner.clear_local`
(`verified_interner.rs:89`). -/
theorem internerClearLocalBody_transfer
    {K V : Type _}
    (hHash : core.hash.Hash K) (hEq : core.cmp.Eq K)
    (hSH : storage.StableHash K) (hClone : core.clone.Clone K)
    (i : verified_interner.Interner K V)
    (body : BodyImplementation Generated.sourceCall (verified_interner.Interner.clear_local hHash hEq hSH hClone i)) :
    HasTransfer body.implementation.core
      (verified_interner.Interner.clear_local hHash hEq hSH hClone i) := by
  sorry

/-- Freeze / transaction callers combining `exclusiveBody` and `baseAppendBody` (wired in
`Host/Generated.lean`). -/
theorem termsFreezeBody_transfer (harc : ArcGetMutIsModel) (t : term.Terms) :
    HasTransfer (termsFreezeBody t).implementation.core (term.Terms.freeze t) := by
  sorry

theorem envBeginBody_transfer (harc : ArcGetMutIsModel) (ev : env.Environment) :
    HasTransfer (envBeginBody ev).implementation.core
      (env.Environment.begin_transaction ev) := by
  sorry

theorem afterFlushBody_transfer (harc : ArcGetMutIsModel) (inp : parse.Input)
    (owner : Option Std.U64) :
    HasTransfer (afterFlushBody inp owner).implementation.core
      (parse.transaction.Input.checkpoint_after_flush inp owner) := by
  sorry

/-! #### `Store::size` after `kernel-proof-fixes-1` (`74e4d1ff68`)

In `kernel-proof-fixes-1` (`74e4d1ff68`):
- `Engine::key_env` / `sparse_bytes` (`nbe.rs:2547, 2649`) switch from `.capacity()` to `.len()`;
- `Store::live_size` (`nbe.rs:1140`) switches from `u.map.allocation_counts()` to
  `u.map.entry_counts()` (`verified_interner.rs:43`);
- `Engine::observe_whnf` (`nbe.rs:4021`) switches from `self.s.size() < 160 << 20` to
  `self.s.live_size() < 100 << 20`.

After the train, the NBE `Engine` (`eval`, `infer`, `whnf`, `is_def_eq`, `observe_whnf`,
`Checker`, `native::authorized`) reads zero capacities (`frame.md` §3 transfer condition holds),
and `nbe.Store.size` feeds only `parse.check_one`'s worker budget (`CheckingBudget::decide`,
`parse.rs:3537`). -/

/-- `[kernel-proof-fixes-1]` `nbe.Engine.observe_whnf` (`nbe.rs:4021`) reads capacity-free
`Store::live_size` and transfers directly to `Kernel.Funs`. (`[c34cd01426]`: error type changes
from `nbe.Failure` to `nbe.Fail`.) -/
theorem observe_whnf_transfer_post_train
    (harc : ArcGetMutIsModel)
    (en : nbe.Engine) (v : nbe.V) (nm : Std.U32) (start : Std.Usize)
    (body : BodyImplementation Generated.sourceCall (nbe.Engine.observe_whnf en v nm start)) :
    HasTransfer body.implementation.core (nbe.Engine.observe_whnf en v nm start) := by
  sorry

/-- Body-level worker budget statement for `parse.check_one` (`parse.rs:3537`): `nbe.Store.size`
reads unconstrained capacity replies and feeds only `CheckingBudget::decide` after `check_job`'s
verdict, so any two contract-obeying cursors yield the identical checking verdict.
(`[c34cd01426]`: `base` widens from `Usize × Usize` to `term.TermsCheckpoint` and `CheckingBudget`
returns `StoreAction.{Keep, Clear, Release}`.) -/
theorem check_one_budget_capacity_body_sim
    {t t₁ t₂ : term.Terms} {ev : env.Environment}
    {store store₁ store₂ : nbe.Store} {job : parse.Job}
    {base : term.TermsCheckpoint} {budget budget₁ budget₂ : parse.CheckingBudget}
    {verdict₁ verdict₂ : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q₁ rest₁ q₂ rest₂ : Cursor signature}
    (body : BodyImplementation Generated.sourceCall (parse.check_one t ev store job base budget))
    (hrun₁ : body.implementation.core q₁ = ok (((t₁, store₁, verdict₁), budget₁), rest₁))
    (hrun₂ : body.implementation.core q₂ = ok (((t₂, store₂, verdict₂), budget₂), rest₂))
    (hq₁ : CursorContractsOK q₁) (hq₂ : CursorContractsOK q₂) :
    verdict₁ = verdict₂ := by
  sorry

end Leap.Host.Transfer
