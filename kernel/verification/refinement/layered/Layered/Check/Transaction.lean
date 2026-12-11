import Layered.Check.EnvTransaction
import Layered.Check.InputBuilders
import Layered.Check.NativeMatches
import Layered.Check.FlushBinds

/-!
# Input Transactions (`parse/transaction.rs`)

`Terms::rewind` (`term.rs:174-180`) to the mark of an earlier `Terms` whose arenas are prefixes of
the current ones gives back exactly those arenas, with the free-name cache restricted to them and
the other caches emptied, so the term-store invariants of the earlier `Terms` hold again.
`Input::checkpoint`, `Input::commit_checkpoint` and `Input::rollback` are described by their frames:
the flush, the terms' freeze and mark, the environment's and the module views' transaction calls. A
rollback with no batch in flight gives back the checkpoint input's static world and invariants.

The checkpoint identities come from `CHECKPOINTS` and `next_checkpoint`, which the extraction turns
into closed pure externals (`generated/Kernel/FunsExternal.lean`). In the extracted model two
`checkpoint()` calls therefore draw the same owner, and `owns_checkpoint` cannot tell an outer
checkpoint's token from an inner one's. A law asking for distinct identities would contradict this
model, since `next_checkpoint` is a pure function of a constant. The theorems here take the token a caller
passes as given and claim nothing about rejecting stale tokens: that needs an extraction in which the
checkpoint counter is state.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

/-- A successful `Arena::drain_from` keeps the first `n` cells of an in-memory arena. -/
theorem arena_drain_from_vals {α : Type} [Leap.EndStatement.ArenaRecord α] (hArc : ArcBaseGetMutLaw) {a a' : verified_arena.Arena α} {n : Usize}
    {rem : alloc.vec.Vec α} (hwf : ArenaWF a)
    (h : verified_arena.Arena.drain_from a n = Result.ok (some rem, a')) :
    ArenaWF a' ∧ arenaVals a' = (arenaVals a).take n.val := by
  have hbd := hwf.bounded
  have hlenA : arenaLen a = a.base.len.val + a.tail.val.length := rfl
  have hvl := Leap.Refinement.Terms.arenaVals_length hwf
  unfold verified_arena.Arena.drain_from at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok, storage.Base.impl.len] at h
  split at h
  · rename_i hge
    have hge' : a.base.len.val ≤ n.val := by simpa [GE.ge, UScalar.le_equiv] using hge
    have hsub : (n.wrapping_sub a.base.len).val = n.val - a.base.len.val :=
      Leap.Refinement.Models.uscalar_wrapping_sub_val n a.base.len hge'
    obtain ⟨⟨v, v1⟩, hsp, h⟩ := bind_eq_ok h
    obtain ⟨-, ha'⟩ := Prod.mk.inj (Result.ok_injective h)
    unfold alloc.vec.Vec.split_off at hsp
    split at hsp
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hsp)
      have hbase : a'.base = a.base := by rw [← ha']
      have ht : a'.tail.val = a.tail.val.take (n.val - a.base.len.val) := by
        rw [← ha']; simp [hsub]
      have hlen : arenaLen a' = min n.val (arenaLen a) := by
        show a'.base.len.val + a'.tail.val.length = _
        rw [hbase, ht, List.length_take]
        omega
      obtain ⟨hw', hv'⟩ := arena_wf_of_cells hwf (by rw [hbase]; exact hwf.base) (by omega)
        (arena_tail_cut_cells hwf hbase ht)
      exact ⟨hw', by rw [hv', take_min_len _ _ _ (by rw [hvl]; exact hlen)]⟩
    · simp at hsp
  · rename_i hlt
    have hlt' : n.val < a.base.len.val := by simpa [GE.ge, UScalar.le_equiv] using hlt
    split at h
    · cases Result.ok_injective h
    · obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      simp only [alloc.vec.Vec.is_empty] at hb1
      cases Result.ok_injective hb1
      split at h
      · rename_i hemp
        have htail : a.tail.val = [] := List.isEmpty_iff.mp hemp
        split at h
        · cases Result.ok_injective h
        · obtain ⟨⟨base, back⟩, hex, h⟩ := bind_eq_ok h
          obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hex
          obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
          split at h
          · rename_i hb2t
            subst hb2t
            obtain ⟨⟨v, base1⟩, hsp, h⟩ := bind_eq_ok h
            obtain ⟨-, ha'⟩ := Prod.mk.inj (Result.ok_injective h)
            have hbase' : a'.base = base1 := by rw [← ha', hback]
            have ht' : a'.tail.val = [] := by rw [← ha']; exact htail
            obtain ⟨hl', hshape⟩ := base_cut_shape (b' := base1) hb2 (by omega) ⟨fun hf => by
                simp only [storage.Base.split_off, hf] at hsp
                obtain ⟨⟨r, v'⟩, hvs, hsp⟩ := bind_eq_ok hsp
                obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hsp)
                unfold alloc.vec.Vec.split_off at hvs
                split at hvs
                · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hvs)
                  exact ⟨by simp, rfl, by simp only; omega⟩
                · simp at hvs,
              fun fl hf i hi => by
                simp only [storage.Base.split_off, hf, bind_ok, lift, hi, core.option.Option.expect,
                  ofOption] at hsp
                obtain ⟨⟨r, v'⟩, hvs, hsp⟩ := bind_eq_ok hsp
                obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hsp)
                unfold alloc.vec.Vec.split_off at hvs
                split at hvs
                · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hvs)
                  exact ⟨rfl, _, rfl, by simp, by simp only; omega⟩
                · simp at hvs⟩
            rw [← hbase'] at hl' hshape
            obtain ⟨hb', hc⟩ := arena_base_cut_cells hwf htail ht' (by omega) hl' hshape
            have hlen : arenaLen a' = n.val := by
              show a'.base.len.val + a'.tail.val.length = _
              rw [hl', ht']; rfl
            obtain ⟨hw', hv'⟩ := arena_wf_of_cells hwf hb' (by omega) hc
            exact ⟨hw', by rw [hv', hlen]⟩
          · cases (Prod.mk.inj (Result.ok_injective h)).1
      · cases Result.ok_injective h

/-- `Storage::rewind_loop` only pops term hints. -/
theorem rewind_loop_frame : ∀ (s : scope_backend.Storage) (sc : scope_backend.StorageCheckpoint) (keep id : Usize) out,
    scope_backend.Storage.rewind_loop s sc keep id = Result.ok out →
    ∀ s', (out = .inl s' ∨ out = .inr s') → s' = { s with hints := s'.hints } := by
  sorry

/-- `Storage::rewind` to the checkpoint `sc` keeps each node arena's first cells up to its checkpoint length,
restricts the free-name cache below the packed length and empties the other caches. -/
theorem storage_rewind_vals {s s' : scope_backend.Storage} {sc : scope_backend.StorageCheckpoint}
    (hw : TermStoreWF s)
    (h : scope_backend.Storage.rewind s sc = Result.ok (true, s')) :
    TermStoreWF s' ∧ arenaVals s'.packed = (arenaVals s.packed).take sc.packed.val ∧
      arenaVals s'.extra = (arenaVals s.extra).take sc.extra.val ∧
      arenaVals s'.level_args = (arenaVals s.level_args).take sc.level_args.val ∧
      arenaVals s'.wide_masks = (arenaVals s.wide_masks).take sc.wide_masks.val ∧
      arenaVals s'.nats = (arenaVals s.nats).take sc.nats.val ∧
      arenaVals s'.strs = (arenaVals s.strs).take sc.strs.val ∧
      s'.subst_cache.data.contents.entries = [] ∧ s'.abstract_cache.data.contents.entries = [] ∧
      s'.block_cache.data.contents.entries = [] ∧ s'.values.val = [] ∧
      verified_cache.Cache.retain_below s.free_names sc.packed = Result.ok s'.free_names := by
  sorry

/-- `Terms::rewind` to the checkpoint of a `Terms` whose arenas are prefixes of the current ones restores
its arenas and its term-store invariants, with emptied instantiation memos. -/
theorem terms_rewind_restores {t0 t t' : term.Terms} {cp : term.TermsCheckpoint}
    (hok0 : StoreOK t0.u.levels t0.scope) (hlw0 : LevelArenaWF t0.u.levels)
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels)
    (hpre : TermsPrefix t0 t) (hbl : t.scope.base_len.val ≤ termLen t0.scope)
    (hcp : term.Terms.checkpoint t0 = Result.ok cp)
    (h : term.Terms.rewind t cp = Result.ok t') :
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
      TermArenasEq t'.scope t0.scope ∧ arenaVals t'.u.levels = arenaVals t0.u.levels := by
  sorry

#print axioms terms_rewind_restores

theorem arenaVals_eq_of_cells {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α} (hwa : ArenaWF a)
    (hwb : ArenaWF b) (hc : ∀ k, arenaCell b k = arenaCell a k) : arenaVals b = arenaVals a :=
  List.ext_getElem? fun k => by rw [← arenaCell_eq_vals hwb, ← arenaCell_eq_vals hwa, hc]

/-- `Result::map_err` on an `Ok` verdict returns it and leaves the closure's terms untouched. -/
def MapErrOkLaw : Prop :=
  ∀ t, core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 (.Ok ()) t =
    Result.ok (.Ok (), t)

theorem mapErrOkLaw : MapErrOkLaw := fun t => by
  simp [core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1, bind_ok]

theorem settle_batch_loop_empty (b : parse.Batch) :
    ∀ (iter : alloc.vec.into_iter.IntoIter parse.Dispatched) (inp : parse.Input) (seen : alloc.vec.Vec Bool)
      (covered : Usize) (coverage : Bool) (earliest panic1 : Option (Usize × (error_ast.Error error.Diagnostic))) out,
      parse.Input.settle_batch_loop iter inp b seen covered coverage earliest panic1 = Result.ok out → iter.val = [] →
        out = (inp, seen, covered, coverage, earliest, panic1) := by
  sorry

/-- `Input::flush` (`parse.rs`) on a drained input keeps its terms, environment, views and transaction. -/
theorem flush_idle (hMapErr : MapErrOkLaw)
    {inp inp' : parse.Input} (hj : inp.jobs.val = [])
    (h : parse.Input.flush inp = Result.ok (.Ok (), inp')) :
    inp'.t = inp.t ∧ inp'.env = inp.env ∧ inp'.jobs.val = [] ∧
      inp'.views = inp.views ∧ inp'.transaction = inp.transaction ∧ inp'.transaction_failed = false := by
  sorry

#print axioms flush_idle

/-- `Input::rollback` (`parse/transaction.rs:558-588`) with no batch in flight, to a checkpoint
whose terms `t0` and environment `e0` the current ones extend, restores `t0`'s arenas and term-store
invariants and an environment that agrees with `e0`, closing the checkpoint. -/
theorem input_rollback_restores (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw) {inp inp' : parse.Input}
    {cp : parse.transaction.Checkpoint} {t0 : term.Terms} {e0 : env.Environment}
    {snaps : List env.Environment}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hok0 : StoreOK t0.u.levels t0.scope) (hlw0 : LevelArenaWF t0.u.levels)
    (hpre : TermsPrefix t0 inp.t) (hbl : inp.t.scope.base_len.val ≤ termLen t0.scope)
    (hcp : term.Terms.checkpoint t0 = Result.ok cp.terms)
    (hj : EnvJournaled inp.env (snaps ++ [e0])) (hwfN : ArenaWF inp.env.names)
    (hwfK : ArenaWF inp.env.name_keys) (hn : cp.names.val = (arenaVals e0.names).length)
    (hnk : cp.names.val = (arenaVals e0.name_keys).length)
    (h : parse.transaction.Input.rollback inp cp = Result.ok (.Ok (), inp')) :
    StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
      TermArenasEq inp'.t.scope t0.scope ∧
      arenaVals inp'.t.u.levels = arenaVals t0.u.levels ∧
      EnvJournaled inp'.env snaps ∧ EnvAgrees inp'.env e0 ∧ ArenaWF inp'.env.names ∧
      ArenaWF inp'.env.name_keys ∧ inp'.env.checking_cache = none ∧
      inp'.transaction = cp.parent ∧ inp'.transaction_failed = false ∧
      inp'.jobs.val = [] ∧
      parse.views.ModuleViews.rollback inp.views inp'.t inp'.env cp.views = Result.ok inp'.views := by
  sorry

#print axioms input_rollback_restores

theorem EnvAgrees.refl (ev : env.Environment) : EnvAgrees ev ev :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem EnvAgrees.symm {ev e : env.Environment} (h : EnvAgrees ev e) : EnvAgrees e ev :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm⟩

theorem EnvAgrees.trans {a b c : env.Environment} (h : EnvAgrees a b) (h' : EnvAgrees b c) : EnvAgrees a c :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  let ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h'
  ⟨h1.trans g1, h2.trans g2, h3.trans g3, h4.trans g4, h5.trans g5, h6.trans g6, h7.trans g7, h8.trans g8⟩

theorem terms_checkpoint_spec {t : term.Terms} {cp : term.TermsCheckpoint}
    (hn : TermStoreWF t.scope) (hl : ArenaWF t.u.levels)
    (h : term.Terms.checkpoint t = Result.ok cp) :
    cp.storage.packed.val = termLen t.scope ∧ cp.storage.extra.val = arenaLen t.scope.extra ∧
      cp.storage.level_args.val = arenaLen t.scope.level_args ∧
      cp.storage.wide_masks.val = arenaLen t.scope.wide_masks ∧ cp.storage.nats.val = arenaLen t.scope.nats ∧
      cp.storage.strs.val = arenaLen t.scope.strs ∧ cp.levels.val = arenaLen t.u.levels := by
  sorry

/-! ### Module views across transactions -/

theorem clear_view_current {v v' : parse.views.ModuleViews}
    (h : parse.views.ModuleViews.clear_view v = Result.ok v') : v'.current = v.current := by
  sorry

/-- `ModuleViews::begin` keeps the current view and records it in the mark. -/
theorem views_begin_current {v v' : parse.views.ModuleViews} {mk : parse.views.ViewsMark}
    (h : parse.views.ModuleViews.begin v = Result.ok (mk, v')) : mk.current = v.current ∧ v'.current = v.current := by
  unfold parse.views.ModuleViews.begin at h
  iterate 8 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨rfl, rfl⟩

/-- `ModuleViews::commit` outside a view stays outside one. -/
theorem views_commit_current {v v' : parse.views.ModuleViews} {mark : parse.views.ViewsMark}
    (h : parse.views.ModuleViews.commit v mark = Result.ok v') (hv : v.current = none) : v'.current = none := by
  unfold parse.views.ModuleViews.commit at h
  iterate 6 obtain ⟨_, -, h⟩ := bind_eq_ok h
  have hs : core.option.Option.is_some v.current = false := by rw [hv]; rfl
  by_cases hc : core.option.Option.is_none mark.current = true
  · simp only [hc, hs, Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
    exact hv
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
    exact hv

/-- `ModuleViews::rollback` to a mark taken outside a view leaves no current view. -/
theorem views_rollback_current {v v' : parse.views.ModuleViews} {t : term.Terms} {ev : env.Environment}
    {mark : parse.views.ViewsMark} (h : parse.views.ModuleViews.rollback v t ev mark = Result.ok v')
    (hm : mark.current = none) : v'.current = none := by
  unfold parse.views.ModuleViews.rollback at h
  iterate 12 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h1⟩ := bind_eq_ok h
  obtain ⟨self1, hcv, h2⟩ := bind_eq_ok h1
  have hc1 : self1.current = none := (clear_view_current hcv).trans hm
  have hs : core.option.Option.is_some self1.current = false := by rw [hc1]; rfl
  simp only [hs, Bool.false_eq_true, ↓reduceIte] at h2
  cases Result.ok_injective h2
  exact hc1

#print axioms views_rollback_current

/-- Allocation records the observed owner, the settled input's enclosing
transaction and the marks at the journal begins. -/
theorem checkpoint_after_flush_frame {inp inp' : parse.Input} {cp : parse.transaction.Checkpoint}
    {owner : Option U64}
    (h : parse.transaction.Input.checkpoint_after_flush inp owner = Result.ok (.Ok cp, inp')) :
    owner = some cp.owner ∧ term.Terms.freeze inp.t = Result.ok inp'.t ∧
      env.Environment.begin_transaction inp.env = Result.ok (.Ok cp.names, inp'.env) ∧
      term.Terms.checkpoint inp'.t = Result.ok cp.terms ∧
      parse.views.ModuleViews.begin inp.views = Result.ok (cp.views, inp'.views) ∧
      cp.parent = inp.transaction ∧ inp'.transaction = some cp.owner ∧
      inp'.transaction_failed = inp.transaction_failed ∧ inp'.jobs = inp.jobs := by
  sorry

/-- `Input::checkpoint` (`parse/transaction.rs:495-516`) flushes, freezes the terms, begins the
environment's transaction and the module views' journal, and records the terms' mark, the name-arena
length and the enclosing transaction. -/
theorem input_checkpoint_frame {inp inp' : parse.Input} {cp : parse.transaction.Checkpoint}
    (h : parse.transaction.Input.checkpoint inp = Result.ok (.Ok cp, inp')) :
    ∃ inp1, parse.Input.flush inp = Result.ok (.Ok (), inp1) ∧
      term.Terms.freeze inp1.t = Result.ok inp'.t ∧
      env.Environment.begin_transaction inp1.env = Result.ok (.Ok cp.names, inp'.env) ∧
      term.Terms.checkpoint inp'.t = Result.ok cp.terms ∧
      parse.views.ModuleViews.begin inp1.views = Result.ok (cp.views, inp'.views) ∧
      cp.parent = inp1.transaction ∧ inp'.transaction = some cp.owner ∧
      inp'.transaction_failed = inp1.transaction_failed ∧ inp'.jobs = inp1.jobs := by
  sorry

/-- `Input::commit_checkpoint` (`parse/transaction.rs:529-550`) flushes, restores the partial
definitions exactly when it closes a module, commits the environment's transaction and the module
views' journal, and reopens the enclosing transaction. -/
theorem input_commit_frame {inp inp' : parse.Input} {cp : parse.transaction.Checkpoint}
    (h : parse.transaction.Input.commit_checkpoint inp cp = Result.ok (.Ok (), inp')) :
    ∃ (inp1 inp2 : parse.Input) (closes : Bool), parse.Input.flush inp = Result.ok (.Ok (), inp1) ∧
      (closes = true ↔ core.option.Option.is_none cp.views.current = true ∧ inp.views.current.isSome = true) ∧
      (closes = true → parse.views.Input.restore_partial_definitions inp1 = Result.ok inp2) ∧
      (closes = false → inp2 = inp1) ∧
      env.Environment.commit_transaction inp2.env = Result.ok inp'.env ∧
      parse.views.ModuleViews.commit inp2.views cp.views = Result.ok inp'.views ∧
      inp'.t = inp2.t ∧ inp'.jobs = inp2.jobs ∧ inp'.transaction = cp.parent ∧ inp'.transaction_failed = false := by
  sorry

#print axioms input_checkpoint_frame
#print axioms input_commit_frame

/-! ### Agreeing inputs read the same world -/

private theorem try_get_eq_ok_arenaCell {α : Type} [Leap.EndStatement.ArenaRecord α]
    {a : verified_arena.Arena α} (hw : ArenaWF a) (i : Usize) :
    verified_arena.Arena.try_get Leap.EndStatement.ArenaRecord.record a i = Result.ok (arenaCell a i.val) := by
  by_cases hlt : i.val < arenaLen a
  · obtain ⟨x, hx⟩ := hw.cells i.val hlt
    rw [hx]
    have himax : i.val ≤ Usize.max := by scalar_tac
    have hltBits : i.val < 2 ^ UScalarTy.Usize.numBits := by
      have : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
        simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
        have : 0 < 2 ^ System.Platform.numBits := by positivity
        omega
      omega
    have hof : Usize.ofNatCore i.val hltBits = i := UScalar.eq_of_val_eq (Usize.ofNatCore_val_eq hltBits)
    unfold arenaCell at hx
    simp only [himax, ↓reduceDIte] at hx
    split at hx
    · next hex =>
      rw [← hof]
      have hspec := Classical.choose_spec hex
      rwa [hx] at hspec
    · cases hx
  · have hge : arenaLen a ≤ i.val := Nat.le_of_not_lt hlt
    rw [hw.past i.val hge]
    have hm : UScalar.size .Usize = Usize.max + 1 := by
      simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
      have hpos : 0 < 2 ^ Usize.numBits := by positivity
      omega
    have hlenA : arenaLen a = a.base.len.val + a.tail.val.length := rfl
    have hvl := hw.base.valuesLe
    have hsub : ∀ n : Usize, n.val ≤ i.val →
        (core.num.Usize.wrapping_sub i n).val = i.val - n.val := by
      intro n hn
      have hi' : i.val ≤ Usize.max := by scalar_tac
      have hn' : n.val ≤ Usize.max := by scalar_tac
      rw [core.num.Usize.wrapping_sub_val_eq,
        show i.val + (UScalar.size .Usize - n.val) = (i.val - n.val) + UScalar.size .Usize by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    unfold verified_arena.Arena.try_get storage.Base.get_with_tail
    simp only [alloc.sync.Arc.deref, lift, bind_ok, Leap.Refinement.Models.slice_get_usize_spec,
      alloc.vec.Vec.deref, Slice.from_val,
      List.getElem?_eq_none (show a.base.values.val.length ≤ i.val by omega),
      hsub a.base.len (by omega),
      List.getElem?_eq_none (show a.tail.val.length ≤ i.val - a.base.len.val by omega)]
    unfold storage.Base.get_packed
    cases hf : a.base.flat with
    | none => simp [core.option.Option.as_ref]
    | some fl =>
      obtain ⟨-, hsl, htl, -⟩ := hw.base.flatOK fl hf
      have hgeFl : fl.sealed_len ≤ i := by rw [UScalar.le_equiv]; omega
      simp only [core.option.Option.as_ref, bind_ok, ge_iff_le, hgeFl, ↓reduceIte, lift,
        alloc.vec.Vec.deref, Slice.from_val, Leap.Refinement.Models.slice_get_usize_spec]
      have hw2 : (Usize.wrapping_sub i fl.sealed_len).val = i.val - fl.sealed_len.val :=
        hsub fl.sealed_len (by omega)
      rw [List.getElem?_eq_none (by omega)]

theorem arenaCell_agree {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α} (hwa : ArenaWF a)
    (hwb : ArenaWF b) (hv : arenaVals b = arenaVals a) : arenaCell b = arenaCell a :=
  funext fun k => by rw [arenaCell_eq_vals hwb, arenaCell_eq_vals hwa, hv]

theorem arena_index_agree {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α} (hwa : ArenaWF a)
    (hwb : ArenaWF b) (hv : arenaVals b = arenaVals a) (i : Usize) :
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record b i =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record a i := by
  have hb := try_get_eq_ok_arenaCell hwb i
  have ha := try_get_eq_ok_arenaCell hwa i
  unfold verified_arena.Arena.try_get at hb ha
  unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
  simp only [alloc.sync.Arc.deref, lift, bind_ok] at hb ha ⊢
  rw [hb, ha, arenaCell_agree hwa hwb hv]

theorem arenaLen_agree {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α} (hwa : ArenaWF a)
    (hwb : ArenaWF b) (hv : arenaVals b = arenaVals a) : arenaLen b = arenaLen a := by
  rw [← arenaVals_length hwb, ← arenaVals_length hwa, hv]

theorem lookupDeclInMap_agree {ev ev' : env.Environment} (hE : EnvAgrees ev' ev) (n : U32) :
    lookupDeclInMap ev'.decls n = lookupDeclInMap ev.decls n :=
  map_get_snap _ _ _ _ _ _ (B := core.borrow.Borrow.Blanket U32) (fun _ => rfl) lawfulEq_u32
    (congrArg Prod.fst hE.1) hE.2.1 n

theorem nameGet_agree {ev ev' : env.Environment} (hE : EnvAgrees ev' ev) (q : Str) :
    nameGet ev' q = nameGet ev q :=
  map_get_snap _ _ _ _ _ _ (B := core.borrow.BorrowArc Str) (fun _ => rfl) lawfulEq_str
    (congrArg Prod.fst hE.2.2.1) hE.2.2.2.1 q

theorem internGet_agree {ev ev' : env.Environment} (hE : EnvAgrees ev' ev) (k : env.NameKey) :
    internGet ev' k = internGet ev k :=
  map_get_snap _ _ _ _ _ _ (B := core.borrow.Borrow.Blanket env.NameKey) (fun _ => rfl) lawfulEq_nameKey
    (congrArg Prod.fst hE.2.2.2.2.1) hE.2.2.2.2.2.1 k

theorem resolve_agree {ev ev' : env.Environment} (hE : EnvAgrees ev' ev) (ctx : synthetic.Context) (text : Str) :
    synthetic.resolve ev' ctx text = synthetic.resolve ev ctx text := by
  have := nameGet_agree hE text
  unfold nameGet at this
  unfold synthetic.resolve
  simp only [env.Environment.impl.name_map, bind_ok]
  rw [this]

/-- Agreeing environments have the same rows when the second has no checking cache or the first's. -/
theorem EnvRows.agree {ev ev' : env.Environment} {rows : U32 → Option env.Decl} (h : EnvRows ev rows)
    (hE : EnvAgrees ev' ev) (hc : ev'.checking_cache = none ∨ ev'.checking_cache = ev.checking_cache) :
    EnvRows ev' rows where
  map n := by rw [lookupDeclInMap_agree hE]; exact h.map n
  names := h.names
  dense c ds e := by
    rcases hc with hc | hc
    · rw [hc] at e; cases e
    · exact h.dense c ds (hc ▸ e)
  metaAbsent c ms e := by
    rcases hc with hc | hc
    · rw [hc] at e; cases e
    · exact h.metaAbsent c ms (hc ▸ e)
  metaClass c ms e := by
    rcases hc with hc | hc
    · rw [hc] at e; cases e
    · exact h.metaClass c ms (hc ▸ e)
  metaNonrec c ms e := by
    rcases hc with hc | hc
    · rw [hc] at e; cases e
    · exact h.metaNonrec c ms (hc ▸ e)
  metaPresent c ms e := by
    rcases hc with hc | hc
    · rw [hc] at e; cases e
    · exact h.metaPresent c ms (hc ▸ e)

/-- The environment invariant holds again over agreeing terms and an agreeing environment that has no
checking cache or the same one. -/
theorem EnvOK.agree {t t' : term.Terms} {ev ev' : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (h : EnvOK t ev ctx rows)
    (hcN : termCell t'.scope = termCell t.scope) (hlL : arenaLen t'.u.levels = arenaLen t.u.levels)
    (hE : EnvAgrees ev' ev) (hc : ev'.checking_cache = none ∨ ev'.checking_cache = ev.checking_cache)
    (hwN' : ArenaWF ev'.names) : EnvOK t' ev' ctx rows where
  table := h.table.agree hE hc
  tyClosed n d hd := by unfold TermClosed; rw [hcN]; exact h.tyClosed n d hd
  valueClosed n d v hs hd hk := by unfold TermClosed; rw [hcN]; exact h.valueClosed n d v hs hd hk
  rhsClosed n d np ni nm nmin rules k ind r hd hk hr := by
    unfold TermClosed; rw [hcN]; exact h.rhsClosed n d np ni nm nmin rules k ind r hd hk hr
  resLevel n d np ni ctors rec refl nst all res idx hd hk := by
    rw [hlL]; exact h.resLevel n d np ni ctors rec refl nst all res idx hd hk
  ctorFields := h.ctorFields
  reservedSafe n d text hd hn ht := by
    rw [arenaCell_agree h.namesWF hwN' hE.2.2.2.2.2.2.1] at hn
    exact h.reservedSafe n d text hd hn ht
  reservedNamed text n ht hr := by
    rw [arenaCell_agree h.namesWF hwN' hE.2.2.2.2.2.2.1]
    exact h.reservedNamed text n ht (by rw [← resolve_agree hE]; exact hr)
  rowsNamed n d hd := by
    rw [arenaLen_agree h.namesWF hwN' hE.2.2.2.2.2.2.1]
    exact h.rowsNamed n d hd
  namesWF := hwN'
  quotKind := h.quotKind

theorem keyDisplay_agree {ev ev' : env.Environment} (hw : ArenaWF ev.names)
    (hw' : ArenaWF ev'.names) (hv : arenaVals ev'.names = arenaVals ev.names) (k : env.NameKey) :
    keyDisplay ev' k = keyDisplay ev k := by
  have hidx : ∀ i,
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ev'.names i =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ev.names i :=
    fun i => arena_index_agree hw hw' hv i
  cases k with
  | Root => rfl
  | Str pre part =>
    unfold keyDisplay env.format_str_display
    by_cases h0 : pre = 0#u32
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte, lift, bind_ok, hidx]
  | Num pre i1 =>
    unfold keyDisplay env.format_num_display
    simp only [hidx]

/-- The name tables stay consistent in an agreeing environment. -/
theorem NameTablesOK.agree {ev ev' : env.Environment} (h : NameTablesOK ev) (hE : EnvAgrees ev' ev)
    (hwN' : ArenaWF ev'.names) (hwK' : ArenaWF ev'.name_keys) : NameTablesOK ev' := by
  obtain ⟨hwN, hwK, hlen, hk0, hn0, hname, hintern, hkeys, hdisp⟩ := h
  have hcN := arenaCell_agree hwN hwN' hE.2.2.2.2.2.2.1
  have hcK := arenaCell_agree hwK hwK' hE.2.2.2.2.2.2.2
  refine ⟨hwN', hwK', ?_, ?_, ?_, fun q n hq => ?_, fun k n hk => ?_, fun i k hk => ?_, fun i k hi hk => ?_⟩
  · rw [arenaLen_agree hwN hwN' hE.2.2.2.2.2.2.1, arenaLen_agree hwK hwK' hE.2.2.2.2.2.2.2, hlen]
  · rw [hcK]; exact hk0
  · rw [hcN]; exact hn0
  · rw [nameGet_agree hE] at hq; rw [hcN]; exact hname q n hq
  · rw [internGet_agree hE] at hk; rw [hcK]; exact hintern k n hk
  · rw [hcK] at hk
    obtain ⟨n, hn, hg⟩ := hkeys i k hk
    exact ⟨n, hn, by rw [internGet_agree hE]; exact hg⟩
  · rw [hcK] at hk
    obtain ⟨d, hd, hc⟩ := hdisp i k hi hk
    exact ⟨d, by rw [keyDisplay_agree hwN hwN' hE.2.2.2.2.2.2.1]; exact hd, by rw [hcN]; exact hc⟩

/-- The same names match a reference package over in-memory term stores with the same cells and an
agreeing environment without a checking cache. -/
def AuthorizedAgrees : Prop :=
  ∀ (t t' : term.Terms) (ev ev' : env.Environment) (ctx : synthetic.Context) (n : U32),
    StoreOK t.u.levels t.scope → StoreOK t'.u.levels t'.scope →
    LevelArenaWF t.u.levels → LevelArenaWF t'.u.levels →
    termCell t'.scope = termCell t.scope → arenaCell t'.u.levels = arenaCell t.u.levels → EnvAgrees ev' ev →
    ev'.checking_cache = none → ev.checking_cache = none →
    ArenaWF ev.names → ArenaWF ev'.names →
    ArenaWF ev.name_keys → ArenaWF ev'.name_keys →
    (NativeMatch t' ev' ctx n ↔ NativeMatch t ev ctx n)

theorem authorizedAgrees : AuthorizedAgrees := by
  sorry

#print axioms authorizedAgrees

theorem declRead_iff (x : Result (core.result.Result env.Decl (error_ast.Error error.Diagnostic))) (d : env.Decl) :
    (do
      let r ← x
      match r with
      | core.result.Result.Ok val => Result.ok (core.result.Result.Ok (E := nbe.Failure) val)
      | core.result.Result.Err e => do
        let e1 ← nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.«from» e
        Result.ok (core.result.Result.Err (T := env.Decl) e1)) = Result.ok (core.result.Result.Ok d) ↔
      x = Result.ok (.Ok d) := by
  constructor
  · intro h
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    cases r with
    | Ok v =>
      cases Result.ok_injective h
      exact hr
    | Err e =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
  · intro h
    rw [h]
    simp only [bind_ok]

theorem bind_ok_of {α β : Type} {x : Result α} {f : α → Result β} {a : α} {y : β}
    (hx : x = Result.ok a) (hf : f a = Result.ok y) : (do let a ← x; f a) = Result.ok y := by
  subst hx
  simpa using hf

open Classical in
theorem dite_exists_congr {α β : Type} {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) (f : α → β) :
    (if h : ∃ a, P a then some (f h.choose) else none) = (if h : ∃ a, Q a then some (f h.choose) else none) := by
  have : P = Q := funext fun a => propext (h a)
  subst this
  rfl

/-- Terms with the same node and level cells and an agreeing environment whose checking cache is empty or the same
read the same world, given that the names matching a reference package agree.

Route: declarations: where `ev` has a dense slice, `get_opt` reads it and `hrows.dense` gives `rows n`; the target map
gives `rows n` by `hrows.agree hE hc`; without a dense slice both read their maps. `authorized`: clearing only the
checking cache keeps `NativeMatch` both ways at fixed terms (`.grow`, with unchanged arenas, raw rows and
resolutions); apply that on each side, then `authorizedAgrees` (both caches empty) for the change of terms.
`resolve_agree` gives `HeadsKept`. -/
theorem staticWorld_agree {t t' : term.Terms} {ev ev' : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hok : StoreOK t.u.levels t.scope) (hok' : StoreOK t'.u.levels t'.scope)
    (hlw : LevelArenaWF t.u.levels) (hlw' : LevelArenaWF t'.u.levels)
    (hcN : termCell t'.scope = termCell t.scope)
    (hcL : arenaCell t'.u.levels = arenaCell t.u.levels) (hE : EnvAgrees ev' ev)
    (hc : ev'.checking_cache = none ∨ ev'.checking_cache = ev.checking_cache) (hrows : EnvRows ev rows)
    (hwN : ArenaWF ev.names) (hwN' : ArenaWF ev'.names)
    (hwK : ArenaWF ev.name_keys) (hwK' : ArenaWF ev'.name_keys) :
    staticWorld t' ev' ctx kn = staticWorld t ev ctx kn := by
  sorry

#print axioms staticWorld_agree
#print axioms EnvOK.agree
#print axioms NameTablesOK.agree

/-- `Input::rollback` with no batch in flight, to the checkpoint taken at `inpC`, gives back `inpC`'s
static world, environment invariant, name tables and term-store invariants, with the checkpoint closed
(`parse/transaction.rs:558-588`). The checkpoint's journal entry `e0` agrees with `inpC`'s environment,
as `env_begin_journaled` gives. -/
theorem input_rollback_world (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw)
    {inp inpC inp' : parse.Input} {cp : parse.transaction.Checkpoint} {e0 : env.Environment}
    {snaps : List env.Environment} {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hwfN : ArenaWF inp.env.names) (hwfK : ArenaWF inp.env.name_keys)
    (hokC : StoreOK inpC.t.u.levels inpC.t.scope) (hlwC : LevelArenaWF inpC.t.u.levels)
    (hEC : EnvOK inpC.t inpC.env ctx rows) (hNC : NameTablesOK inpC.env)
    (hCC : inpC.env.checking_cache = none)
    (hpre : TermsPrefix inpC.t inp.t) (hbl : inp.t.scope.base_len.val ≤ termLen inpC.t.scope)
    (hcp : term.Terms.checkpoint inpC.t = Result.ok cp.terms)
    (hj : EnvJournaled inp.env (snaps ++ [e0])) (hag0 : EnvAgrees inpC.env e0)
    (hn : cp.names.val = arenaLen inpC.env.names) (hKC : nbe.Known.new inpC.env ctx = Result.ok kn)
    (h : parse.transaction.Input.rollback inp cp = Result.ok (.Ok (), inp')) :
    staticWorld inp'.t inp'.env ctx kn = staticWorld inpC.t inpC.env ctx kn ∧
      nbe.Known.new inp'.env ctx = Result.ok kn ∧
      TermArenasEq inp'.t.scope inpC.t.scope ∧
      arenaVals inp'.t.u.levels = arenaVals inpC.t.u.levels ∧
      EnvAgrees inp'.env e0 ∧ EnvAgrees inp'.env inpC.env ∧
      inp'.jobs.val = [] ∧
      parse.views.ModuleViews.rollback inp.views inp'.t inp'.env cp.views = Result.ok inp'.views ∧
      EnvOK inp'.t inp'.env ctx rows ∧ NameTablesOK inp'.env ∧
      StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
      EnvJournaled inp'.env snaps ∧ inp'.env.checking_cache = none ∧
      inp'.transaction = cp.parent ∧ inp'.transaction_failed = false := by
  sorry

#print axioms input_rollback_world

#print axioms terms_checkpoint_spec
#print axioms EnvRows.agree
#print axioms arena_drain_from_vals
#print axioms storage_rewind_vals
#print axioms clear_view_current
#print axioms views_begin_current
#print axioms views_commit_current

/-! ### A nested transaction from a fresh input -/

/-- A run of the builder calls `Input::str_name`, `Input::num_name`, `Input::level` and `Input::node`
(`parse.rs`), each node built over well-formed children. -/
inductive BuilderRun : parse.Input → parse.Input → Prop
  | refl (inp : parse.Input) : BuilderRun inp inp
  | strName {inp inp1 inp' : parse.Input} {pre n : U32} {part : Str}
      (h : parse.Input.str_name inp pre part = Result.ok (n, inp1)) (r : BuilderRun inp1 inp') : BuilderRun inp inp'
  | numName {inp inp1 inp' : parse.Input} {pre n : U32} {part : num_bigint.biguint.BigUint}
      (h : parse.Input.num_name inp pre part = Result.ok (n, inp1)) (r : BuilderRun inp1 inp') : BuilderRun inp inp'
  | level {inp inp1 inp' : parse.Input} {lv : level_ast.Univ} {idx : U32}
      (h : parse.Input.level inp lv = Result.ok (idx, inp1)) (r : BuilderRun inp1 inp') : BuilderRun inp inp'
  | node {inp inp1 inp' : parse.Input} {nd : expr_ast.Node} {idx : U32} {raw : RawTerm}
      (hraw : RawOfNode (termCell inp.t.scope) nd raw)
      (h : parse.Input.node inp nd = Result.ok (idx, inp1)) (r : BuilderRun inp1 inp') : BuilderRun inp inp'

/-- Builder calls keep the term-store, environment and name-table invariants and the environment's
journal, extend the term arenas and change nothing but the terms and the environment. -/
theorem builderRun_inv {rows : U32 → Option env.Decl} {inp inp' : parse.Input} {snaps : List env.Environment}
    (hr : BuilderRun inp inp') (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hE : EnvOK inp.t inp.env synthetic.Context.LIVE rows) (hnt : NameTablesOK inp.env)
    (hj : EnvJournaled inp.env snaps) :
    StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
      EnvOK inp'.t inp'.env synthetic.Context.LIVE rows ∧ NameTablesOK inp'.env ∧ EnvJournaled inp'.env snaps ∧
      TermsPrefix inp.t inp'.t ∧
      inp' = { inp with t := inp'.t, env := inp'.env } := by
  sorry

#print axioms builderRun_inv

theorem input_new_env {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : parse.Input} (h : parse.Input.new threads = Result.ok inp) : env.Environment.new = Result.ok inp.env := by
  unfold parse.Input.new at h
  obtain ⟨t, -, h1⟩ := bind_eq_ok h
  obtain ⟨e, he, h2⟩ := bind_eq_ok h1
  iterate 16 obtain ⟨_, -, h2⟩ := bind_eq_ok h2
  cases Result.ok_injective h2
  exact he

/-- A nested transaction over a fresh input, on the path with no batch in flight
(`parse.rs`, `parse/transaction.rs:495-588`): after `Input::new`, a checkpoint, builder calls, an inner
checkpoint, builder calls, the inner commit, builder calls and the rollback of the outer checkpoint, the
input reads the static world it read right after the outer checkpoint, keeps its invariants and is
outside any transaction again. -/
theorem nested_transaction_trace (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw)
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {i0 i1 i2 i3 i4 i5 i6 i7 : parse.Input} {cp cq : parse.transaction.Checkpoint} {kn0 kn : nbe.Known}
    (hnew : parse.Input.new threads = Result.ok i0) (hkn0 : nbe.Known.new i0.env i0.context = Result.ok kn0)
    (hc1 : parse.transaction.Input.checkpoint i0 = Result.ok (.Ok cp, i1)) (hb1 : BuilderRun i1 i2)
    (hc2 : parse.transaction.Input.checkpoint i2 = Result.ok (.Ok cq, i3)) (hb2 : BuilderRun i3 i4)
    (hcm : parse.transaction.Input.commit_checkpoint i4 cq = Result.ok (.Ok (), i5)) (hb3 : BuilderRun i5 i6)
    (hrb : parse.transaction.Input.rollback i6 cp = Result.ok (.Ok (), i7))
    (hkn : nbe.Known.new i1.env synthetic.Context.LIVE = Result.ok kn) :
    staticWorld i7.t i7.env synthetic.Context.LIVE kn = staticWorld i1.t i1.env synthetic.Context.LIVE kn ∧
      nbe.Known.new i7.env synthetic.Context.LIVE = Result.ok kn ∧
      EnvOK i7.t i7.env synthetic.Context.LIVE (fun _ => none) ∧ NameTablesOK i7.env ∧
      StoreOK i7.t.u.levels i7.t.scope ∧ LevelArenaWF i7.t.u.levels ∧ InstOK i7.t ∧
      EnvJournaled i7.env List.nil ∧ i7.transaction = none ∧ i7.transaction_failed = false ∧
      i7.jobs.val = [] := by
  sorry

#print axioms nested_transaction_trace
#print axioms input_new_env

end Layered.Check
