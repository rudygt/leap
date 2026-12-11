import Layered.Check.VerifyRecsOk
import Layered.Check.NdjsonInductive
import Layered.Check.ParseSoundness
import Layered.Check.FlushFrames
import Layered.Check.InstallUninterpreted
import Layered.Check.Transaction
import Layered.Check.ValidateAllDeps

/-!
# The Record Rewind of `commit_inner` (`parse.rs:681-693`)

`commit_inner` takes a checkpoint before a record, runs it, and rewinds the expressions to the checkpoint
(`Terms::rewind_nodes`), keeping every level. The rewound arena holds exactly the checkpoint's nodes, so
every term reading at the checkpoint holds again. The dependency tables are not rewound: they stay closed
when the record marked only nodes below the checkpoint, which a walk from a root that decodes at the
checkpoint does, since it visits only the root's descendants.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

/-- `Terms::rewind_nodes` to the checkpoint of an earlier store that the current one extends: the term arenas are
the earlier store's, the levels stay, and the store invariants hold. -/
theorem terms_rewind_nodes_ok {t0 t t' : term.Terms} {sc : scope_backend.StorageCheckpoint}
    (hok0 : StoreOK t0.u.levels t0.scope) (hok : StoreOK t.u.levels t.scope)
    (hpre : TermsPrefix t0 t) (hbl : t.scope.base_len.val ≤ termLen t0.scope)
    (hcp : scope_backend.Storage.checkpoint t0.scope = Result.ok sc)
    (h : term.Terms.rewind_nodes t sc = Result.ok t') :
    StoreOK t'.u.levels t'.scope ∧ InstOK t' ∧ t'.u = t.u ∧ TermArenasEq t'.scope t0.scope := by
  sorry

/-- The dependency table stays closed when the expressions are cut back to a prefix below which it marks
everything, with the declared constants unchanged. -/
theorem DepClosed.rewind {a b : parse.Input} {N : Nat} (hdc : DepClosed a) (hmb : MarksBelow a N)
    (hbelow : ∀ i, i < N → termCell b.t.scope i = termCell a.t.scope i)
    (hsub : TermArenasExtend b.t.scope a.t.scope)
    (hdecl : ∀ n, Declared b n ↔ Declared a n) (hrd : b.recording_deps = a.recording_deps)
    (hsm : b.stream_memo = a.stream_memo) (hdeps : b.dependencies = a.dependencies) :
    DepClosed b := by
  sorry

/-- `Vec::extend` from an iterator appends the iterator's remaining elements. -/
theorem extendLoop_spec {I T : Type} {it : core.iter.traits.iterator.Iterator I T} {rest : I → List T}
    (hit : NextPops it.next rest) :
    ∀ (self : I) (acc v : alloc.vec.Vec T), StdModel.extendLoop it self acc = Result.ok v →
      v.val = acc.val ++ rest self := by
  partial_induct StdModel.extendLoop
  intro loop ih self acc v h
  beta_reduce at h
  obtain ⟨⟨item, self1⟩, hn, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := hit _ _ _ hn
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases hr : rest self with
  | nil =>
    rw [hr] at ho
    subst ho
    cases Result.ok_injective h
    simp
  | cons y ys =>
    rw [hr] at ho hrest
    simp only [List.head?_cons] at ho
    subst ho
    simp only [List.tail_cons] at hrest
    dsimp only at h
    obtain ⟨acc1, hp, h⟩ := bind_eq_ok h
    rw [ih _ _ _ h, hrest, vec_push_val hp]
    simp

/-- The term handles of a row that `check_kept_handles` bounds by the rewind mark `N`: its type, a
definition's value and a recursor's rule right-hand sides. -/
def KeptExprs (d : env.Decl) (N : Nat) : Prop :=
  d.ty.val < N ∧ (∀ v hints, d.kind = .Definition v hints → v.val < N) ∧
    ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, r.rhs.val < N

private theorem kept_exprs_list {d : env.Decl} {ret exprs : alloc.vec.Vec U32} {kl : alloc.vec.Vec U32}
    (hret : ret.val = [d.ty])
    (h : (match d.kind with
      | env.Kind.Definition value _ => do
        let ret1 ← alloc.vec.Vec.push ret value
        Result.ok (ret1, alloc.vec.Vec.new U32)
      | env.Kind.Inductive _ _ _ _ _ _ _ result index => do
        let kept_levels1 ←
          alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend alloc.alloc.Global
            (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter U32 2#usize) (alloc.vec.Vec.new U32)
            (Array.make 2#usize (result :: index :: List.nil))
        Result.ok (ret, kept_levels1)
      | env.Kind.Recursor _ _ _ _ rules _ _ => do
        let s := alloc.vec.Vec.deref rules
        let i1 ← core.slice.Slice.iter s
        let m ← core.iter.traits.iterator.Iterator.map.default (core.iter.traits.iterator.IteratorSliceIter env.Rule)
          parse.Input.check_kept_handles.closure.Insts.CoreOpsFunctionFnMutTupleShared0RuleU32 i1 ()
        let ret1 ← alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend alloc.alloc.Global
          (core.iter.traits.collect.IntoIterator.Blanket
            (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
              (core.iter.traits.iterator.IteratorSliceIter env.Rule)
              parse.Input.check_kept_handles.closure.Insts.CoreOpsFunctionFnMutTupleShared0RuleU32)) ret m
        Result.ok (ret1, alloc.vec.Vec.new U32)
      | _ => Result.ok (ret, alloc.vec.Vec.new U32)) = Result.ok (exprs, kl)) :
    d.ty ∈ exprs.val ∧ (∀ v hints, d.kind = .Definition v hints → v ∈ exprs.val) ∧
      ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, r.rhs ∈ exprs.val := by
  cases hk : d.kind with
  | Definition value hints =>
    rw [hk] at h
    obtain ⟨ret1, hp, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rw [vec_push_val hp, hret]
    refine ⟨by simp, fun v hs he => ?_, fun _ _ _ _ _ _ _ he => (by cases he)⟩
    cases he
    simp
  | Recursor np ni nm nmin rules k ind =>
    rw [hk] at h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    unfold core.slice.Slice.iter at hi1
    cases Result.ok_injective hi1
    obtain ⟨m, hm, h⟩ := bind_eq_ok h
    simp only [core.iter.traits.iterator.Iterator.map.default] at hm
    cases Result.ok_injective hm
    obtain ⟨ret1, hx, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend at hx
    simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at hx
    have hv := extendLoop_spec (map_pops
      (f := parse.Input.check_kept_handles.closure.Insts.CoreOpsFunctionFnMutTupleShared0RuleU32)
      (g := fun _ (r : env.Rule) => r.rhs) slice_pops
      (fun _ _ _ _ hc => ⟨(Prod.mk.inj (Result.ok_injective hc)).1.symm, rfl⟩)) _ _ _ hx
    rw [hv, hret]
    refine ⟨by simp, fun _ _ he => (by cases he), fun np' ni' nm' nmin' rules' k' ind' he r hr => ?_⟩
    cases he
    simp only [sliceRest, alloc.vec.Vec.deref, Slice.from_val, List.drop_zero, List.mem_append, List.mem_map]
    exact .inr ⟨r, hr, rfl⟩
  | _ =>
    rw [hk] at h
    dsimp only at h
    first
      | (rw [← (Prod.mk.inj (Result.ok_injective h)).1, hret]
         exact ⟨by simp, fun _ _ he => (by cases he), fun _ _ _ _ _ _ _ he => (by cases he)⟩)
      | (obtain ⟨kl1, -, h⟩ := bind_eq_ok h
         rw [← (Prod.mk.inj (Result.ok_injective h)).1, hret]
         exact ⟨by simp, fun _ _ he => (by cases he), fun _ _ _ _ _ _ _ he => (by cases he)⟩)

/-- `check_kept_handles`' loop (`parse.rs:1124-1145`): every row it visits that the environment holds keeps
its term handles below the rewind mark. -/
theorem check_kept_handles_loop_ok {i : parse.Input} {nodes levels : Usize} :
    ∀ iter : core.slice.iter.Iter U32, parse.Input.check_kept_handles_loop iter i nodes levels = Result.ok () →
      ∀ n ∈ sliceRest iter, ∀ d, env.Environment.get i.env n = Result.ok (.Ok d) → KeptExprs d nodes.val := by
  partial_induct parse.Input.check_kept_handles_loop
  intro loop ih iter h n hn d hd
  beta_reduce at h
  obtain ⟨⟨o, iter1⟩, hnx, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnx
  cases hr : sliceRest iter with
  | nil => rw [hr] at hn; cases hn
  | cons y ys =>
    rw [hr] at ho hrest hn
    simp only [List.head?_cons] at ho
    subst ho
    simp only [List.tail_cons] at hrest
    dsimp only at h
    obtain ⟨r, hget, h⟩ := bind_eq_ok h
    have later : loop iter1 = Result.ok () → n ∈ ys → KeptExprs d nodes.val := fun hl hn' =>
      ih iter1 hl n (by rw [hrest]; exact hn') d hd
    cases r with
    | Err e =>
      rcases List.mem_cons.mp hn with rfl | hn'
      · rw [hd] at hget; cases Result.ok_injective hget
      · exact later h hn'
    | Ok d' =>
      dsimp only at h
      obtain ⟨y1, hy1, h⟩ := bind_eq_ok h
      simp only [lift] at hy1
      cases Result.ok_injective hy1
      obtain ⟨⟨exprs, kl⟩, hek, h⟩ := bind_eq_ok h
      have hmem := kept_exprs_list (d := d') ?hret hek
      case hret => rfl
      obtain ⟨o1, -, h⟩ := bind_eq_ok h
      obtain ⟨exprs1, hx1, h⟩ := bind_eq_ok h
      have hsub : ∀ x ∈ exprs.val, x ∈ exprs1.val := by
        intro x hx
        split at hx1
        · cases Result.ok_injective hx1; exact hx
        · split at hx1
          · rw [vec_push_val hx1]; exact List.mem_append_left _ hx
          · cases Result.ok_injective hx1; exact hx
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      unfold core.slice.Slice.iter at hi1
      cases Result.ok_injective hi1
      obtain ⟨⟨b, it'⟩, hall, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        iterate 5 obtain ⟨_, -, h⟩ := bind_eq_ok h
        simp at h
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨i2, -, h⟩ := bind_eq_ok h
        obtain ⟨⟨b1, it2⟩, -, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        cases b1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          iterate 5 obtain ⟨_, -, h⟩ := bind_eq_ok h
          simp at h
        | true =>
          simp only [↓reduceIte] at h
          rcases List.mem_cons.mp hn with rfl | hn'
          · rw [hd] at hget
            cases Result.ok_injective hget
            have hlt := all_true (Q := fun x : U32 => x.val < nodes.val) slice_pops
              (fun x b p' hc => by
                simp only [parse.Input.check_kept_handles.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut,
                  lift, bind_ok] at hc
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc)
                refine ⟨rfl, fun hb => ?_⟩
                have := of_decide_eq_true hb
                simpa [UScalar.lt_equiv, U32.cast_Usize_val_eq] using this)
              _ _ _ hall rfl
            have hin : ∀ x ∈ exprs.val, x.val < nodes.val := fun x hx => hlt x (by
              simp only [sliceRest, alloc.vec.Vec.deref, Slice.from_val, List.drop_zero]
              exact hsub x hx)
            exact ⟨hin _ hmem.1, fun v hs he => hin _ (hmem.2.1 v hs he),
              fun np ni nm nmin rules k ind he r hr => hin _ (hmem.2.2 np ni nm nmin rules k ind he r hr)⟩
          · exact later h hn'

/-- `check_kept_handles` (`parse.rs:1124-1145`): every row a record wrote that the environment still holds
keeps its term handles below the rewind mark. -/
theorem check_kept_handles_ok {i : parse.Input} {written : Slice U32} {nodes : Usize}
    (h : parse.Input.check_kept_handles i written nodes = Result.ok ()) :
    ∀ n ∈ written.val, ∀ d, env.Environment.get i.env n = Result.ok (.Ok d) → KeptExprs d nodes.val := by
  unfold parse.Input.check_kept_handles at h
  obtain ⟨lv, -, h⟩ := bind_eq_ok h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  intro n hn d hd
  exact check_kept_handles_loop_ok _ h n (by simpa [sliceRest] using hn) d hd

/-- A closed dependency table marks only nodes of the arena. -/
theorem DepClosed.marksBelow {inp : parse.Input} (hwf : TermStoreWF inp.t.scope) (hdc : DepClosed inp) :
    MarksBelow inp (termLen inp.t.scope) := by
  sorry

/-- `Terms::checkpoint` reads the lengths of the term and level arenas. -/
theorem checkpoint_nodes {t : term.Terms} {cp : term.TermsCheckpoint} (hw : TermStoreWF t.scope)
    (h : term.Terms.checkpoint t = Result.ok cp) :
    scope_backend.Storage.checkpoint t.scope = Result.ok cp.storage ∧ cp.storage.packed.val = termLen t.scope := by
  sorry

/-- `Environment::log_writes` opens a write log and changes nothing else. -/
theorem log_writes_env {e e' : env.Environment} (h : env.Environment.log_writes e = Result.ok e') :
    ∃ w, e' = { e with written := w } := by
  unfold env.Environment.log_writes at h
  obtain ⟨⟨o, o1⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  exact ⟨o1, (Result.ok_injective h).symm⟩

/-- `Environment::take_writes` hands back the write log and closes it. -/
theorem take_writes_env {e e1 : env.Environment} {written : alloc.vec.Vec U32}
    (h : env.Environment.take_writes e = Result.ok (written, e1)) : e1 = { e with written := none } := by
  unfold env.Environment.take_writes at h
  obtain ⟨v, -, h⟩ := bind_eq_ok h
  exact (Prod.mk.inj (Result.ok_injective h)).2.symm

/-- The write log is invisible to dependency lookups. -/
theorem declared_written {inp : parse.Input} {w : Option (alloc.vec.Vec U32)} (n : U32) :
    Declared { inp with env := { inp.env with written := w } } n ↔ Declared inp n := Iff.rfl

/-- `Input::commit_inner` (`parse.rs:681-693`): a successful commit either commits a name, universe or
expression record, or takes a checkpoint, runs `record` with the environment's write log open, closes the
log, rewinds the expressions to the checkpoint and checks the written rows' handles. -/
theorem commit_inner_frame {self out : parse.Input} {record : ingest.Record}
    (h : parse.Input.commit_inner self record = Result.ok (.Ok (), out)) :
    parse.Input.commit_term self record = Result.ok (.Ok none, out) ∨
    ∃ v self1 cp e self2 written e1 t,
      parse.Input.commit_term self record = Result.ok (.Ok (some v), self1) ∧
      term.Terms.checkpoint self1.t = Result.ok cp ∧
      env.Environment.log_writes self1.env = Result.ok e ∧
      parse.Input.record { self1 with env := e } v = Result.ok (.Ok (), self2) ∧
      env.Environment.take_writes self2.env = Result.ok (written, e1) ∧
      term.Terms.rewind_nodes self2.t cp.storage = Result.ok t ∧
      parse.Input.check_kept_handles { self2 with t := t, env := e1 } (alloc.vec.Vec.deref written)
        cp.storage.packed = Result.ok () ∧
      out = { self2 with t := t, env := e1 } := by
  sorry

/-- The rewind of `commit_inner`: when the record extended the checkpoint's expressions and marked only nodes
below the checkpoint, the rewound input has the checkpoint's expressions with the record's levels, keeps the
store invariants and a closed dependency table, and every row the record wrote that remains keeps its term
handles below the checkpoint. -/
theorem commit_rewind_ok {self1 self2 : parse.Input} {sc : scope_backend.StorageCheckpoint}
    {written : alloc.vec.Vec U32} {e1 : env.Environment} {t : term.Terms}
    (hok1 : StoreOK self1.t.u.levels self1.t.scope) (hok2 : StoreOK self2.t.u.levels self2.t.scope)
    (hpre : TermsPrefix self1.t self2.t) (hbl : self2.t.scope.base_len.val ≤ termLen self1.t.scope)
    (hcp : scope_backend.Storage.checkpoint self1.t.scope = Result.ok sc)
    (hdc : DepClosed self2) (hmb : MarksBelow self2 (termLen self1.t.scope))
    (htw : env.Environment.take_writes self2.env = Result.ok (written, e1))
    (hrw : term.Terms.rewind_nodes self2.t sc = Result.ok t)
    (hkh : parse.Input.check_kept_handles { self2 with t := t, env := e1 } (alloc.vec.Vec.deref written) sc.packed =
      Result.ok ()) :
    StoreOK t.u.levels t.scope ∧ InstOK t ∧ t.u = self2.t.u ∧
      TermArenasEq t.scope self1.t.scope ∧
      e1 = { self2.env with written := none } ∧
      DepClosed { self2 with t := t, env := e1 } ∧
      MarksBelow { self2 with t := t, env := e1 } (termLen self1.t.scope) ∧
      ∀ n ∈ written.val, ∀ d, env.Environment.get e1 n = Result.ok (.Ok d) → KeptExprs d (termLen self1.t.scope) := by
  sorry

/-- A mutual definition block keeps the dependency table in use closed: it leaves the tables and the
expressions alone, and every constant declared before is declared after. -/
theorem mutual_definition_block_depClosed {inp inp' : parse.Input}
    {defs : alloc.vec.Vec declaration.MutualDefinition} {sf : declaration.Safety} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (hok : StoreOK inp.t.u.levels inp.t.scope) (hE : EnvOK inp.t inp.env ctx rows)
    (hdc : DepClosed inp) (h : declaration.Input.mutual_definition_block inp defs sf = Result.ok (.Ok (), inp')) :
    DepClosed inp' := by
  sorry

/-- Checking the queued jobs keeps the dependency table in use closed and keeps its marks below any bound: it
leaves the tables, the expressions and the views, may only reset the stream memo, and keeps every declared
constant. -/
theorem check_queued_depClosed
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    {inp inp' : parse.Input} {budgets : Usize × Usize} {useNsLex : Bool}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : Leap.Refinement.Levels.LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hnt : FlushNameTablesOK inp.env) (hdc : DepClosed inp)
    (h : parse.Input.check_queued_with_order inp budgets useNsLex = Result.ok (.Ok (), inp')) :
    DepClosed inp' ∧ ∀ N, MarksBelow inp N → MarksBelow inp' N := by
  sorry

#print axioms terms_rewind_nodes_ok
#print axioms check_queued_depClosed
#print axioms mutual_definition_block_depClosed
#print axioms commit_inner_frame
#print axioms commit_rewind_ok
#print axioms check_kept_handles_ok
#print axioms MarksBelow.of_dep
#print axioms DepClosed.rewind

end Layered.Check
