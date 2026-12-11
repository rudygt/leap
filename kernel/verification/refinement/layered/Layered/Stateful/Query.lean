import Layered.Stateful.Marks
import Layered.Stateful.HostBridge
import Layered.Check.QueryRead
import Layered.Check.QueryReclose
import Layered.Check.CtorFieldsWF
import Layered.Check.RowNodesCongr
import Layered.Session.DeclsCut
import Layered.Check.StageLit
import Model.Module.Rename
import Layered.Check.QueryRetry
import Layered.Check.Instantiate
import Layered.Check.PooledVerdicts
import Layered.Check.RawReaders
import Layered.Stateful.CallFrames
import Layered.Session.ValidateMap
import Layered.Check.VerifierNatRows

/-!
# Milestone 3 simulation blueprint: queries and inspections (`parse/query.rs`, `parse.rs`)

Decomposes the three query entry points (`whnf_under`, `infer_under`, `is_def_eq_under`) and the
read-only inspections (`get_decl`, `get_level`, `get_node`) into routine lemmas over `Rep`,
`RepFailed`, `Model.Step`, and `Model.Answers`:
- `check_string_literals` preservation of `Rep` (including `LiteralAdmission` when `string_package`
  flips from `false` to `true`);
- `live_known` + `pooled_verdicts` establishing `HolderOK` and `KnownNamesIn` for the query store;
- `parse.query.open` opening `n` λ/let binders and preserving `EnginePhysOK` + `TermsPrefix`;
- `parse.query.check_levels` guaranteeing universe-parameter membership;
- `parse.query.answer` physical frame (on `Ok` and `Err`) and soundness (`Model.Answers` on `Ok`);
- `parse.query.Input.query_loop0_loop0` on-demand native-verdict loop (combining `answer` with
  `native_authorized_phys_frame` and `rep_phys_after_refused_query`);
- `get_decl`, `get_level`, and `get_node`.

The entry points `whnf_under`, `infer_under` and `is_def_eq_under` run `flush` first; their
simulation theorems are in `Layered.Stateful.Flush`. `query` refuses invalid or duplicate parameters
and free locals (`parse/query.rs`) before `check_string_literals`, which gives `ps.Nodup`, the
parameter denotations and closedness on the `Ok` path.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Fixpoint
open Layered.Terms Layered.Check Layered.Sim Layered.Stateful.HostBridge

namespace Layered.Stateful

/-! ### Query pre-checks and store setup -/

section

open Layered.Session

private theorem exprFp_string_flag {s : parse.Input} {flag : Bool} {e : U32} {h : U128}
    (fp : ExprFp s e h) : ExprFp { s with string_package := flag } e h := by
  induction fp with
  | bound cell hash => exact .bound cell hash
  | free cell hash => exact .free cell hash
  | sort cell level hash => exact .sort cell level hash
  | const cell args fp hash folded => exact .const cell args fp hash folded
  | app cell _ _ hash ihF ihA => exact .app cell ihF ihA hash
  | lam cell _ _ hash ihD ihB => exact .lam cell ihD ihB hash
  | pi cell _ _ hash ihD ihB => exact .pi cell ihD ihB hash
  | letE cell _ _ _ hash ihT ihV ihB => exact .letE cell ihT ihV ihB hash
  | proj cell owner _ hash ih => exact .proj cell owner ih hash
  | nat cell hash => exact .nat cell hash
  | str cell hash => exact .str cell hash

private theorem string_support_receipt {s s' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (tables : NameTablesOK s.env)
    (cached : s.string_package = true → ∀ nm ∈ strLitNames, Spelled s.env nm)
    (h : parse.Input.string_literal_support s = .ok (r, s')) :
    s' = { s with string_package := s'.string_package } ∧
      (s'.string_package = true → ∀ nm ∈ strLitNames, Spelled s.env nm) ∧
      (r = .Ok () → s'.string_package = true) := by
  have ⟨same, status⟩ : s' = { s with string_package := s'.string_package } ∧
      (r = .Ok () ↔ s'.string_package = true) := by
    have hr := h
    unfold parse.Input.string_literal_support at hr
    unwind hr
    all_goals
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hr)
      refine ⟨rfl, ?_⟩
      constructor <;> intro hx <;> first | assumption | rfl | contradiction
  refine ⟨same, fun hflag => ?_, status.mp⟩
  cases status.mpr hflag
  exact string_support_spelled tables cached h

private theorem check_string_walk (s : parse.Input) (tables : NameTablesOK s.env)
    (cached : s.string_package = true → ∀ nm ∈ strLitNames, Spelled s.env nm) :
    ∀ (todo : alloc.vec.Vec U32)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (out : Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)),
      parse.Input.check_string_literals_loop todo s seen = .ok out →
        litOut out = { s with string_package := (litOut out).string_package } ∧
          ((litOut out).string_package = true → ∀ nm ∈ strLitNames, Spelled s.env nm) ∧
          (match out with
          | .inl _ => True
          | .inr (r, out) => r = .Ok () → out.string_package = true) := by
  partial_induct parse.Input.check_string_literals_loop
  intro loop ih todo seen out h
  have receipt {r out} (hr : parse.Input.string_literal_support s = .ok (r, out)) :=
    string_support_receipt tables cached hr
  unwind h using [receipt]
  all_goals first
    | exact ih _ _ _ h
    | (cases Result.ok_injective h; exact ⟨rfl, cached, trivial⟩)
    | (cases Result.ok_injective h; assumption)

private theorem rep_string_flag {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (flag : Bool) (hrep : Rep s k g ctr) (cached : flag = true → ∀ nm ∈ strLitNames, Spelled s.env nm) :
    Rep { s with string_package := flag } k g ctr := by
  let out := { s with string_package := flag }
  have hx : ArenasExtend s out := ArenasExtend.refl s
  have fp : FingerprintsAgree s out := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun n d h => by rw [declaration_identity_congr n rfl rfl rfl rfl]; exact h⟩
  obtain ⟨hfalse, kfalse, phys, rows, marks, caches, jobs⟩ := hrep
  refine ⟨hfalse, kfalse, ?_, ?_, ?_, ?_, ?_⟩
  · reframe_rep phys with [hx, fp]
  · reframe_rep rows with [hx, fp]
  · reframe_rep marks with [hx, fp]
  · have lit : LiteralAdmission out := ⟨cached, caches.literals.memo⟩
    have fp' : FingerprintsValidFor out out.fingerprints :=
      ⟨caches.fingerprints.1, caches.fingerprints.2.1, caches.fingerprints.2.2.1,
        fun e h hit => exprFp_string_flag (caches.fingerprints.2.2.2 e h hit)⟩
    reframe_rep caches with [hx, lit, fp']
  · reframe_rep jobs with [hx, fp]

private theorem closedClean_no_string {N : Nat → Option expr_ast.Node} {F : U32 → Prop}
    (closed : ClosedClean N (NodeClean [] True False) F) {e : U32}
    (hasStr : TermHasStr (fun u => N u.val) e) : ¬ F e := by
  have atNode {u : U32} {nd : expr_ast.Node} (found : N u.val = some nd) (hu : F u) :
      NodeClean [] True False nd ∧ ∀ c ∈ nodeChildren nd, F c := by
    obtain ⟨other, cell, clean, children⟩ := closed u hu
    cases Option.some.inj (cell.symm.trans found)
    exact ⟨clean, children⟩
  induction hasStr <;> intro hx
  all_goals
    obtain ⟨clean, children⟩ := atNode (by assumption) hx
    first
    | exact clean
    | exact ‹¬ F _› (children _ (by simp [nodeChildren]))

private theorem check_string_walk_clean {s : parse.Input} {out : parse.Input}
    (hw : TermStoreOK s.t.u.levels s.t.scope) :
    ∀ (todo : alloc.vec.Vec U32)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global),
      parse.Input.check_string_literals_loop todo s seen = .ok (.inl out) →
      WalkOK (termCell s.t.scope) (NodeClean [] True False) seen todo.val →
      ∃ F : U32 → Prop, (∀ x, SetMem seen x → F x) ∧ (∀ x ∈ todo.val, F x) ∧
        ClosedClean (termCell s.t.scope) (NodeClean [] True False) F := by
  partial_induct parse.Input.check_string_literals_loop
  intro loop ih todo seen h inv
  peel h as ⟨popped, hpop⟩
  obtain ⟨head, rest⟩ := popped
  rcases vec_pop_spec hpop with ⟨rfl, htodo⟩ | ⟨expr, rfl, htodo⟩
  · refine ⟨SetMem seen, fun _ hx => hx, by simp [htodo], ?_⟩
    intro x hx
    obtain ⟨nd, hc, hgood, children⟩ := inv x hx
    exact ⟨nd, hc, hgood, fun c hc => (children c hc).resolve_right (by simp [htodo])⟩
  · simp only [Aeneas.Std.uncurry_apply_pair] at h
    peel h as ⟨inserted, hins⟩
    obtain ⟨fresh, seen1⟩ := inserted
    have hm := hashset_insert_mem _ _ _ lawfulEq_u32 hins
    have advance {next : alloc.vec.Vec U32}
        (restPending : ∀ x ∈ rest.val, x ∈ next.val)
        (newNode : ∃ nd, termCell s.t.scope expr.val = some nd ∧ NodeClean [] True False nd ∧
          ∀ c ∈ nodeChildren nd, SetMem seen1 c ∨ c ∈ next.val)
        (step : loop next seen1 = .ok (.inl out)) :
        ∃ F : U32 → Prop, (∀ x, SetMem seen x → F x) ∧ (∀ x ∈ todo.val, F x) ∧
          ClosedClean (termCell s.t.scope) (NodeClean [] True False) F := by
      have oldSeen (x : U32) (hx : SetMem seen x) : SetMem seen1 x := (hm.2.2 x).2 (.inr hx)
      have oldPending (x : U32) (hx : x ∈ todo.val) : SetMem seen1 x ∨ x ∈ next.val := by
        rw [htodo, List.mem_append, List.mem_singleton] at hx
        exact hx.elim (fun h => .inr (restPending x h)) (fun h => .inl ((hm.2.2 x).2 (.inl h)))
      have inv' : WalkOK (termCell s.t.scope) (NodeClean [] True False) seen1 next.val := by
        intro x hx
        rcases (hm.2.2 x).1 hx with rfl | hx
        · exact newNode
        · obtain ⟨nd, hc, hg, kids⟩ := inv x hx
          exact ⟨nd, hc, hg, fun c hc => (kids c hc).elim (fun hs => .inl (oldSeen c hs)) (oldPending c)⟩
      obtain ⟨F, visited, pending, closed⟩ := ih _ _ step inv'
      exact ⟨F, fun x hx => visited x (oldSeen x hx),
        fun x hx => (oldPending x hx).elim (visited x) (pending x), closed⟩
    cases fresh
    · apply advance (fun _ hx => hx) _ h
      obtain ⟨nd, hc, hg, kids⟩ := inv expr (hm.2.1 rfl)
      refine ⟨nd, hc, hg, fun c hc => ?_⟩
      rcases kids c hc with hs | hp
      · exact .inl ((hm.2.2 c).2 (.inr hs))
      · rw [htodo, List.mem_append, List.mem_singleton] at hp
        exact hp.elim Or.inr (fun hc => .inl ((hm.2.2 c).2 (.inl hc)))
    · simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
      obtain ⟨view, hv, h⟩ := bind_eq_ok h
      have hex : ∃ nd, termCell s.t.scope expr.val = some nd := by
        unfold scope_backend.Storage.view_node at hv
        simp only [lift, bind_ok] at hv
        obtain ⟨p, hp, _⟩ := bind_eq_ok hv
        have hcell := arenaCell_of_index (α := scope_backend.PackedNode) hp
        rw [Layered.Terms.cast_usize_val] at hcell
        obtain ⟨raw, hraw⟩ := hw.decodes expr (hw.store.packed.some_lt hcell)
        exact rawTermDenotes_cell hraw
      obtain ⟨nd, hcell⟩ := hex
      have viewOK := view_node_cell hv hcell
      have visit {next : alloc.vec.Vec U32} (clean : NodeClean [] True False nd)
          (hnext : next.val = rest.val ++ nodeChildren nd)
          (step : loop next seen1 = .ok (.inl out)) :=
        advance (fun x hx => hnext ▸ List.mem_append_left _ hx)
          ⟨nd, hcell, clean, fun c hc => .inr (hnext ▸ List.mem_append_right _ hc)⟩ step
      cases view <;> simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at viewOK h
      case App | Lam | Pi =>
        subst nd
        peel h as ⟨v1, hv1⟩
        peel h as ⟨v2, hv2⟩
        exact visit trivial (by rw [Layered.Check.vec_push_val hv2, Layered.Check.vec_push_val hv1]; simp [nodeChildren, List.append_assoc]) h
      case Let =>
        subst nd
        peel h as ⟨v1, hv1⟩
        peel h as ⟨v2, hv2⟩
        peel h as ⟨v3, hv3⟩
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        exact visit trivial (by rw [Layered.Check.vec_push_val hv3, Layered.Check.vec_push_val hv2, Layered.Check.vec_push_val hv1]; simp [nodeChildren, List.append_assoc]) h
      case Proj =>
        subst nd
        peel h as ⟨v1, hv1⟩
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        exact visit (by simp [NodeClean]) (by rw [Layered.Check.vec_push_val hv1]; simp [nodeChildren]) h
      case Bound | Free | «Sort» =>
        subst nd
        exact visit trivial (by simp [nodeChildren]) h
      case Const =>
        obtain ⟨_, _, _, _, _, _, rfl, _⟩ := viewOK
        exact visit (by simp [NodeClean]) (by simp [nodeChildren]) h
      case Nat =>
        obtain ⟨_, rfl⟩ := viewOK
        exact visit trivial (by simp [nodeChildren]) h
      case Str =>
        peel h as ⟨p, hp⟩
        obtain ⟨r, input⟩ := p
        simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at h
        cases Result.ok_injective h

/-- `check_string_literals` mutates at most `s.string_package` (flipping `false → true` only when
the string literal package is admitted in `s.env`), preserving full `Rep`, leaving `t`/`env`
unchanged on both `Ok` and `Err`, and on `.Ok ()` ensuring any string literal in `e` implies
`s'.string_package = true`. -/
theorem check_string_literals_rep_frame {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (he : e.val < termLen s.t.scope)
    (hcall : parse.Input.check_string_literals s e = .ok (r, s')) :
    Rep s' k g ctr ∧ s'.t = s.t ∧ s'.env = s.env ∧
    (r = .Ok () → HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) e →
      s'.string_package = true) := by
  clear he
  have ⟨_, _, phys, _, _, caches, _⟩ := hrep
  unfold parse.Input.check_string_literals at hcall
  by_cases hs : s.string_package = true
  · simp only [hs, ↓reduceIte] at hcall
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨hrep, rfl, rfl, fun _ _ => hs⟩
  · simp only [ite_eq_right hs, lift, bind_ok] at hcall
    obtain ⟨seen, hseen, hcall⟩ := bind_eq_ok hcall
    obtain ⟨out, hout, hcall⟩ := bind_eq_ok hcall
    obtain ⟨same, ready, accepted⟩ := check_string_walk s phys.core.keys.tables caches.literals.cached _ _ _ hout
    cases out with
    | inl input =>
      simp only [litOut] at same ready
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      have ht := congrArg parse.Input.t same
      have henv := congrArg parse.Input.env same
      refine ⟨same.symm ▸ rep_string_flag _ hrep ready, ht, henv, fun _ hasStr => ?_⟩
      have empty : ∀ x, ¬ SetMem seen x := by
        simp only [std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
          std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hseen
        unwind hseen
        all_goals (cases Result.ok_injective hseen; simp [SetMem, KernelModel.FiniteMap.empty])
      obtain ⟨F, _, pending, closed⟩ := check_string_walk_clean phys.core.terms.store.terms _ _ hout
        (fun x hx => absurd hx (empty x))
      exact (closedClean_no_string closed hasStr (pending e (by change e ∈ [e]; simp))).elim
    | inr result =>
      obtain ⟨verdict, input⟩ := result
      simp only [litOut] at same ready
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      have ht := congrArg parse.Input.t same
      have henv := congrArg parse.Input.env same
      refine ⟨same.symm ▸ rep_string_flag _ hrep ready, ht, henv, fun hr _ => ?_⟩
      exact accepted hr

end

/-- `scope_backend.Storage.has_free_at` is preserved across any `TermArenasExtend` onto a
well-formed packed arena (transports the original-operand no-free guard across query retries). -/
theorem has_free_at_of_extends {s₁ s₂ : scope_backend.Storage} {e : U32} {b : Bool}
    (hw₂ : ArenaWF s₂.packed) (hx : TermArenasExtend s₁ s₂)
    (h : scope_backend.Storage.has_free_at s₁ e = .ok b) :
    scope_backend.Storage.has_free_at s₂ e = .ok b := by
  unfold scope_backend.Storage.has_free_at at h ⊢
  simp only [lift, bind_ok] at h ⊢
  obtain ⟨pn, hpn, hf⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  have hcell : arenaCell s₂.packed (UScalar.cast .Usize e).val = some pn :=
    hx.packed _ _ (arenaCell_of_index hpn)
  rw [show verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord s₂.packed (UScalar.cast UScalarTy.Usize e) = .ok pn
      from Layered.Terms.arena_index_of_cell hw₂ hcell, bind_ok]
  exact hf

/-- `live_known` and `pooled_verdicts` produce a `Store` satisfying `StorePhysOK`, `HolderOK`,
and `KnownNamesIn` against `s.env` at `Context::LIVE`. -/
theorem query_store_setup {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {known : nbe.Known}
    {vs : std.collections.hash.map.HashMap U32 Bool rustc_hash.FxBuildHasher alloc.alloc.Global}
    {st : nbe.Store}
    (hrep : Rep s k g ctr)
    (hknown : parse.Input.live_known s = .ok known)
    (hpool : parse.Input.pooled_verdicts s known = .ok vs)
    (hst : nbe.Store.with_verdicts known vs = .ok st) :
    StorePhysOK st s.t.scope s.env.names ∧
    HolderOK s.t s.env st.verdict_known st.native ∧
    KnownNamesIn known s.env.names := by
  obtain ⟨_, _, phys, _, _, caches, _⟩ := hrep
  obtain ⟨_, _, holder⟩ := query_store_verdicts caches.baseHolder
    (fun st hm => (caches.pool st hm).holder) hknown hpool hst
  refine ⟨storePhysOK_with_verdicts hst, holder, ?_⟩
  have resolutions := knownResolutions_of_live_known hknown
  have bound (n : U32) (hm : some n ∈ knownOptions known) : n.val < arenaLen s.env.names := by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    have bound : i < (knownTexts.map toStr).length := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      simpa [knownOptions, knownTexts] using this
    obtain ⟨txt, htxt⟩ : ∃ txt, (knownTexts.map toStr)[i]? = some txt :=
      ⟨_, List.getElem?_eq_getElem bound⟩
    have read := resolutions i txt (some n) htxt hi
    rw [resolve_live_get _ _ _ (by simp [synthetic.Context.LIVE])] at read
    obtain ⟨_, lookup, ret⟩ := bind_eq_ok read
    cases Result.ok_injective ret
    exact phys.core.keys.tables.1.some_lt (phys.core.keys.tables.2.2.2.2.2.1 _ _ lookup)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro n h <;> exact bound n (by simp [knownOptions, h])

/-! ### `open`, `check_levels`, `answer`, and the query retry loop (`query_loop0_loop0`) -/

private theorem query_local_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {ty out : U32} {value : Option U32}
    (phys : EnginePhysOK rows ck.en) (hTy : ty.val < termLen ck.en.t.scope)
    (hVal : ∀ v, value = some v → v.val < termLen ck.en.t.scope)
    (run : check.Checker.local ck ty value none = .ok (out, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ out.val < termLen ck'.en.t.scope := by
  obtain ⟨after, hPrefix, _, bound⟩ := checker_local_terms_phys_frame phys.terms hTy hVal run
  refine ⟨⟨after, ?_⟩, hPrefix, bound⟩
  unfold check.Checker.local at run
  peel run as ⟨pushed, hPush⟩
  obtain ⟨id, en⟩ := pushed
  unfold nbe.Engine.push_local at hPush
  peel hPush as ⟨step, hStep⟩
  peel hPush as ⟨step, hStep⟩
  peel hPush as ⟨step, hStep⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hPush)
  peel run as ⟨node, hNode⟩
  obtain ⟨v, t⟩ := node
  have hNames := (terms_node_phys_frame (nd := .Free _) phys.terms.terms phys.names.tNames trivial hNode).2.1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact ⟨hNames, phys.names.storeNames, phys.names.envRows, phys.names.envNames, phys.names.keys,
    phys.names.known, phys.names.ctxNames, phys.names.params, phys.names.failureNames⟩

private theorem query_subst_frame {rows : U32 → Option env.Decl} {ck : check.Checker} {t : term.Terms}
    {e out : U32} {locals : alloc.vec.Vec U32}
    (phys : EnginePhysOK rows ck.en) (he : e.val < termLen ck.en.t.scope)
    (hl : ∀ x ∈ locals.val, x.val < termLen ck.en.t.scope)
    (run : term.Terms.subst_many ck.en.t e (alloc.vec.Vec.deref locals) = .ok (out, t)) :
    EnginePhysOK rows { ck.en with t := t } ∧ TermsPrefix ck.en.t t ∧ out.val < termLen t.scope := by
  obtain ⟨ht, hn, hpre, hbound⟩ := terms_subst_many_phys_frame phys.terms.terms phys.names.tNames he
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hl) run
  exact ⟨⟨phys.terms.withTerms ht hpre, phys.names.withTerms hn⟩, hpre, hbound⟩

private theorem query_prefix_bound {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (hp : EnginePhysOK rows en) (hp' : EnginePhysOK rows en') (hx : TermsPrefix en.t en'.t)
    {e : U32} (he : e.val < termLen en.t.scope) : e.val < termLen en'.t.scope :=
  Nat.lt_of_lt_of_le he (termLen_le_of_prefix hp.terms.terms.store.terms.store hp'.terms.terms.store.terms.store hx)

private theorem query_view_child_bound {L : verified_arena.Arena level_ast.Univ}
    {sc : scope_backend.Storage} {e : U32} {node : expr_ast.Node}
    (hok : TermStoreOK L sc) (he : e.val < termLen sc) (hc : termCell sc e.val = some node)
    {child : U32} (hm : child ∈ nodeChildren node) : child.val < termLen sc := by
  obtain ⟨_, raw⟩ := hok.decodes e he
  obtain ⟨_, hchild⟩ := Layered.Check.RawTermDenotes.child_raw raw hc hm
  obtain ⟨_, hit⟩ := rawTermDenotes_cell hchild
  exact termCell_some_lt hok.store.packed hit

set_option maxHeartbeats 1500000 in
private theorem query_open_inner_frame {rows : U32 → Option env.Decl} (n q : Usize) :
    ∀ (ck : check.Checker) (locals : alloc.vec.Vec U32) (e : U32) (i : Usize) out,
      parse.query.open_loop0_loop0 ck n locals q e i = .ok out →
      EnginePhysOK rows ck.en →
      e.val < termLen ck.en.t.scope →
      (∀ x ∈ locals.val, x.val < termLen ck.en.t.scope) →
      match out with
      | .inl (_, after) => EnginePhysOK rows after.en ∧ TermsPrefix ck.en.t after.en.t
      | .inr (after, vars, body) =>
        EnginePhysOK rows after.en ∧ TermsPrefix ck.en.t after.en.t ∧
        vars.val.length = locals.val.length + (if q = 0#usize then n.val - i.val else 0) ∧
        (∀ x ∈ vars.val, x.val < termLen after.en.t.scope) ∧ body.val < termLen after.en.t.scope := by
  partial_induct parse.query.open_loop0_loop0
  intro loop ih ck locals e i out h hp he hl
  by_cases hlt : i < n
  · simp only [hlt, ↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
    obtain ⟨view, hv, h⟩ := bind_eq_ok h
    obtain ⟨step, hstep, h⟩ := bind_eq_ok h
    have result :
        match step with
        | .inr (_, after) => after = ck
        | .inl (after, vars, body) =>
          EnginePhysOK rows after.en ∧ TermsPrefix ck.en.t after.en.t ∧
          vars.val.length = locals.val.length + (if q = 0#usize then 1 else 0) ∧
          (∀ x ∈ vars.val, x.val < termLen after.en.t.scope) ∧ body.val < termLen after.en.t.scope := by
      have childBound {nd : expr_ast.Node} (hc : termCell ck.en.t.scope e.val = some nd)
          {child : U32} (hm : child ∈ nodeChildren nd) : child.val < termLen ck.en.t.scope :=
        query_view_child_bound hp.terms.terms.store.terms he hc hm
      have viewOK := view_node_spec hv
      have first {after : check.Checker} {vars : alloc.vec.Vec U32} {x body : U32}
          (hq : q = 0#usize) (hp' : EnginePhysOK rows after.en)
          (hx : TermsPrefix ck.en.t after.en.t) (hbody : body.val < termLen ck.en.t.scope)
          (hNew : x.val < termLen after.en.t.scope) (hPush : alloc.vec.Vec.push locals x = .ok vars) :
          EnginePhysOK rows after.en ∧ TermsPrefix ck.en.t after.en.t ∧
          vars.val.length = locals.val.length + (if q = 0#usize then 1 else 0) ∧
          (∀ x ∈ vars.val, x.val < termLen after.en.t.scope) ∧ body.val < termLen after.en.t.scope := by
        refine ⟨hp', hx, by simp [Leap.Refinement.Models.vec_push_val hPush, hq], ?_, query_prefix_bound hp hp' hx hbody⟩
        intro y hy
        rw [Leap.Refinement.Models.vec_push_val hPush, List.mem_append, List.mem_singleton] at hy
        exact hy.elim (fun h => query_prefix_bound hp hp' hx (hl y h)) (fun eq => eq ▸ hNew)
      cases view
      case Lam ty body =>
        have ht := childBound viewOK (child := ty) (by simp [nodeChildren])
        have hb := childBound viewOK (child := body) (by simp [nodeChildren])
        by_cases hq : q = 0#usize
        · simp only [hq, ↓reduceIte] at hstep
          peel hstep as ⟨sub, hSub⟩
          obtain ⟨ty', t⟩ := sub
          peel hstep as ⟨loc, hLoc⟩
          obtain ⟨x, after⟩ := loc
          peel hstep as ⟨vars, hPush⟩
          cases Result.ok_injective hstep
          obtain ⟨hs, pre, bound⟩ := query_subst_frame hp ht hl hSub
          obtain ⟨hAfter, pre', hNew⟩ := query_local_frame hs bound (by simp) hLoc
          exact first hq hAfter (pre.trans pre') hb hNew hPush
        · simp only [hq, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at hstep
          cases Result.ok_injective hstep
          exact ⟨hp, TermsPrefix.refl _, by simp [hq], hl, hb⟩
      case Let ty value body =>
        have ht := childBound viewOK (child := ty) (by simp [nodeChildren])
        have hv := childBound viewOK (child := value) (by simp [nodeChildren])
        have hb := childBound viewOK (child := body) (by simp [nodeChildren])
        by_cases hq : q = 0#usize
        · simp only [hq, ↓reduceIte] at hstep
          peel hstep as ⟨subTy, hSubTy⟩
          obtain ⟨ty', t⟩ := subTy
          peel hstep as ⟨subVal, hSubVal⟩
          obtain ⟨v', t'⟩ := subVal
          peel hstep as ⟨loc, hLoc⟩
          obtain ⟨x, after⟩ := loc
          peel hstep as ⟨vars, hPush⟩
          cases Result.ok_injective hstep
          obtain ⟨p1, pre1, ht'⟩ := query_subst_frame hp ht hl hSubTy
          obtain ⟨p2, pre2, hv'⟩ := query_subst_frame (ck := { ck with en := { ck.en with t := t } }) p1
            (query_prefix_bound hp p1 pre1 hv)
            (fun v hm => query_prefix_bound hp p1 pre1 (hl v hm)) hSubVal
          obtain ⟨hAfter, pre3, hNew⟩ := query_local_frame p2 (query_prefix_bound p1 p2 pre2 ht')
            (fun v h => Option.some.inj h ▸ hv') hLoc
          exact first hq hAfter ((pre1.trans pre2).trans pre3) hb hNew hPush
        · simp only [hq, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at hstep
          cases Result.ok_injective hstep
          exact ⟨hp, TermsPrefix.refl _, by simp [hq], hl, hb⟩
      all_goals
        iterate 6 peel hstep as ⟨discard, hDiscard⟩
        cases Result.ok_injective hstep
        rfl
    cases step with
    | inr err =>
      obtain ⟨msg, after⟩ := err
      change after = ck at result
      subst after
      cases Result.ok_injective h
      exact ⟨hp, TermsPrefix.refl _⟩
    | inl success =>
      obtain ⟨after, vars, body⟩ := success
      obtain ⟨hp', hx, hlen, hl', hb⟩ := result
      have hi := Leap.Refinement.Models.usize_wrapping_succ_val i (show i.val < n.val from hlt) (by scalar_tac)
      have recur := ih _ _ _ _ _ h hp' hb hl'
      cases out with
      | inl err => exact ⟨recur.1, hx.trans recur.2⟩
      | inr success =>
        obtain ⟨post, postVars, postBody⟩ := success
        refine ⟨recur.1, hx.trans recur.2.1, ?_, recur.2.2.2⟩
        rw [recur.2.2.1, hlen]
        by_cases hq : q = 0#usize
        · simp only [hq, ↓reduceIte, hi]
          have hi_lt : i.val < n.val := hlt
          omega
        · simp [hq]
  · simp only [hlt, ↓reduceIte] at h
    cases Result.ok_injective h
    have hge : n.val ≤ i.val := Nat.le_of_not_gt hlt
    exact ⟨hp, TermsPrefix.refl _, by simp [Nat.sub_eq_zero_of_le hge], hl, he⟩


private theorem query_open_outer_frame {rows : U32 → Option env.Decl} (n : Usize) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)) (ck : check.Checker)
      (locals bodies : alloc.vec.Vec U32) out,
      parse.query.open_loop0 iter ck n locals bodies = .ok out →
      EnginePhysOK rows ck.en →
      (∀ e ∈ iter.iter.slice.val.drop iter.iter.i, e.val < termLen ck.en.t.scope) →
      (∀ x ∈ locals.val, x.val < termLen ck.en.t.scope) →
      (∀ x ∈ bodies.val, x.val < termLen ck.en.t.scope) →
      EnginePhysOK rows out.2.en ∧ TermsPrefix ck.en.t out.2.en.t ∧
      (∀ vars es, out.1 = .Ok (vars, es) →
        vars.val.length = locals.val.length +
          (if iter.count = 0#usize ∧ iter.iter.i < iter.iter.slice.val.length then n.val else 0) ∧
        es.val.length = bodies.val.length + (iter.iter.slice.val.length - iter.iter.i) ∧
        (∀ x ∈ vars.val, x.val < termLen out.2.en.t.scope) ∧
        (∀ x ∈ es.val, x.val < termLen out.2.en.t.scope)) := by
  partial_induct parse.query.open_loop0
  intro loop ih iter ck locals bodies out h hp hes hl hb
  peel h as ⟨step, hStep⟩
  obtain ⟨head, next⟩ := step
  rcases enumerate_next_cases' hStep with ⟨hend, rfl⟩ | ⟨hi, rfl, hslice, hindex, hcount⟩
  · cases Result.ok_injective h
    refine ⟨hp, TermsPrefix.refl _, ?_⟩
    intro vars es heq
    cases heq
    have hn : ¬ iter.iter.i < iter.iter.slice.val.length := by omega
    exact ⟨by simp [hn], by simp [Nat.sub_eq_zero_of_le hend], hl, hb⟩
  · simp only [Aeneas.Std.uncurry_apply_pair] at h
    peel h as ⟨opened, hop⟩
    have hd := List.drop_eq_getElem_cons hi
    have he := hes _ (by rw [hd]; exact List.mem_cons_self ..)
    have frame := query_open_inner_frame n iter.count _ _ _ _ _ hop hp he hl
    cases opened with
    | inl err =>
      obtain ⟨msg, after⟩ := err
      cases Result.ok_injective h
      exact ⟨frame.1, frame.2, fun _ _ heq => by cases heq⟩
    | inr success =>
      obtain ⟨after, vars, body⟩ := success
      obtain ⟨hp', hx, hlen, hl', hbody⟩ := frame
      peel h as ⟨sub, hSub⟩
      obtain ⟨outBody, t⟩ := sub
      obtain ⟨hp'', hx', hOutBody⟩ := query_subst_frame hp' hbody hl' hSub
      peel h as ⟨bodies', hPush⟩
      have hpre := hx.trans hx'
      have hes' : ∀ e ∈ next.iter.slice.val.drop next.iter.i, e.val < termLen t.scope := by
        intro e hm
        rw [hslice, hindex] at hm
        exact query_prefix_bound hp hp'' hpre (hes e (by rw [hd]; exact List.mem_cons_of_mem _ hm))
      have hNewBodies : ∀ e ∈ bodies'.val, e.val < termLen t.scope := by
        intro e hm
        rw [Leap.Refinement.Models.vec_push_val hPush, List.mem_append, List.mem_singleton] at hm
        exact hm.elim (fun h => query_prefix_bound hp hp'' hpre (hb e h)) (fun eq => eq ▸ hOutBody)
      obtain ⟨hpOut, hxOut, hOut⟩ := ih _ _ _ _ _ h hp'' hes'
        (fun x hx => query_prefix_bound hp' hp'' hx' (hl' x hx)) hNewBodies
      refine ⟨hpOut, hpre.trans hxOut, fun xs es rr => ?_⟩
      obtain ⟨hvars, hbs, hxVars, hxBodies⟩ := hOut xs es rr
      have hNotZero : next.count ≠ 0#usize := by
        intro eq
        rw [eq] at hcount
        have hZero : (0#usize : Usize).val = 0 := rfl
        omega
      refine ⟨?_, ?_, hxVars, hxBodies⟩
      · rw [hvars, hlen]
        have hZero : (0#usize : Usize).val = 0 := rfl
        simp [hNotZero, hi, hZero]
      · rw [hbs, Leap.Refinement.Models.vec_push_val hPush, hslice, hindex]
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
        omega

/-- `parse.query.open` opens `n` λ/let binders from `es` into `ck`, preserving `EnginePhysOK` and
`TermsPrefix` on both `Ok` and `Err`, with all returned locals and bodies in range of `ck'.en.t`. On an empty `es`
nothing is opened, whatever `n`. -/
theorem query_open_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {es : Slice U32} {n : Usize}
    {r : core.result.Result ((alloc.vec.Vec U32) × (alloc.vec.Vec U32))
      (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (hes : ∀ e ∈ es.val, e.val < termLen ck.en.t.scope)
    (hcall : parse.query.open ck es n = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
    (∀ locals bodies, r = .Ok (locals, bodies) →
      locals.val.length = (if es.val.isEmpty then 0 else n.val) ∧ bodies.val.length = es.val.length ∧
      (∀ v ∈ locals.val, v.val < termLen ck'.en.t.scope) ∧
      (∀ b ∈ bodies.val, b.val < termLen ck'.en.t.scope)) := by
  unfold parse.query.open at hcall
  peel hcall as ⟨it, hit⟩
  peel hcall as ⟨en, hen⟩
  unfold core.slice.Slice.iter at hit
  cases Result.ok_injective hit
  unfold core.iter.traits.iterator.Iterator.enumerate.trait_default at hen
  cases Result.ok_injective hen
  have he := query_open_outer_frame n _ _ _ _ _ hcall hp (by simpa using hes) (by simp [alloc.vec.Vec.new])
    (by simp [alloc.vec.Vec.new])
  refine ⟨he.1, he.2.1, fun locals bodies eq => ?_⟩
  obtain ⟨hl, hb, hvb, hbb⟩ := he.2.2 locals bodies eq
  refine ⟨?_, ?_, hvb, hbb⟩
  · cases eh : es.val <;> simpa [alloc.vec.Vec.new, eh] using hl
  · simpa [alloc.vec.Vec.new] using hb

private noncomputable def queryDecodeName (s : parse.Input) (n : U32) : Option Model.Name := by
  classical
  exact if h : ∃ nm, DenotesName s n nm then some (Classical.choose h) else none

private theorem queryDecodeName_of {s : parse.Input} {n : U32} {nm : Model.Name}
    (h : DenotesName s n nm) : queryDecodeName s n = some nm := by
  classical
  unfold queryDecodeName
  split
  · rename_i hex
    exact congrArg some ((Classical.choose_spec hex).functional h)
  · rename_i hn
    exact (hn ⟨nm, h⟩).elim

private theorem queryLevelTree {s : parse.Input} {en : nbe.Engine} (ht : en.t = s.t)
    {l : U32} {u : Model.ULevel} (h : DenotesLevel s l u) :
    PhysLevelTree (srcLevelsOfWorld (engineWorld en)) (queryDecodeName s) l u := by
  have cell {p : U32} {raw : level_ast.Univ} (hc : arenaCell s.t.u.levels p.val = some raw) :
      srcLevelsOfWorld (engineWorld en) p.val = some raw := by
    rw [srcLevelsOfWorld_u32]
    change arenaCell en.t.u.levels p.val = some raw
    rwa [ht]
  induction h with
  | zero hc => exact .zero (cell hc)
  | param hc hn => exact .param (cell hc) (queryDecodeName_of hn)
  | succ hc _ ih => exact .succ (cell hc) ih
  | max hc _ _ ih1 ih2 => exact .max (cell hc) ih1 ih2
  | imax hc _ _ ih1 ih2 => exact .imax (cell hc) ih1 ih2

private theorem queryTermTree {s : parse.Input} {en : nbe.Engine} (ht : en.t = s.t)
    {e : U32} {tm : Model.Term} (h : DenotesTerm s e tm) :
    PhysTermTree (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en)) (queryDecodeName s) e tm := by
  have cell {p : U32} {raw : expr_ast.Node} (hc : termCell s.t.scope p.val = some raw) :
      nodesOfWorld (engineWorld en) p.val = some raw := by
    rw [nodesOfWorld_u32]
    change termCell en.t.scope p.val = some raw
    rwa [ht]
  induction h with
  | bound hc => exact .bound (cell hc)
  | free hc => exact .free (cell hc)
  | sort hc hl => exact .sort (cell hc) (queryLevelTree ht hl)
  | const hc hn hls => exact .const (cell hc) (queryDecodeName_of hn) (hls.imp fun _ _ h => queryLevelTree ht h)
  | app hc _ _ ih1 ih2 => exact .app (cell hc) ih1 ih2
  | lam hc _ _ ih1 ih2 => exact .lam (cell hc) ih1 ih2
  | pi hc _ _ ih1 ih2 => exact .pi (cell hc) ih1 ih2
  | letE hc _ _ _ ih1 ih2 ih3 => exact .letE (cell hc) ih1 ih2 ih3
  | proj hc hn _ ih => exact .proj (cell hc) (queryDecodeName_of hn) ih
  | natLit hc => exact .natLit (cell hc)
  | strLit hc => exact .strLit (cell hc)

/-- `parse.query.check_levels` succeeds only when every universe parameter occurring in the denoted
term `tm` of `root` belongs to the query's parameter list `ps`. Route: `Check.check_levels_sound`, whose
`StoreOK`/`LevelArenaWF` premises come from `htp`. -/
theorem query_check_levels_sound {s : parse.Input} {ck : check.Checker} {root : U32}
    {ps : List Model.Name} {tm : Model.Term}
    (hckT : ck.en.t = s.t) (hckE : ck.en.env = s.env) (htp : TermsPhysOK s.t)
    (hps : List.Forall₂ (DenotesName s) ck.en.params.val ps)
    (hroot : DenotesTerm s root tm)
    (hcall : parse.query.check_levels ck root = .ok (.Ok ())) :
    tm.LevelsIn ps := by
  have scope := check_levels_sound (by rw [hckT]; exact htp.store) (by rw [hckT]; exact htp.levels) hcall
  exact physTermTree_levelsIn (hps.imp fun _ _ h => queryDecodeName_of h) (queryTermTree hckT hroot) scope

/-- `parse.query.answer` preserves `EnginePhysOK` and `TermsPrefix` on both `Ok` and `Err`, and
returns an in-range expression handle on `.Ok (.Term res)`. -/
theorem query_answer_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {q : parse.query.Query} {n : Usize}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (hq : match q with
      | .Whnf e | .Infer e => e.val < termLen ck.en.t.scope
      | .DefEq a b => a.val < termLen ck.en.t.scope ∧ b.val < termLen ck.en.t.scope)
    (hcall : parse.query.answer ck q n = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
    (∀ res, r = .Ok (.Term res) → res.val < termLen ck'.en.t.scope) := by
  have ofIndex {v : alloc.vec.Vec U32} {i : Usize} {x : U32}
      (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) v i = .ok x) :
      x ∈ v.val := List.mem_of_getElem? (vec_index_usize_val read)
  cases q <;> simp only [parse.query.answer, lift, bind_ok] at hcall
  case DefEq a b =>
    peel hcall as ⟨opened, openRun⟩
    obtain ⟨opened, ck1⟩ := opened
    obtain ⟨hp1, pre1, bounds⟩ := query_open_phys_frame hp
      (by
        intro x mem
        change x ∈ [a, b] at mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact hq.1
        · cases List.mem_singleton.mp mem
          exact hq.2) openRun
    cases opened with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨hp1, pre1, (fun _ eq => by cases eq)⟩
    | Ok value =>
      obtain ⟨locals, bodies⟩ := value
      have bodiesIn := (bounds locals bodies rfl).2.2.2
      peel hcall as ⟨a', readA⟩
      peel hcall as ⟨b', readB⟩
      peel hcall as ⟨answer, defeq⟩
      obtain ⟨answer, ck2⟩ := answer
      obtain ⟨hp2, pre2, _⟩ :=
        checker_defeq_phys_frame hp1 (bodiesIn _ (ofIndex readA)) (bodiesIn _ (ofIndex readB)) defeq
      cases answer <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall) <;>
        exact ⟨hp2, pre1.trans pre2, (fun _ eq => by cases eq)⟩
  all_goals
    peel hcall as ⟨opened, openRun⟩
    obtain ⟨opened, ck1⟩ := opened
    obtain ⟨hp1, pre1, bounds⟩ := query_open_phys_frame hp
      (by
        intro x mem
        change x ∈ [_] at mem
        cases List.mem_singleton.mp mem
        exact hq) openRun
    cases opened with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨hp1, pre1, (fun _ eq => by cases eq)⟩
    | Ok value =>
      obtain ⟨locals, bodies⟩ := value
      obtain ⟨_, _, localsIn, bodiesIn⟩ := bounds locals bodies rfl
      peel hcall as ⟨body, readBody⟩
      peel hcall as ⟨answer, answerRun⟩
      obtain ⟨answer, ck2⟩ := answer
      have bodyIn := bodiesIn _ (ofIndex readBody)
      have framed := by
        first
        | exact checker_reduce_phys_frame hp1 bodyIn answerRun
        | exact checker_infer_phys_frame hp1 bodyIn answerRun
      obtain ⟨hp2, pre2, answerIn, _⟩ := framed
      have pre12 := pre1.trans pre2
      cases answer with
      | Err _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨hp2, pre12, (fun _ eq => by cases eq)⟩
      | Ok v =>
        peel hcall as ⟨levels, checkLevels⟩
        cases levels with
        | Err _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          exact ⟨hp2, pre12, (fun _ eq => by cases eq)⟩
        | Ok _ =>
          peel hcall as ⟨empty, isEmpty⟩
          split at hcall
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact ⟨hp2, pre12, (fun _ eq => by cases eq; exact answerIn _ rfl)⟩
          · peel hcall as ⟨out, bind⟩
            obtain ⟨result, ck3⟩ := out
            obtain ⟨hp3, pre3, inRange⟩ := checker_bind_phys_frame (vars := alloc.vec.Vec.deref locals) hp2
              (fun u mem => lt_of_lt_of_le (localsIn u (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using mem))
                (termLen_le_of_prefix hp1.terms.terms.store.terms.store hp2.terms.terms.store.terms.store pre2))
              (answerIn v rfl) bind
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
            exact ⟨hp3, pre12.trans pre3, (fun _ eq => by cases eq; exact inRange)⟩

section AnswerSoundness

open Layered.Nbe Layered.Session Layered.Stateful.Native Model.Native
open Metalean CategoryTheory
open Metalean.Checker.Value (punitEnv)

private theorem queryParamHandlesNodup {s : parse.Input} {handles : List U32} {names : List Model.Name}
    (aligned : List.Forall₂ (DenotesName s) handles names) (distinct : names.Nodup) : handles.Nodup := by
  induction aligned with
  | nil => exact List.nodup_nil
  | @cons a nm tail names den rest ih =>
    obtain ⟨avoid, unique⟩ := List.nodup_cons.mp distinct
    refine List.nodup_cons.mpr ⟨?_, ih unique⟩
    intro duplicate
    obtain ⟨other, mem, named⟩ := Layered.Check.forall₂_mem_left_mem rest duplicate
    exact avoid (DenotesName.functional named den ▸ mem)

private theorem queryOperandBound {s : parse.Input} {t : term.Terms} {e : U32} {tm : Model.Term}
    (store : StoreOK t.u.levels t.scope) (ext : TermArenasExtend s.t.scope t.scope)
    (denotes : DenotesTerm s e tm) : e.val < termLen t.scope := by
  have root : ∃ nd, termCell s.t.scope e.val = some nd := by
    cases denotes <;> exact ⟨_, by assumption⟩
  obtain ⟨nd, read⟩ := root
  exact termCell_some_lt store.terms.store.packed (ext.cells _ nd read)

private noncomputable def queryResolve (ev : env.Environment) (nm : Model.Name) : Option U32 := by
  classical
  exact if nm ∈ fixedSpellings then
    if h : ∃ o, nameGet ev (toStr (nm.toStringWithSep "." false)) = .ok o then h.choose else none
  else none

private theorem queryResolve_some {ev : env.Environment} {nm : Model.Name} {h : U32}
    (read : queryResolve ev nm = some h) :
    nm ∈ fixedSpellings ∧ nameGet ev (toStr (nm.toStringWithSep "." false)) = .ok (some h) := by
  classical
  unfold queryResolve at read
  split at read
  · rename_i fixed
    split at read
    · rename_i hex
      exact ⟨fixed, hex.choose_spec.trans (congrArg Result.ok read)⟩
    · cases read
  · cases read

private theorem querySpellingBytes {nm : Model.Name} (fixed : nm ∈ fixedSpellings) :
    bv (toStr (nm.toStringWithSep "." false)) = joinBytes nm := by
  have short : ∀ n ∈ fixedSpellings, (joinBytes n).length ≤ 1000 := by decide
  obtain ⟨plain, nonempty⟩ := fixed_plain nm fixed
  have bytes := plain_text_bytes plain nonempty
  have len : (nm.toStringWithSep "." false).length ≤ 1000 := by
    have eq := congrArg List.length bytes
    rw [List.length_map, String.length_toList] at eq
    rw [eq]
    exact short nm fixed
  have ascii : ∀ c ∈ (nm.toStringWithSep "." false).toList, c.toNat < 128 := fun c hc =>
    joinBytes_lt plain _ (bytes ▸ List.mem_map_of_mem (f := Char.toNat) hc)
  unfold bv
  rw [toStr_ascii (lit_fits _ len) ascii, bytes]

private theorem querySpellingDenotes {s : parse.Input} (keys : NameKeysOK s.env)
    {nm : Model.Name} (fixed : nm ∈ fixedSpellings) {h : U32}
    (read : nameGet s.env (toStr (nm.toStringWithSep "." false)) = .ok (some h)) : DenotesName s h nm := by
  obtain ⟨plain, nonempty⟩ := fixed_plain nm fixed
  exact display_denotes keys.tables plain nonempty (keys.tables.2.2.2.2.2.1 _ _ read) (querySpellingBytes fixed)

private noncomputable def queryGen (s : parse.Input) (keys : NameKeysOK s.env) : Layered.Nbe.GenContextC where
  resolve := queryResolve s.env
  domainOnly _ missing := by classical simp [queryResolve, missing]
  injective _ _ _ a b := by
    obtain ⟨fa, ra⟩ := queryResolve_some a
    obtain ⟨fb, rb⟩ := queryResolve_some b
    exact (querySpellingDenotes keys fa ra).functional (querySpellingDenotes keys fb rb)

private theorem queryTermsGrow {s : parse.Input} {t : term.Terms}
    (store : StoreOK s.t.u.levels s.t.scope) (store' : StoreOK t.u.levels t.scope)
    (ext : TermArenasExtend s.t.scope t.scope) (lev : ArenaExtends s.t.u.levels t.u.levels) :
    ArenasExtend s { s with t := t } := by
  have a := store.terms.store
  have b := store'.terms.store
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨List.prefix_refl _, List.prefix_refl _⟩,
    ext, lev, ArenaExtends.refl _, ArenaExtends.refl _⟩
  · exact arenaVals_prefix_of_extends a.packed b.packed ext.packed
  · exact arenaVals_prefix_of_extends a.extra b.extra ext.extra
  · exact arenaVals_prefix_of_extends a.level_args b.level_args ext.level_args
  · exact arenaVals_prefix_of_extends a.wide_masks b.wide_masks ext.wide_masks
  · exact arenaVals_prefix_of_extends a.nats b.nats ext.nats
  · exact arenaVals_prefix_of_extends a.strs b.strs ext.strs
  · exact arenaVals_prefix_of_extends store.terms.levelsWF store'.terms.levelsWF lev

private theorem queryResolve_eq {ev : env.Environment} {nm : Model.Name} (fixed : nm ∈ fixedSpellings)
    {o : Option U32} (read : nameGet ev (toStr (nm.toStringWithSep "." false)) = .ok o) :
    queryResolve ev nm = o := by
  classical
  unfold queryResolve
  simp only [fixed, ↓reduceIte]
  split
  · rename_i hex
    exact Result.ok_injective (hex.choose_spec.symm.trans read)
  · rename_i missing
    exact (missing ⟨o, read⟩).elim

private theorem queryGen_known {s : parse.Input} (keys : NameKeysOK s.env)
    {W : Layered.Nbe.World} (known : KnownResolutions s.env synthetic.Context.LIVE W.known) :
    Layered.Nbe.GenKnownMatch W (queryGen s keys) := by
  have atSlot (i : Nat) (nm : Model.Name) (v : Option U32)
      (fixed : nm ∈ fixedSpellings)
      (ht : (knownTexts.map toStr)[i]? = some (toStr (nm.toStringWithSep "." false)))
      (hv : (knownOptions W.known)[i]? = some v) : v = (queryGen s keys).resolve nm := by
    have read := known i _ _ ht hv
    rw [resolve_live_get _ _ _ (by simp [synthetic.Context.LIVE])] at read
    obtain ⟨o, ho, read⟩ := bind_eq_ok read
    cases Result.ok_injective read
    exact (queryResolve_eq fixed ho).symm
  exact ⟨atSlot 0 _ _ (by decide) rfl rfl, atSlot 1 _ _ (by decide) rfl rfl,
    atSlot 2 _ _ (by decide) rfl rfl, atSlot 3 _ _ (by decide) rfl rfl,
    atSlot 4 _ _ (by decide) rfl rfl, atSlot 5 _ _ (by decide) rfl rfl,
    atSlot 6 _ _ (by decide) rfl rfl, atSlot 7 _ _ (by decide) rfl rfl,
    atSlot 8 _ _ (by decide) rfl rfl, atSlot 9 _ _ (by decide) rfl rfl,
    atSlot 10 _ _ (by decide) rfl rfl, atSlot 11 _ _ (by decide) rfl rfl,
    atSlot 12 _ _ (by decide) rfl rfl, atSlot 13 _ _ (by decide) rfl rfl⟩

private theorem querySafeRowInCone {s : parse.Input} {k : Model.K} {g : RepGhost} {en : nbe.Engine}
    (rows : RepRows s k g) (envEq : en.env = s.env) {h : U32} {d : Layered.Nbe.DeclInfo}
    (present : (engineWorld en).decl h = some d) (safe : d.Safe) :
    ∃ r ∈ Model.logical k.entries, queryDecodeName s h = some r.name := by
  have table : EnvRows en.env g.rows := envEq.symm ▸ rows.envRows
  obtain ⟨raw, hit, rfl⟩ := engineWorld_decl_some table present
  obtain ⟨r, mem, den⟩ := rows.sound h raw hit
  have hs : r.unsafeFlag = false ∧ r.partialFlag = false :=
    ⟨den.unsafeEq.symm.trans safe.1, den.partialEq.symm.trans safe.2⟩
  exact ⟨r, List.mem_filter.mpr ⟨mem, by simp only [hs.1, hs.2, Bool.not_false, Bool.and_self]⟩,
    queryDecodeName_of (rows.envRows.names h raw hit ▸ den.name)⟩

private theorem queryHeadMem {P : Model.Pred} {sp : Model.Name} {e : Metalean.Expr P.ζ 0 0}
    (head : P.ρ.head sp List.nil = some e) : sp ∈ P.rows.map (·.name) := by
  apply (P.denotes.dom sp).mp
  cases h : P.ρ.coord sp with
  | none => simp [Model.Roles.head, h] at head
  | some _ => exact ⟨_, rfl⟩

private theorem querySpellingLookup {s : parse.Input} (keys : NameKeysOK s.env)
    {nm : Model.Name} (fixed : nm ∈ fixedSpellings) {h : U32} (den : DenotesName s h nm) :
    nameGet s.env (toStr (nm.toStringWithSep "." false)) = .ok (some h) := by
  obtain ⟨plain, nonempty⟩ := fixed_plain nm fixed
  obtain ⟨q, cell, bytes⟩ := denotes_display keys.tables den plain nonempty
  have text : q = toStr (nm.toStringWithSep "." false) := by
    apply Slice.ext
    exact List.map_injective_iff.mpr (fun a b hab => UScalar.eq_of_val_eq hab) (bytes.trans (querySpellingBytes fixed).symm)
  exact text ▸ keys.spelling nm fixed h q den cell

private theorem querySafeSpelling {s : parse.Input} {k : Model.K} {g : RepGhost} {en : nbe.Engine}
    (keys : NameKeysOK s.env) (rows : RepRows s k g) (envEq : en.env = s.env)
    {nm : Model.Name} (fixed : nm ∈ fixedSpellings) (mem : nm ∈ (Model.logical k.entries).map (·.name)) :
    ∃ h d, (queryGen s keys).resolve nm = some h ∧ (engineWorld en).decl h = some d ∧ d.Safe ∧
      keepOfCone (Model.logical k.entries) (queryDecodeName s) h = true := by
  have table : EnvRows en.env g.rows := envEq.symm ▸ rows.envRows
  obtain ⟨r, inCone, rfl⟩ := List.mem_map.mp mem
  obtain ⟨all, safe⟩ := List.mem_filter.mp inCone
  obtain ⟨h, raw, hit, den⟩ := rows.complete r all
  have named : DenotesName s h r.name := rows.envRows.names h raw hit ▸ den.name
  have hs : r.unsafeFlag = false ∧ r.partialFlag = false := by
    simpa only [Bool.and_eq_true, Bool.not_eq_true'] using safe
  refine ⟨h, declInfo raw, queryResolve_eq fixed (querySpellingLookup keys fixed named), ?_,
    ⟨den.unsafeEq.trans hs.1, den.partialEq.trans hs.2⟩, keepOfCone_eq_true_iff.mpr ⟨r, inCone, queryDecodeName_of named⟩⟩
  rw [engineWorld_decl_rows table, hit]
  rfl

private theorem queryReservedSound {s : parse.Input} {en : nbe.Engine} {rows : U32 → Option env.Decl}
    (ctx : en.context = synthetic.Context.LIVE) (envEq : en.env = s.env)
    (envOK : EnvOK en.t en.env en.context rows) {sp : Model.Name}
    (reserved : toStr (sp.toStringWithSep "." false) ∈ reservedTexts)
    {h : U32} {d : Layered.Nbe.DeclInfo}
    (resolved : queryResolve s.env sp = some h) (declared : (engineWorld en).decl h = some d) : d.Safe := by
  obtain ⟨_, lookup⟩ := queryResolve_some resolved
  obtain ⟨raw, present, rfl⟩ := engineWorld_decl_some envOK.table declared
  have named := envOK.reservedNamed _ h reserved (by
    rw [ctx, envEq, resolve_live_get _ _ _ (by simp [synthetic.Context.LIVE]), lookup]
    simp only [bind_ok])
  exact envOK.reservedSafe h raw _ present named reserved

private theorem queryDecodeName_denotes {s : parse.Input} {h : U32} {nm : Model.Name}
    (read : queryDecodeName s h = some nm) : DenotesName s h nm := by
  classical
  unfold queryDecodeName at read
  split at read
  · rename_i hex
    cases Option.some.inj read
    exact Classical.choose_spec hex
  · cases read

private theorem queryRowCoupled {s : parse.Input} {en : nbe.Engine} (ht : en.t = s.t)
    {raw : env.Decl} {r : Model.Row} (den : DenotesRow s raw r) :
    PhysRowCoupled (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en))
      (queryDecodeName s) (declInfo raw) r := by
  have kind := den.kind
  have params := den.params.imp fun _ _ h => queryDecodeName_of h
  have ty := queryTermTree ht den.type
  have hu := den.unsafeEq
  have hp := den.partialEq
  cases rawKind : raw.kind <;> cases modelKind : r.kind <;>
    rw [rawKind, modelKind] at kind <;> simp only [DenotesKind] at kind <;> try contradiction
  all_goals
    refine ⟨params, ty, hu, hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      try (simp [declInfo, rawKind, modelKind]; done)
  case Definition.definition.refine_3 =>
    intro v h eq
    simp only [declInfo, rawKind] at eq
    cases eq
    exact ⟨_, _, modelKind, queryTermTree ht kind.1⟩
  case Definition.definition.refine_4 =>
    intro v h eq
    rw [modelKind] at eq
    cases eq
    exact ⟨_, _, rawKind, queryTermTree ht kind.1⟩
  case Inductive.former.refine_5 =>
    intro np ni ctors rec refl nst as_ res idx eq
    simp only [declInfo, rawKind] at eq
    cases eq
    obtain ⟨hNp, hNi, hCs, hRec, hRefl, hNst, hAs, hRes, hIdx⟩ := kind
    refine ⟨_, _, _, _, ?_, hCs.imp (fun _ _ h => queryDecodeName_of h),
      hAs.imp (fun _ _ h => queryDecodeName_of h), queryLevelTree ht hRes, queryLevelTree ht hIdx⟩
    simpa only [hNp, hNi, hRec, hRefl, hNst] using modelKind
  case Constructor.ctor.refine_6 =>
    intro ind np nf eq
    simp only [declInfo, rawKind] at eq
    cases eq
    exact ⟨_, by simpa only [kind.2.1, kind.2.2] using modelKind, queryDecodeName_of kind.1⟩
  case Constructor.ctor.refine_7 =>
    intro ind np nf eq
    rw [modelKind] at eq
    cases eq
    exact ⟨_, _, _, rawKind, queryDecodeName_of kind.1, kind.2⟩
  case Recursor.recursor.refine_8 =>
    intro np ni nm nmin rules k ind eq
    simp only [declInfo, rawKind] at eq
    cases eq
    obtain ⟨hNp, hNi, hNm, hNmin, hRules, hK, hInd⟩ := kind
    refine ⟨_, _, ?_, queryDecodeName_of hInd, hRules.imp fun _ _ h =>
      ⟨queryDecodeName_of h.1, h.2.1, queryTermTree ht h.2.2⟩⟩
    simpa only [hNp, hNi, hNm, hNmin, hK] using modelKind
  case Quot.quotient.refine_9 =>
    intro str eq
    simp only [declInfo, rawKind] at eq
    cases eq
    refine ⟨_, _, _, modelKind, ?_⟩
    unfold quotKindOfStr? at kind
    split at kind <;> cases kind <;> simp

private theorem queryConeRow {s : parse.Input} {k : Model.K} {g : RepGhost} {en : nbe.Engine}
    (keys : NameKeysOK s.env) (rows : RepRows s k g) (envEq : en.env = s.env)
    (grow : ArenasExtend s { s with t := en.t }) {h : U32} {r : Model.Row}
    (mem : r ∈ Model.logical k.entries) (dec : queryDecodeName s h = some r.name) :
    ∃ d, (engineWorld en).decl h = some d ∧ PhysRowCoupled (nodesOfWorld (engineWorld en))
      (srcLevelsOfWorld (engineWorld en)) (queryDecodeName s) d r := by
  have table : EnvRows en.env g.rows := envEq.symm ▸ rows.envRows
  obtain ⟨j, raw, present, denotes⟩ := rows.complete r (List.mem_filter.mp mem).1
  have denJ : DenotesName s j r.name := rows.envRows.names j raw present ▸ denotes.name
  have same := DenotesName.inj keys denJ (queryDecodeName_denotes dec)
  subst j
  refine ⟨declInfo raw, ?_, ?_⟩
  · rw [engineWorld_decl_rows table, present]
    rfl
  · exact queryRowCoupled (s := { s with t := en.t }) (en := en) rfl (denotes.mono grow)

private theorem queryRawNoFree {N : Nat → Option expr_ast.Node} {e : U32} {raw : RawTerm}
    (den : RawTermDenotes N e raw) (closed : ∀ i, ¬ CTermFrees (fun u => N u.val) e i) :
    Layered.Nbe.NoFree (fun u => N u.val) e := by
  induction den with
  | bound cell => exact .bound cell
  | free cell => exact (closed _ (.free cell)).elim
  | sort cell => exact .sort cell
  | const cell => exact .const cell
  | app cell _ _ ihF ihA =>
    exact .app cell (ihF fun i h => closed i (.appL cell h)) (ihA fun i h => closed i (.appR cell h))
  | lam cell _ _ ihD ihB =>
    exact .lam cell (ihD fun i h => closed i (.lamDom cell h)) (ihB fun i h => closed i (.lamBody cell h))
  | pi cell _ _ ihD ihB =>
    exact .pi cell (ihD fun i h => closed i (.piDom cell h)) (ihB fun i h => closed i (.piBody cell h))
  | letE cell _ _ _ ihT ihV ihB =>
    exact .letE cell (ihT fun i h => closed i (.letTy cell h)) (ihV fun i h => closed i (.letVal cell h))
      (ihB fun i h => closed i (.letBody cell h))
  | proj cell _ ih => exact .proj cell (ih fun i h => closed i (.projRecv cell h))
  | natLit cell => exact .nat cell
  | strLit cell => exact .str cell

private theorem queryClosed_noFree {t : term.Terms} {e : U32} (closed : TermClosed t e) :
    Layered.Nbe.NoFree (fun u => termCell t.scope u.val) e := by
  obtain ⟨raw, den, bound⟩ := closed
  exact queryRawNoFree den ((freeBound_zero_iff_noFrees (fun _ => rfl) den).mp bound)

private theorem queryRowsNoFree {en : nbe.Engine} {rows : U32 → Option env.Decl}
    (hEnv : EnvOK en.t en.env en.context rows) {h : U32} {d : Layered.Nbe.DeclInfo}
    (hit : (engineWorld en).decl h = some d) :
    Layered.Nbe.NoFree (engineWorld en).node d.ty ∧
      (∀ val hints, d.kind = .Definition val hints → Layered.Nbe.NoFree (engineWorld en).node val) ∧
      (∀ np ni nm nmin rules k ind r', d.kind = .Recursor np ni nm nmin rules k ind →
        r' ∈ rules.val → Layered.Nbe.NoFree (engineWorld en).node r'.rhs) := by
  obtain ⟨raw, hraw, rfl⟩ := engineWorld_decl_some hEnv.table hit
  exact ⟨queryClosed_noFree (hEnv.tyClosed h raw hraw),
    fun v hs hk => queryClosed_noFree (hEnv.valueClosed h raw v hs hraw hk),
    fun np ni nm nmin rules k ind r hk hr =>
      queryClosed_noFree (hEnv.rhsClosed h raw np ni nm nmin rules k ind r hraw hk hr)⟩

private theorem queryLevelsAgree {en : nbe.Engine} {l : U32} {u : Layered.Nbe.Lvl}
    (read : (engineWorld en).level l = some u) : Layered.Nbe.RawUnivEval (srcLevelsOfWorld (engineWorld en)) l u := by
  have cell {p : U32} {raw : level_ast.Univ} (hit : arenaCell en.t.u.levels p.val = some raw) :
      srcLevelsOfWorld (engineWorld en) p.val = some raw := (srcLevelsOfWorld_u32 _ _).trans hit
  have eval := engineWorld_level.mp read
  clear read
  induction eval with
  | zero h => exact .zero (cell h)
  | param h => exact .param (cell h)
  | succ h _ ih => exact .succ (cell h) ih
  | max h _ _ ih1 ih2 => exact .max (cell h) ih1 ih2
  | imax h _ _ ih1 ih2 => exact .imax (cell h) ih1 ih2

private theorem queryLevelParams {ps : List Lean.Name} {u : Model.ULevel} {lv : Level ps.length}
    (read : Model.ULevel.Denotes ps u lv) : u.ParamsIn ps := by
  induction read with
  | zero => trivial
  | param i => exact List.getElem_mem i.isLt
  | succ _ ih => exact ih
  | max _ _ ih1 ih2 | imax _ _ ih1 ih2 => exact ⟨ih1, ih2⟩

private theorem queryReadLevels {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {R : HeadRuleSet ζ}
    {ρ : Model.Roles E pre} {ps : List Lean.Name} {hnd : ps.Nodup} {n m : Nat}
    {Ξ : Leap.EndStatement.LocalTele ζ ps.length n m} {φ : Nat → Option (Var n)}
    {t : Model.Term} {e : Expr ζ ps.length n} (read : Model.Reads E R ρ ps hnd Ξ φ t e) : t.LevelsIn ps := by
  induction read with
  | bound _ | free _ | natLit _ | strLit _ => trivial
  | sort hl => exact queryLevelParams hl
  | const hls hhead =>
    clear hhead
    intro l mem
    induction hls with
    | nil => cases mem
    | cons h _ ih =>
      rcases List.mem_cons.mp mem with rfl | mem
      · exact queryLevelParams h
      · exact ih mem
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | letE _ _ _ ih1 ih2 ih3 => exact ⟨ih1, ih2, ih3⟩
  | proj _ _ _ _ _ _ _ _ _ ih => exact ih

private theorem queryRowLevels {P : Model.Pred} {r : Model.Row} (row : r ∈ P.rows) :
    r.type.LevelsIn r.params ∧
      (∀ v hs, r.kind = .definition v hs → v.LevelsIn r.params) ∧
      (∀ np ni nm nmin rules k ind, r.kind = .recursor np ni nm nmin rules k ind →
        ∀ rl ∈ rules, rl.rhs.LevelsIn r.params) := by
  obtain ⟨_, _, _, _, _, ty, _, _, _, defn, _, _, recur, _⟩ := P.denotes.reads r row
  refine ⟨queryReadLevels ty, ?_, ?_⟩
  · intro v hs kind
    obtain ⟨hu, hp⟩ := P.denotes.safe r row
    obtain ⟨_, read, _⟩ := defn v hs kind hu hp
    exact queryReadLevels read
  · intro np ni nm nmin rules k ind kind rule mem
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, reads⟩ := recur np ni nm nmin rules k ind kind
    obtain ⟨_, _, _, _, read, _⟩ := reads rule mem
    exact queryReadLevels read

private theorem queryNatBelow {s : parse.Input} {e : U32} {t : Model.Term}
    (den : DenotesTerm s e t) (nat : TermHasNatTree t) :
    ∃ leaf k, NodeBelow (termCell s.t.scope) e leaf ∧ termCell s.t.scope leaf.val = some (.Nat k) := by
  induction den with
  | natLit cell => exact ⟨_, _, .root, cell⟩
  | bound _ | free _ | sort _ _ | const _ _ _ | strLit _ => exact nat.elim
  | app cell _ _ ih1 ih2 | lam cell _ _ ih1 ih2 | pi cell _ _ ih1 ih2 =>
    rcases nat with h | h
    · obtain ⟨leaf, k, below, atLeaf⟩ := ih1 h
      exact ⟨leaf, k, below.lift cell (by simp [nodeChildren]), atLeaf⟩
    · obtain ⟨leaf, k, below, atLeaf⟩ := ih2 h
      exact ⟨leaf, k, below.lift cell (by simp [nodeChildren]), atLeaf⟩
  | letE cell _ _ _ ih1 ih2 ih3 =>
    rcases nat with h | h | h
    · obtain ⟨leaf, k, below, atLeaf⟩ := ih1 h
      exact ⟨leaf, k, below.lift cell (by simp [nodeChildren]), atLeaf⟩
    · obtain ⟨leaf, k, below, atLeaf⟩ := ih2 h
      exact ⟨leaf, k, below.lift cell (by simp [nodeChildren]), atLeaf⟩
    · obtain ⟨leaf, k, below, atLeaf⟩ := ih3 h
      exact ⟨leaf, k, below.lift cell (by simp [nodeChildren]), atLeaf⟩
  | proj cell _ _ ih =>
    obtain ⟨leaf, k, below, atLeaf⟩ := ih nat
    exact ⟨leaf, k, below.lift cell (by simp [nodeChildren]), atLeaf⟩

private theorem queryRowNatSpelled {s : parse.Input} {rows : U32 → Option env.Decl}
    {h : U32} {raw : env.Decl} {r : Model.Row}
    (table : EnvRows s.env rows) (closed : DeclsClosed s.t s.env)
    (present : rows h = some raw) (den : DenotesRow s raw r) (hasNat : RowHasNatTree r)
    {sp : Model.Name} (member : sp ∈ natLitNames) : Spelled s.env sp := by
  have support {e : U32} {t : Model.Term} (root : e ∈ declRoots raw)
      (td : DenotesTerm s e t) (nat : TermHasNatTree t) : Spelled s.env sp := by
    obtain ⟨leaf, k, below, hit⟩ := queryNatBelow td nat
    exact closed.nat h raw ((table.map h).trans (congrArg Result.ok present)) e root leaf k below hit sp member
  rcases hasNat with ty | kind
  · exact support (by simp [declRoots]) den.type ty
  · have kindDen := den.kind
    generalize hk : raw.kind = tag at kindDen
    cases tag <;> cases modelKind : r.kind <;>
      simp only [DenotesKind, modelKind] at kindDen kind <;> try contradiction
    case Definition.definition =>
      exact support (by simp [declRoots, hk]) kindDen.1 kind
    case Recursor.recursor =>
      obtain ⟨rule, mem, hasNat⟩ := kind
      have rules := kindDen.2.2.2.2.1
      obtain ⟨rawRule, rawMember, ruleDen⟩ := HostBridge.forall₂_mem_right rules mem
      exact support (by
        simp only [declRoots, hk, List.mem_cons, List.mem_map]
        exact .inr ⟨rawRule, rawMember, rfl⟩) ruleDen.2.2 hasNat

private theorem queryWorldCoupled {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred}
    (keys : NameKeysOK s.env) (rows : RepRows s k g)
    (envEq : en.env = s.env) (ctx : en.context = synthetic.Context.LIVE)
    (envOK : EnvOK en.t en.env en.context g.rows)
    (closed : DeclsClosed en.t s.env)
    (known : KnownResolutions s.env synthetic.Context.LIVE (engineWorld en).known)
    (grow : ArenasExtend s { s with t := en.t })
    (pred : P.rows = Model.logical k.entries) :
    PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries) := by
  let W := engineWorld en
  let C := Model.logical k.entries
  let gen := queryGen s keys
  have knownEq : Layered.Nbe.GenKnownMatch W gen := queryGen_known keys known
  have spells {sp : Model.Name} {h : U32} (hr : gen.resolve sp = some h) : queryDecodeName s h = some sp := by
    obtain ⟨fixed, lookup⟩ := queryResolve_some hr
    exact queryDecodeName_of (querySpellingDenotes keys fixed lookup)
  have coneName {sp : Model.Name} {h : U32} {d : Layered.Nbe.DeclInfo}
      (hr : gen.resolve sp = some h) (hd : W.decl h = some d) (safe : d.Safe) :
      ∃ r ∈ C, r.name = sp := by
    obtain ⟨r, mem, dec⟩ := querySafeRowInCone rows envEq hd safe
    exact ⟨r, mem, Option.some.inj (dec.symm.trans (spells hr))⟩
  have headMem {sp : Model.Name} {e : Expr P.ζ 0 0}
      (read : P.ρ.head sp List.nil = some e) : sp ∈ C.map (·.name) := by
    rw [show C = Model.logical k.entries from rfl, ← pred]
    exact queryHeadMem read
  have resolved {sp : Model.Name} (fixed : sp ∈ fixedSpellings) (mem : sp ∈ C.map (·.name)) :
      ∃ h d, gen.resolve sp = some h ∧ W.decl h = some d ∧ d.Safe := by
    obtain ⟨h, d, hr, hd, safe, _⟩ := querySafeSpelling (en := en) keys rows envEq fixed mem
    exact ⟨h, d, hr, hd, safe⟩
  have reserved {sp : Model.Name} {h : U32} {d : Layered.Nbe.DeclInfo}
      (res : toStr (sp.toStringWithSep "." false) ∈ reservedTexts)
      (hr : gen.resolve sp = some h) (hd : W.decl h = some d) : d.Safe :=
    queryReservedSound ctx envEq envOK res hr hd
  refine
    { decodeInj := fun a b nm ha hb =>
        DenotesName.inj keys (queryDecodeName_denotes ha) (queryDecodeName_denotes hb)
      coneSafe := fun r mem => P.denotes.safe r (pred.symm ▸ mem)
      coneRow := fun h r mem dec => queryConeRow keys rows envEq grow mem dec
      coneNoFree := fun _ _ _ _ _ hit => queryRowsNoFree envOK hit
      knownMatch := knownEq
      spellingsDecode := fun _ _ _ hr => spells hr
      spellingsInCone := fun _ _ _ _ hr hd safe => coneName hr hd safe
      levelsAgree := fun _ _ => queryLevelsAgree
      knownReservedSafe := ?_
      natCtorsResolved := ?_
      boolCtorsResolved := ?_
      coneLevelsScoped := fun r mem => queryRowLevels (P := P) (pred.symm ▸ mem)
      natLitInCone := ?_
      strLitInCone := ?_ }
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact fun _ _ hk hd => reserved (sp := `Nat) (by change toStr "Nat" ∈ reservedTexts; simp [reservedTexts]) (knownEq.nat.symm.trans hk) hd
    · exact fun _ _ hk hd => reserved (sp := `Nat.zero) (by change toStr "Nat.zero" ∈ reservedTexts; simp [reservedTexts]) (knownEq.nat_zero.symm.trans hk) hd
    · exact fun _ _ hk hd => reserved (sp := `Nat.succ) (by change toStr "Nat.succ" ∈ reservedTexts; simp [reservedTexts]) (knownEq.nat_succ.symm.trans hk) hd
    · exact fun _ _ hk hd => reserved (sp := `Bool.true) (by change toStr "Bool.true" ∈ reservedTexts; simp [reservedTexts]) (knownEq.bool_true.symm.trans hk) hd
    · exact fun _ _ hk hd => reserved (sp := `Bool.false) (by change toStr "Bool.false" ∈ reservedTexts; simp [reservedTexts]) (knownEq.bool_false.symm.trans hk) hd
  · intro _ _ hr hd safe
    obtain ⟨r, mem, spelling⟩ := coneName hr hd safe
    have inPred : `Nat ∈ P.rows.map (·.name) := pred.symm ▸ List.mem_map.mpr ⟨r, mem, spelling⟩
    obtain ⟨_, _, _, _, zero, succ, _, _⟩ := P.denotes.reserved.nat inPred
    exact ⟨resolved (by decide) (headMem zero), resolved (by decide) (headMem succ)⟩
  · intro _ _ hr hd safe
    obtain ⟨r, mem, spelling⟩ := coneName hr hd safe
    have inPred : `Bool ∈ P.rows.map (·.name) := pred.symm ▸ List.mem_map.mpr ⟨r, mem, spelling⟩
    obtain ⟨_, _, _, _, tru, fals, _, _⟩ := P.denotes.reserved.bool inPred
    exact ⟨resolved (by decide) (headMem tru), resolved (by decide) (headMem fals)⟩
  · rintro ⟨r, mem, nat⟩ sp member
    have rows := RepRows.of_arenasExtend grow rows.envRows rows
    obtain ⟨h, raw, present, den⟩ := rows.complete r (List.mem_filter.mp mem).1
    obtain ⟨i, lit, lookup, named, installed⟩ := queryRowNatSpelled rows.envRows closed present den nat member
    have fixed : sp ∈ fixedSpellings := by
      simp only [natLitNames, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> decide
    have res : toStr (sp.toStringWithSep "." false) ∈ reservedTexts := by
      simp only [natLitNames, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · change toStr "Nat" ∈ reservedTexts
        simp [reservedTexts]
      · change toStr "Nat.zero" ∈ reservedTexts
        simp [reservedTexts]
      · change toStr "Nat.succ" ∈ reservedTexts
        simp [reservedTexts]
    have hr : gen.resolve sp = some i := queryResolve_eq fixed lookup
    have row : g.rows i = some lit := Result.ok_injective ((rows.envRows.map i).symm.trans installed)
    have hd : W.decl i = some (declInfo lit) := by
      rw [engineWorld_decl_rows envOK.table, row]
      rfl
    have safe := reserved res hr hd
    obtain ⟨r', mem', dec⟩ := querySafeRowInCone rows envEq hd safe
    exact ⟨i, declInfo lit, hr, hd, safe, keepOfCone_eq_true_iff.mpr ⟨r', mem', dec⟩⟩

  · rintro text ⟨r, mem, contains⟩ sp head
    have coord := row_stringCoord (P := P) (pred.symm ▸ mem) contains sp head
    have inCone : sp ∈ C.map (·.name) := by
      simpa only [C, ← pred] using (P.denotes.dom sp).mp coord
    have fixed : sp ∈ fixedSpellings := by
      have support := stringLiteralHeads_mem_strLit head
      simp only [List.mem_cons, List.not_mem_nil, or_false] at support
      rcases support with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact querySafeSpelling (en := en) keys rows envEq fixed inCone

private theorem queryPassCoupled {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {kn : nbe.Known} {t : term.Terms} {st : nbe.Store} {en : nbe.Engine} {P : Model.Pred}
    (hrep : Rep s k g ctr) (hkn : nbe.Known.new s.env synthetic.Context.LIVE = Result.ok kn)
    (initial : QueryState g.rows s.env kn t st)
    (toPass : TermArenasExtend s.t.scope t.scope ∧ ArenaExtends s.t.u.levels t.u.levels)
    (envEq : en.env = s.env) (ctx : en.context = synthetic.Context.LIVE) (known : en.known = kn)
    (store : StoreOK en.t.u.levels en.t.scope)
    (nodes : TermArenasExtend t.scope en.t.scope) (levels : ArenaExtends t.u.levels en.t.u.levels)
    (pred : P.rows = Model.logical k.entries) :
    let keys := hrep.2.2.1.core.keys
    ArenasExtend s { s with t := en.t } ∧
      EnvOK en.t en.env en.context g.rows ∧
      PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries) := by
  let keys := hrep.2.2.1.core.keys
  have envOK : EnvOK en.t en.env en.context g.rows := by
    rw [envEq, ctx]
    exact initial.env.grow nodes initial.store.terms.levelsWF store.terms.levelsWF levels
  have resolve : KnownResolutions s.env synthetic.Context.LIVE (engineWorld en).known := by
    change KnownResolutions s.env synthetic.Context.LIVE en.known
    rw [known]
    exact knownResolutions_of_live_known hkn
  have ext := queryTermsGrow hrep.2.2.1.core.terms.store store (toPass.1.trans nodes) (toPass.2.trans levels)
  exact ⟨ext, envOK, queryWorldCoupled keys hrep.2.2.2.1 envEq ctx envOK
    (initial.closed.grow initial.env nodes) resolve ext pred⟩

private theorem queryAgreement_unmask {W : Layered.Nbe.World} {g : Layered.Nbe.GenContextC}
    {L : Layered.Nbe.LogicalWorld} {K : U32 → Prop} {keep : U32 → Bool}
    (agree : Layered.Nbe.WorldAgreesC (restrictWorld W keep) g K L)
    (safeKept : ∀ n d, W.decl n = some d → d.Safe → keep n = true)
    (keptResolves : ∀ n, keep n = true → ∃ occ, L.B.resolve n = some occ) :
    Layered.Nbe.WorldAgreesC W g K L := by

  let Wm := restrictWorld W keep
  have knownMatch : Layered.Nbe.GenKnownMatch W g := by
    rcases agree.knownMatch with ⟨a, b, c, d, e, f, h, i, j, k, l, m, n, o⟩
    exact ⟨a, b, c, d, e, f, h, i, j, k, l, m, n, o⟩
  have keptRead {n : U32} {d : Layered.Nbe.DeclInfo} (read : W.decl n = some d)
      (safe : d.Safe) : Wm.decl n = some d := by
    simp [Wm, restrictWorld, safeKept n d read safe, read]
  have readUnmasked {n : U32} {d : Layered.Nbe.DeclInfo} (read : Wm.decl n = some d) :
      W.decl n = some d := by
    simpa [Wm, restrictWorld, show keep n = true from by
      cases h : keep n <;> simp [Wm, restrictWorld, h] at read ⊢] using read
  have resolvedDecl {n : U32} {d : Layered.Nbe.DeclInfo} {occ : Leap.EndStatement.Occurrence}
      (read : W.decl n = some d) (res : L.B.resolve n = some occ) : Wm.decl n = some d := by
    obtain ⟨d', named, _⟩ := agree.resolveSafe n occ res
    rw [readUnmasked named] at read
    cases Option.some.inj read
    exact named
  have nativeResult {op : native.Op} {x y : Nat} {r : Layered.Nbe.CVal}
      (returned : Layered.Nbe.NativeResult W op x y r) : Layered.Nbe.NativeResult Wm op x y r := by
    have boolResult {k : Option U32}
        (h : ∃ b, W.ReservedSafe k b ∧ W.Named b List.nil r) :
        ∃ b, Wm.ReservedSafe k b ∧ Wm.Named b List.nil r := by
      obtain ⟨b, ⟨resolved, d, read, safe⟩, c, fits, result⟩ := h
      have η : Wm.cls b = W.cls b := by
        unfold Layered.Nbe.World.cls
        rw [keptRead read safe, read]
      exact ⟨b, ⟨resolved, d, keptRead read safe, safe⟩, c,
        by simpa only [Layered.Nbe.World.ClassFits, η] using fits, result⟩
    cases op <;> simp only [Layered.Nbe.NativeResult] at returned ⊢
    all_goals first
      | exact returned
      | (split at returned <;> rename_i condition <;>
          simpa only [condition, Bool.false_eq_true, ↓reduceIte, show Wm.known = W.known from rfl]
            using boolResult returned)
  refine
    { declSound := fun n d occ read res => agree.declSound n d occ (resolvedDecl read res) res
      resolveSafe := fun n occ res => by
        obtain ⟨d, read, safe⟩ := agree.resolveSafe n occ res
        exact ⟨d, readUnmasked read, safe⟩
      resolvesSafeFoot := fun n d _ read safe => keptResolves n (safeKept n d read safe)
      spellingsAgree := ?_
      knownMatch := knownMatch
      nodesAgree := agree.nodesAgree
      nodesAgreeInv := agree.nodesAgreeInv
      ctorCoordKind := fun n d occ {_} η s c read res coord =>
        agree.ctorCoordKind n d occ η s c (resolvedDecl read res) res coord
      srcLevelsAgree := agree.srcLevelsAgree
      levelsAgree := agree.levelsAgree
      reservedBuiltins := ⟨fun n d hr hd hs => agree.reservedBuiltins.1 n d hr (keptRead hd hs) hs,
        fun n d hr hd hs => agree.reservedBuiltins.2.1 n d hr (keptRead hd hs) hs,
        fun n d hr hd hs => agree.reservedBuiltins.2.2.1 n d hr (keptRead hd hs) hs,
        fun n d hr hd hs => agree.reservedBuiltins.2.2.2 n d hr (keptRead hd hs) hs⟩
      nativeSound := ?_
      propProjMotiveOK := agree.propProjMotiveOK }
  · intro sp fixed
    have h := agree.spellingsAgree sp fixed
    cases hr : g.resolve sp with
    | none => simpa only [hr] using h
    | some n =>
      cases hd : W.decl n with
      | none => simpa [hr, restrictWorld, hd] using h
      | some d =>
        by_cases safe : d.Safe
        · have hm : (restrictWorld W keep).decl n = some d := keptRead hd safe
          simpa only [hr, hd, hm] using h
        · cases hk : keep n
          · simpa [hr, hd, restrictWorld, hk, show ¬ (d.unsafe_ = false ∧ d.partial_ = false) from safe] using h
          · simpa [hr, hd, restrictWorld, hk] using h
  · intro n op x y r occ rc cls nop auth result res coord
    obtain ⟨d, read, _⟩ := agree.resolveSafe n occ res
    have clEq : (restrictWorld W keep).cls n = W.cls n := by
      unfold Layered.Nbe.World.cls
      rw [read, readUnmasked read]
    exact agree.nativeSound n op x y r occ rc (by simpa only [Layered.Nbe.World.ClassIs, clEq] using cls)
      nop auth (nativeResult result) res coord

private theorem queryAgree {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred} {ps : List U32} {nd : ps.Nodup}
    (phys : RepRows s k g) (envEq : en.env = s.env) {gen : Layered.Nbe.GenContextC}
    (coupled : PhysWorldCoupled (engineWorld en) gen (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k)
    (nativeVerified : ConeNativeVerified P .id (engineWorld en) gen (queryDecodeName s)
      (Model.logical k.entries) coupled) :
    Layered.Nbe.WorldAgreesC (engineWorld en) gen (fun _ => True)
      (predLogicalWorld P .id (engineWorld en) gen (queryDecodeName s) (Model.logical k.entries)
        coupled.decodeInj ps nd false false) := by
  apply queryAgreement_unmask (query_worldAgreesC_of_pred pred coupled (Model.rowRefsClosed_of_pred P pred inv.rows)
    nativeVerified)
  · intro h d hit safe
    exact keepOfCone_eq_true_iff.mpr (querySafeRowInCone phys envEq hit safe)
  · intro h kept
    refine ⟨handleOcc h, ?_⟩
    change (if keepOfCone (Model.logical k.entries) (queryDecodeName s) h = true
      then some (handleOcc h) else none) = some (handleOcc h)
    simp only [kept, ↓reduceIte]

private theorem queryHosts {k : Model.K} {P : Model.Pred}
    (pred : P.rows = Model.logical k.entries) : Model.Hosts P .id (Model.logical k.entries) := by
  intro r mem
  rw [Model.Row.rename_id, pred]
  exact mem

private theorem queryCoordInCone {k : Model.K} {P : Model.Pred}
    (pred : P.rows = Model.logical k.entries) {nm : Model.Name}
    (coord : ∃ rc, P.ρ.coord nm = some rc) : ∃ r ∈ Model.logical k.entries, r.name = nm :=
  List.mem_map.mp (pred ▸ (P.denotes.dom nm).mp coord)

private theorem queryReadsMentions {k : Model.K} {P : Model.Pred}
    (pred : P.rows = Model.logical k.entries) {ps : List Model.Name} {nd : ps.Nodup}
    {n m : Nat} {Ξ : LocalTele P.ζ ps.length n m} {t : Model.Term} {x : Expr P.ζ ps.length n}
    (read : Model.Reads P.E .all P.ρ ps nd Ξ (fun _ => none) t x) :
    ∀ nm ∈ t.mentions, ∃ r ∈ Model.logical k.entries, r.name = nm :=
  fun nm mem => queryCoordInCone pred (Model.reads_mentions_in_dom read nm mem)

private theorem queryRowReserved {k : Model.K} (inv : Model.Inv k) {r : Model.Row}
    (mem : r ∈ Model.logical k.entries) : ∃ rows, Model.ReservedOK rows r := by
  obtain ⟨entry, entryMem, rowMem⟩ := List.mem_flatMap.mp (List.mem_filter.mp mem).1
  obtain ⟨i, atEntry⟩ := List.mem_iff_getElem?.mp entryMem
  exact Model.rowsOf_reservedOK (inv.rows i entry atEntry) r rowMem

private theorem queryNatOfZero {k : Model.K} {P : Model.Pred} (inv : Model.Inv k)
    (pred : P.rows = Model.logical k.entries) (zero : `Nat.zero ∈ P.rows.map (·.name)) :
    `Nat ∈ P.rows.map (·.name) := by
  have closed := Model.rowRefsClosed_of_pred P pred inv.rows
  obtain ⟨r, mem, named⟩ := List.mem_map.mp zero
  have inCone : r ∈ Model.logical k.entries := pred ▸ mem
  obtain ⟨before, schema⟩ := queryRowReserved inv inCone
  have shape : r.kind = .ctor `Nat 0 0 := by
    simp [Model.ReservedOK, named] at schema
    exact schema.2.2.2.1
  obtain ⟨parent, parentMem, nameEq⟩ := closed r inCone `Nat (by simp [Model.Row.refs, shape, Model.Kind.refs])
  exact List.mem_map.mpr ⟨parent, pred.symm ▸ parentMem, nameEq⟩

private theorem queryLitNZero {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Model.Roles E pre} {ℓ : Nat} :
    ∀ {k : Nat} {e : Expr ζ ℓ 0}, ρ.litN k = some e → ∃ rc, ρ.coord `Nat.zero = some rc
  | 0, e, read => by
    simp only [Model.Roles.litN, Model.Roles.head, Option.bind_eq_bind, Option.bind_eq_some_iff] at read
    obtain ⟨rc, coord, _⟩ := read
    exact ⟨rc, coord⟩
  | k + 1, e, read => by
    simp only [Model.Roles.litN, Option.bind_eq_bind, Option.bind_eq_some_iff] at read
    obtain ⟨succ, _, prev, readPrev, _⟩ := read
    exact queryLitNZero readPrev

private theorem queryReadsNatZero {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {R : HeadRuleSet ζ}
    {ρ : Model.Roles E pre} {ps : List Lean.Name} {hnd : ps.Nodup} {n m : Nat}
    {Ξ : Leap.EndStatement.LocalTele ζ ps.length n m} {φ : Nat → Option (Var n)}
    {t : Model.Term} {e : Expr ζ ps.length n} (read : Model.Reads E R ρ ps hnd Ξ φ t e) :
    TermHasNatTree t → ∃ rc, ρ.coord `Nat.zero = some rc := by
  induction read with
  | bound _ | free _ | sort _ | const _ _ | strLit _ => exact False.elim
  | natLit read => intro _; exact queryLitNZero read
  | app _ _ f a | lam _ _ f a | pi _ _ f a => intro h; exact h.elim f a
  | letE _ _ _ t v b => intro h; exact h.elim t (fun h => h.elim v b)
  | proj _ _ _ _ _ _ _ _ _ ih => exact ih

private theorem queryReadsToDAG {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred} {psH : List U32} {ps : List Model.Name}
    {ndH : psH.Nodup} {nd : ps.Nodup}
    (keys : NameKeysOK s.env) (rows : RepRows s k g) (envEq : en.env = s.env)
    (hc : PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k)
    (params : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) psH ps)
    {e : U32} {t : Model.Term} {n m : Nat} {Ξ : LocalTele P.ζ psH.length n m}
    {x : Expr P.ζ psH.length n}
    (tree : PhysTermTree (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en)) (queryDecodeName s) e t)
    (read : Model.Reads P.E .all P.ρ ps nd (params.length_eq ▸ Ξ) (fun _ => none) t (params.length_eq ▸ x)) :
    ExprDenotes P.E .all (predBindingTable P .id (queryGen s keys) (queryDecodeName s)
      (Model.logical k.entries) hc.decodeInj) (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en))
      psH ndH Ξ (fun _ => none) e x := by
  refine reads_to_exprDenotes (hndN := nd) hc (queryHosts pred) (Model.rowRefsClosed_of_pred P pred inv.rows)
    params Ξ tree (queryReadsMentions pred read) (queryReadLevels read) ?_ ?_ ?_
  · intro nativeLiteral nm member
    have natMem := queryNatOfZero inv pred ((P.denotes.dom _).mp (queryReadsNatZero read nativeLiteral))
    obtain ⟨_, _, _, nat, zero, succ, _, _⟩ := P.denotes.reserved.nat natMem
    have all : ∀ sp ∈ natLitNames, sp ∈ P.rows.map (·.name) := by
      intro sp mem
      change sp ∈ [`Nat, `Nat.zero, `Nat.succ] at mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact queryHeadMem nat
      · exact queryHeadMem zero
      · exact queryHeadMem succ
    have fixed : nm ∈ fixedSpellings := by
      change nm ∈ [`Nat, `Nat.zero, `Nat.succ] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> decide
    exact querySafeSpelling keys rows envEq fixed (pred ▸ all nm member)
  · intro str contains nm member
    have inCone := (P.denotes.dom nm).mp (reads_stringCoord read contains nm member)
    have fixed : nm ∈ fixedSpellings := by
      have support := stringLiteralHeads_mem_strLit member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at support
      rcases support with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact querySafeSpelling keys rows envEq fixed (pred ▸ inCone)
  · simpa only [Model.Term.rename_id] using read

private theorem queryReadWithProj {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred} {psH : List U32} {ps : List Model.Name}
    {ndH : psH.Nodup} {nd : ps.Nodup}
    (keys : NameKeysOK s.env) (rows : RepRows s k g) (envEq : en.env = s.env)
    (hc : PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k)
    (params : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) psH ps)
    {e : U32} {t : Model.Term} {n m : Nat} {Ξ : LocalTele P.ζ psH.length n m}
    {x : Expr P.ζ psH.length n}
    (tree : PhysTermTree (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en)) (queryDecodeName s) e t)
    (read : Model.Reads P.E .all P.ρ ps nd (params.length_eq ▸ Ξ) (fun _ => none) t (params.length_eq ▸ x)) :
    let B := predBindingTable P .id (queryGen s keys) (queryDecodeName s) (Model.logical k.entries) hc.decodeInj
    ExprDenotes P.E .all B (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en))
      psH ndH Ξ (fun _ => none) e x ∧
    Layered.Nbe.ExprProjTeleOK P.E B (nodesOfWorld (engineWorld en)) e x := by
  refine ⟨queryReadsToDAG keys rows envEq hc pred inv params tree read, ?_⟩
  apply (exprProjTeleOK_iff_projTeleOK hc (queryHosts pred) (Model.rowRefsClosed_of_pred P pred inv.rows)
    tree (queryReadsMentions pred read)).2
  rw [Model.Term.rename_id]
  have transfer {a b : Nat} (h : a = b) {z : Expr P.ζ a n}
      (pr : Model.ProjTeleOK P.E P.ρ t (h ▸ z)) : Model.ProjTeleOK P.E P.ρ t z := by
    subst b
    exact pr
  exact transfer params.length_eq read.projTeleOK

private theorem queryTypingCast {ζ : Sigs} {E : Env ζ} {a b n m : Nat} (h : a = b)
    {Ξ : LocalTele ζ a n m} {x : Expr ζ a n} {T : Expr ζ a m}
    (typing : E[Ξ.toCtx] ⊢ x.subst Ξ.letSubst : T) :
    E[(h ▸ Ξ).toCtx] ⊢ (h ▸ x).subst (h ▸ Ξ).letSubst : (h ▸ T) := by
  subst b
  exact typing

private theorem querySubstNil {ζ : Sigs} {ℓ : Nat} (e : Expr ζ ℓ 0) :
    e.subst (LocalTele.nil : LocalTele ζ ℓ 0 0).letSubst = e := by
  have eq : (LocalTele.nil : LocalTele ζ ℓ 0 0).letSubst = Subst.id := funext fun v => v.elim0
  rw [eq, Expr.subst_id]

private theorem queryDAGToReads {s : parse.Input} {k : Model.K}
    {en : nbe.Engine} {P : Model.Pred} {psH : List U32} {ps : List Model.Name}
    {ndH : psH.Nodup} {nd : ps.Nodup} {gen : Layered.Nbe.GenContextC}
    (hc : PhysWorldCoupled (engineWorld en) gen (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k)
    (params : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) psH ps)
    {e : U32} {t : Model.Term} {n m : Nat} {Ξ : LocalTele P.ζ psH.length n m}
    {x : Expr P.ζ psH.length n}
    (tree : PhysTermTree (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en)) (queryDecodeName s) e t)
    (read : ExprDenotes P.E .all (predBindingTable P .id gen (queryDecodeName s)
      (Model.logical k.entries) hc.decodeInj) (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en))
      psH ndH Ξ (fun _ => none) e x) :
    Model.Reads P.E .all P.ρ ps nd (params.length_eq ▸ Ξ) (fun _ => none) t (params.length_eq ▸ x) := by
  simpa only [Model.Term.rename_id] using exprDenotes_to_reads (hndN := nd) hc (queryHosts pred)
    (Model.rowRefsClosed_of_pred P pred inv.rows) params Ξ tree read

private theorem queryDefeqCast {ζ : Sigs} {E : Env ζ} {a b n m : Nat} (h : a = b)
    {Ξ : LocalTele ζ a n m} {x y : Expr ζ a n} {T : Expr ζ a m}
    (eq : E[Ξ.toCtx] ⊢ x.subst Ξ.letSubst ≡ y.subst Ξ.letSubst : T) :
    E[(h ▸ Ξ).toCtx] ⊢ (h ▸ x).subst (h ▸ Ξ).letSubst ≡ (h ▸ y).subst (h ▸ Ξ).letSubst : (h ▸ T) := by
  subst b
  exact eq

private theorem queryTypedToModel {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred} {psH : List U32} {ps : List Model.Name}
    {ndH : psH.Nodup} {nd : ps.Nodup}
    (keys : NameKeysOK s.env) (rows : RepRows s k g) (envEq : en.env = s.env)
    (hc : PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k)
    (params : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) psH ps)
    {e : U32} {t : Model.Term} {n m : Nat} {Ξ : LocalTele P.ζ psH.length n m}
    {x : Expr P.ζ psH.length n} {T : Expr P.ζ psH.length m}
    (tree : PhysTermTree (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en)) (queryDecodeName s) e t)
    (typed : TypedRead P.E .all (predBindingTable P .id (queryGen s keys) (queryDecodeName s)
      (Model.logical k.entries) hc.decodeInj) (nodesOfWorld (engineWorld en)) (srcLevelsOfWorld (engineWorld en))
      psH ndH Ξ (fun _ => none) e x T) :
    Model.TypedReads P.E .all P.ρ ps nd (params.length_eq ▸ Ξ) (fun _ => none) t
      (params.length_eq ▸ x) (params.length_eq ▸ T) := by
  refine ⟨queryDAGToReads (nd := nd) hc pred inv params tree typed.1, queryTypingCast params.length_eq typed.2.1, ?_⟩
  intro y read
  let eq := params.length_eq
  have hy : Model.Reads P.E .all P.ρ ps nd (eq ▸ Ξ) (fun _ => none) t (eq ▸ (eq.symm ▸ y)) := by
    rwa [expr_cast_cancel eq y]
  have dag := queryReadsToDAG (ndH := ndH) keys rows envEq hc pred inv params tree hy
  have converted := queryDefeqCast eq (typed.2.2 _ dag)
  rw [expr_cast_cancel eq y] at converted
  exact converted

private def QueryBinderTree (nodes : Nat → Option expr_ast.Node)
    (levels : Nat → Option level_ast.Univ) (nameOf : U32 → Option Model.Name) :
    (U32 ⊕ (U32 × U32)) → (Model.Term ⊕ (Model.Term × Model.Term)) → Prop
  | .inl raw, .inl model => PhysTermTree nodes levels nameOf raw model
  | .inr (ty, value), .inr (modelTy, modelValue) =>
    PhysTermTree nodes levels nameOf ty modelTy ∧ PhysTermTree nodes levels nameOf value modelValue
  | _, _ => False

private theorem queryPeelBinders {nodes : Nat → Option expr_ast.Node}
    {levels : Nat → Option level_ast.Univ} {nameOf : U32 → Option Model.Name} :
    ∀ (n : Nat) {root : U32} {t rest : Model.Term} {bs : List (Model.Term ⊕ (Model.Term × Model.Term))},
      PhysTermTree nodes levels nameOf root t →
      Model.peelBinders n t = some (bs, rest) →
      ∃ rawBs rawRest, peelWrittenBinders nodes n root = some (rawBs, rawRest) ∧
        List.Forall₂ (QueryBinderTree nodes levels nameOf) rawBs bs ∧
        PhysTermTree nodes levels nameOf rawRest rest
  | 0, root, t, rest, bs, tree, peel => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj peel)
    exact ⟨List.nil, root, rfl, .nil, tree⟩
  | n + 1, root, t, rest, bs, tree, peel => by
    cases tree <;> simp only [Model.peelBinders, Option.map_eq_some_iff] at peel <;> try contradiction
    case lam dom body cell =>
      rename_i d b td tb
      obtain ⟨⟨tail, tailBody⟩, step, eq⟩ := peel
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      obtain ⟨rawBs, rawRest, physPeel, denBs, denBody⟩ := queryPeelBinders n body step
      refine ⟨.inl d :: rawBs, rawRest, ?_, ?_, denBody⟩
      · rw [peelWrittenBinders, cell]
        dsimp only
        rw [physPeel]
        rfl
      · exact .cons dom denBs
    case letE ty value body cell =>
      rename_i rt rv rb mt mv mb
      obtain ⟨⟨tail, tailBody⟩, step, eq⟩ := peel
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      obtain ⟨rawBs, rawRest, physPeel, denBs, denBody⟩ := queryPeelBinders n body step
      refine ⟨.inr (rt, rv) :: rawBs, rawRest, ?_, ?_, denBody⟩
      · rw [peelWrittenBinders, cell]
        dsimp only
        rw [physPeel]
        rfl
      · exact .cons ⟨ty, value⟩ denBs

private theorem queryForall₂Snoc {α β : Type} {R : α → β → Prop} {y : β} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs (ys ++ [y]) →
      ∃ (xs₀ : List α) (x : α), xs = xs₀ ++ [x] ∧ List.Forall₂ R xs₀ ys ∧ R x y
  | xs, [], rel => by
    change List.Forall₂ R xs ([y]) at rel
    cases rel with
    | cons h ht => cases ht; exact ⟨[], _, rfl, .nil, h⟩
  | xs, a :: ys, rel => by
    change List.Forall₂ R xs (a :: (ys ++ [y])) at rel
    cases rel with
    | cons h ht =>
      obtain ⟨xs₀, x, rfl, rel, last⟩ := queryForall₂Snoc ht
      exact ⟨_ :: xs₀, x, rfl, .cons h rel, last⟩

private theorem queryTeleCastVar {ζ : Sigs} {a b n m : Nat} (h : a = b)
    (Ξ : LocalTele ζ a n m) (A : Expr ζ a n) :
    (h ▸ Ξ.snocVar A : LocalTele ζ b (n + 1) (m + 1)) = (h ▸ Ξ).snocVar (h ▸ A) := by
  subst b
  rfl

private theorem queryTeleCastCancel {ζ : Sigs} {a b n m : Nat} (h : a = b) (Ξ : LocalTele ζ b n m) :
    (h ▸ (h.symm ▸ Ξ : LocalTele ζ a n m) : LocalTele ζ b n m) = Ξ := by
  subst b
  rfl

private theorem queryTeleCastLet {ζ : Sigs} {a b n m : Nat} (h : a = b)
    (Ξ : LocalTele ζ a n m) (A v : Expr ζ a n) :
    (h ▸ Ξ.snocLet A v : LocalTele ζ b (n + 1) m) = (h ▸ Ξ).snocLet (h ▸ A) (h ▸ v) := by
  subst b
  rfl

private theorem queryPeelToDAG {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred} {psH : List U32} {ps : List Model.Name}
    {ndH : psH.Nodup} {nd : ps.Nodup}
    (keys : NameKeysOK s.env) (rows : RepRows s k g) (envEq : en.env = s.env)
    (hc : PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k)
    (params : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) psH ps)
    {bs : List (Model.Term ⊕ (Model.Term × Model.Term))} {n m : Nat} {Ξ : LocalTele P.ζ ps.length n m}
    (read : Model.PeelTeleReads P ps nd bs Ξ)
    {raw : List (U32 ⊕ (U32 × U32))}
    (rel : List.Forall₂ (QueryBinderTree (nodesOfWorld (engineWorld en))
      (srcLevelsOfWorld (engineWorld en)) (queryDecodeName s)) raw bs) :
    PeelTeleReads (predLogicalWorld P .id (engineWorld en) (queryGen s keys) (queryDecodeName s)
      (Model.logical k.entries) hc.decodeInj psH ndH false false) raw (params.length_eq.symm ▸ Ξ) := by
  let eq := params.length_eq
  induction read generalizing raw with
  | nil =>
    cases rel
    rw [tele_nil_cast]
    exact .nil
  | snocVar _ ty ih =>
    obtain ⟨raw₀, top, rfl, pre, tree⟩ := queryForall₂Snoc rel
    cases top with
    | inr _ => exact False.elim tree
    | inl t =>
      rw [queryTeleCastVar]
      have converted := queryReadWithProj (ndH := ndH) keys rows envEq hc pred inv params tree
        (by rwa [queryTeleCastCancel eq, expr_cast_cancel eq])
      exact .snocVar (ih pre) converted.1 converted.2
  | snocLet _ ty val ih =>
    obtain ⟨raw₀, top, rfl, pre, tree⟩ := queryForall₂Snoc rel
    cases top with
    | inl _ => exact False.elim tree
    | inr tv =>
      obtain ⟨t, v⟩ := tv
      rw [queryTeleCastLet]
      have d := queryReadWithProj (ndH := ndH) keys rows envEq hc pred inv params tree.1
        (by rwa [queryTeleCastCancel eq, expr_cast_cancel eq])
      have w := queryReadWithProj (ndH := ndH) keys rows envEq hc pred inv params tree.2
        (by rwa [queryTeleCastCancel eq, expr_cast_cancel eq])
      exact .snocLet (ih pre) d.1 d.2 w.1 w.2

private theorem queryTeleWF {ζ : Sigs} {E : Env ζ} {a b n m : Nat} (h : a = b)
    {Ξ : LocalTele ζ a n m} (wf : Model.LocalTeleWF E Ξ) : LocalTeleWF E (h ▸ Ξ) := by
  subst b
  induction wf with
  | nil => exact .nil
  | snocVar _ ty ih =>
    obtain ⟨u, hu⟩ := ty
    exact .snocVar ih hu
  | snocLet _ ty val ih =>
    obtain ⟨u, hu⟩ := ty
    exact .snocLet ih hu val

private theorem queryPeelResult {nodes : Nat → Option expr_ast.Node}
    {levels : Nat → Option level_ast.Univ} {nameOf : U32 → Option Model.Name} (lam : Bool) :
    ∀ (n : Nat) {root : U32} {t : Model.Term} {bs : List U32} {rest : U32},
      PhysTermTree nodes levels nameOf root t →
      (if lam then peelWrittenLams nodes else peelWrittenPis nodes) n root = some (bs, rest) →
      ∃ modelBs modelRest,
        (if lam then Model.peelLams else Model.peelPis) n t = some (modelBs, modelRest) ∧
        List.Forall₂ (PhysTermTree nodes levels nameOf) bs modelBs ∧
        PhysTermTree nodes levels nameOf rest modelRest
  | 0, root, t, bs, rest, tree, peel => by
    cases lam <;> simp only [Bool.false_eq_true, ↓reduceIte, peelWrittenLams, peelWrittenPis] at peel
    all_goals
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj peel)
      exact ⟨List.nil, t, rfl, .nil, tree⟩
  | n + 1, root, t, bs, rest, tree, peel => by
    cases lam <;> cases tree <;>
      rename_i cell <;>
      simp only [Bool.false_eq_true, ↓reduceIte, peelWrittenLams, peelWrittenPis, cell, Option.map_eq_some_iff] at peel <;>
      try contradiction
    all_goals
      rename_i rawDom rawBody modelDom modelBody domTree bodyTree
      obtain ⟨⟨tail, tailBody⟩, step, eq⟩ := peel
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      have sub := by
        first
        | exact queryPeelResult false n (by assumption) step
        | exact queryPeelResult true n (by assumption) step
      obtain ⟨modelBs, modelRest, modelPeel, denBs, denBody⟩ := sub
      exact ⟨modelDom :: modelBs, modelRest, by simp_all only [Bool.false_eq_true, ↓reduceIte, Model.peelLams, Model.peelPis, Option.map_some],
        .cons domTree denBs, denBody⟩

private theorem queryForall₂SnocLeft {α β : Type} {R : α → β → Prop} {x : α}
    {xs : List α} {ys : List β} (rel : List.Forall₂ R (xs ++ [x]) ys) :
    ∃ (ys₀ : List β) (y : β), ys = ys₀ ++ [y] ∧ List.Forall₂ R xs ys₀ ∧ R x y := by
  obtain ⟨ys₀, y, eq, pre, last⟩ := queryForall₂Snoc rel.flip
  exact ⟨ys₀, y, eq, pre.flip, last⟩

private theorem querySortCast {ζ : Sigs} {a b n : Nat} (h : a = b) (u : Level a) :
    (h ▸ (Expr.sort u : Expr ζ a n) : Expr ζ b n) = .sort (h ▸ u) := by
  subst b
  rfl

private theorem queryReturnedDomainsToModel {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred} {psH : List U32} {ps : List Model.Name}
    {ndH : psH.Nodup} {nd : ps.Nodup}
    (keys : NameKeysOK s.env) (rows : RepRows s k g) (envEq : en.env = s.env)
    (hc : PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k)
    (params : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) psH ps)
    {A : CapturedArenas} (nodesEq : A.nodes = nodesOfWorld (engineWorld en))
    (levelsEq : A.levels = srcLevelsOfWorld (engineWorld en))
    {n m : Nat} {Ξ : LocalTele P.ζ psH.length n m} {handles : List U32} {ts : List Model.Term}
    (domains : ReturnedDomainsMatch P.E (predBindingTable P .id (queryGen s keys) (queryDecodeName s)
      (Model.logical k.entries) hc.decodeInj) A psH ndH Ξ handles)
    (rel : List.Forall₂ (PhysTermTree (nodesOfWorld (engineWorld en))
      (srcLevelsOfWorld (engineWorld en)) (queryDecodeName s)) handles ts) :
    Model.ReturnedDomainsMatch P ps nd (params.length_eq ▸ Ξ) ts := by
  let eq := params.length_eq
  induction domains generalizing ts with
  | nil =>
    cases rel
    rw [tele_nil_cast]
    exact .nil
  | snocVar _ typed same ih =>
    obtain ⟨ts₀, t, rfl, pre, tree⟩ := queryForall₂SnocLeft rel
    rw [queryTeleCastVar]
    rw [TypedRead, nodesEq, levelsEq] at typed
    have read := queryTypedToModel (nd := nd) keys rows envEq hc pred inv params tree typed
    have converted := queryDefeqCast eq same
    rw [querySortCast] at read converted
    exact .snocVar (ih pre) read converted
  | snocLet _ typed same ih =>
    obtain ⟨ts₀, t, rfl, pre, tree⟩ := queryForall₂SnocLeft rel
    rw [queryTeleCastLet]
    rw [TypedRead, nodesEq, levelsEq] at typed
    have read := queryTypedToModel (nd := nd) keys rows envEq hc pred inv params tree typed
    have converted := queryDefeqCast eq same
    rw [querySortCast] at read converted
    exact .snocLet (ih pre) read converted

private theorem queryGuardNoFree {s : scope_backend.Storage} {L : verified_arena.Arena level_ast.Univ}
    {e : U32} {raw : RawTerm} (store : TermStoreOK L s)
    (guard : scope_backend.Storage.has_free_at s e = .ok false)
    (read : RawTermDenotes (termCell s) e raw) : raw.freeBound = 0 := by
  unfold scope_backend.Storage.has_free_at at guard
  simp only [lift, bind_ok] at guard
  obtain ⟨p, readP, noFree⟩ := bind_eq_ok guard
  have cell := arenaCell_of_index readP
  rw [cast_usize_val] at cell
  simp only [scope_backend.PackedNode.has_free, lift, bind_ok] at noFree
  change Result.ok (inlineFree p != 0#u8) = Result.ok false at noFree
  have zero : inlineFree p = 0#u8 := by simpa using Result.ok_injective noFree
  have inline : inlineFree p < scope_backend.FREE_SAT := by rw [zero, free_sat_val]; decide
  rw [← (store.cells e p raw cell read).freeInline inline, zero]
  rfl

private theorem queryPeeledNoFrees {nodes : Nat → Option expr_ast.Node} :
    ∀ (n : Nat) {e body : U32} {bs : List (U32 ⊕ (U32 × U32))},
      peelWrittenBinders nodes n e = some (bs, body) →
      ∀ i, CTermFrees (fun u => nodes u.val) body i → CTermFrees (fun u => nodes u.val) e i
  | 0, e, body, bs, peel, i, free => by
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj peel)
    exact free
  | n + 1, e, body, bs, peel, i, free => by
    simp only [peelWrittenBinders] at peel
    split at peel <;> try contradiction
    · rename_i cell
      obtain ⟨⟨tail, root⟩, step, eq⟩ := Option.map_eq_some_iff.mp peel
      obtain ⟨_, rfl⟩ := Prod.mk.inj eq
      exact .lamBody cell (queryPeeledNoFrees n step i free)
    · rename_i cell
      obtain ⟨⟨tail, root⟩, step, eq⟩ := Option.map_eq_some_iff.mp peel
      obtain ⟨_, rfl⟩ := Prod.mk.inj eq
      exact .letBody cell (queryPeeledNoFrees n step i free)

private theorem querySubstCast {ζ : Sigs} {a b n m : Nat} (h : a = b)
    (Ξ : LocalTele ζ a n m) (x : Expr ζ a n) :
    (h ▸ x.subst Ξ.letSubst : Expr ζ b m) = (h ▸ x).subst (h ▸ Ξ).letSubst := by
  subst b
  rfl

private theorem queryAgreementNoNative {P : Model.Pred} {W : Layered.Nbe.World} {gen : GenContextC}
    {decodeName : U32 → Option Model.Name} {es : List Model.Entry}
    (hc : PhysWorldCoupled W gen decodeName (Model.logical es))
    (pred : P.rows = Model.logical es) (closed : ConeRefsClosed (Model.logical es))
    (safe : ∀ n d, W.decl n = some d → d.Safe → keepOfCone (Model.logical es) decodeName n = true) :
    WorldAgreesC { W with authorized := fun _ => False } gen (fun _ => True)
      (predLogicalWorld P .id W gen decodeName (Model.logical es) hc.decodeInj List.nil List.nodup_nil false false) := by
  let W₀ : Layered.Nbe.World := { W with authorized := fun _ => False }
  have coupled : PhysWorldCoupled W₀ gen decodeName (Model.logical es) := by
    obtain ⟨a, b, d, e, f, g, h, i, j, l, m, n, o, p⟩ := hc
    rcases f with ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩
    exact ⟨a, b, d, e, ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩, g, h, i, j, l, m, n, o, p⟩
  apply queryAgreement_unmask (query_worldAgreesC_of_pred pred coupled closed (by
    rintro ⟨n, op, cls, spell, auth⟩
    exact auth.elim)) safe
  intro h keep
  refine ⟨handleOcc h, ?_⟩
  change (if keepOfCone (Model.logical es) decodeName h = true then some (handleOcc h) else none) = some (handleOcc h)
  simp only [keep, ↓reduceIte]

private theorem queryViewNameCell {en : nbe.Engine} (wf : ArenaWF en.env.names) (n : U32) (s : Str) :
    nbe.View.name (engineView en) n = .ok s ↔ arenaCell en.env.names n.val = some s := by
  unfold nbe.View.name env.Environment.impl.names
  simp only [engineView, bind_ok, lift, alloc.sync.Arc.deref]
  constructor
  · intro h
    obtain ⟨nm, read, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    simpa only [cast_usize_val] using arenaCell_of_index read
  · intro h
    have read := Terms.arena_index_of_cell wf (i := UScalar.cast .Usize n) (by rwa [cast_usize_val])
    change (do
      let a ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ArenaRecord.record
        en.env.names (UScalar.cast .Usize n)
      Result.ok a) = Result.ok s
    rw [read, bind_ok]

private theorem queryNatFreeEq {en : nbe.Engine} {rows : U32 → Option env.Decl}
    (table : EnvRows en.env rows) (wf : ArenaWF en.env.names) :
    natFreeWorld en.t en.env en.known = { engineWorld en with authorized := fun _ => False } := by
  have decl (n : U32) (d : env.Decl) : env.Environment.get en.env n = Result.ok (.Ok d) ↔
      nbe.View.decl (engineView en) n = Result.ok (some d) :=
    (env_get_rows table n d).trans (view_decl_rows table n d).symm
  unfold natFreeWorld engineWorld
  congr 1
  · funext n
    dsimp only
    split <;> rename_i left <;> split <;> rename_i right
    · have eq := Result.ok_injective (((decl n _).mp left.choose_spec).symm.trans right.choose_spec)
      exact congrArg (fun d => some (declInfo d)) (Option.some.inj eq)
    · exact (right ⟨_, (decl n _).mp left.choose_spec⟩).elim
    · exact (left ⟨_, (decl n _).mpr right.choose_spec⟩).elim
    · rfl
  · funext n
    dsimp only
    split <;> rename_i left <;> split <;> rename_i right
    · obtain ⟨sl, readl, opl⟩ := left.choose_spec
      obtain ⟨sr, readr, opr⟩ := right.choose_spec
      have eq := Result.ok_injective (((queryViewNameCell wf n _).mpr readl).symm.trans readr)
      cases eq
      exact congrArg some (Option.some.inj (Result.ok_injective (opl.symm.trans opr)))
    · obtain ⟨s, read, spell⟩ := left.choose_spec
      exact (right ⟨_, s, (queryViewNameCell wf n _).mpr read, spell⟩).elim
    · obtain ⟨s, read, spell⟩ := right.choose_spec
      exact (left ⟨_, s, (queryViewNameCell wf n _).mp read, spell⟩).elim
    · rfl

private theorem queryExprDenotesLevels {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {src₀ src₁ : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} (hS : ∀ l : U32, src₁ l.val = src₀ l.val)
    {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ : U32 → Option (Var n)}
    {e : U32} {t : Expr ζ ps.length n}
    (h : ExprDenotes E K B nodes src₀ ps hnodup Ξ φ e t) :
    ExprDenotes E K B nodes src₁ ps hnodup Ξ φ e t := by
  have levels {l : U32} {u : Level ps.length} (h : UnivDenotes src₀ ps hnodup l u) :
      UnivDenotes src₁ ps hnodup l u := by
    obtain ⟨r, hr, hden⟩ := h
    exact ⟨r, rawUnivDenotes_congr_u32 hS hr, hden⟩
  induction h with
  | bound hlt hc => exact .bound hlt hc
  | free hc hφ => exact .free hc hφ
  | sort hc hu => exact .sort hc (levels hu)
  | const hc hres hco hus hden => exact .const hc hres hco (hus.imp fun _ _ h => levels h) hden
  | app hc _ _ ih1 ih2 => exact .app hc ih1 ih2
  | lam hc _ _ ih1 ih2 => exact .lam hc ih1 ih2
  | pi hc _ _ ih1 ih2 => exact .pi hc ih1 ih2
  | letE hc _ _ _ ih1 ih2 ih3 => exact .letE hc ih1 ih2 ih3
  | natLit hc hlit => exact .natLit hc hlit
  | strLit hc hlit => exact .strLit hc hlit
  | proj hc hres hco hdec hcu hlt hf _ hty hst hgp ih =>
    exact .proj hc hres hco hdec hcu hlt hf ih hty hst hgp

private theorem queryRowWithCells {L : LogicalWorld} {nodes : Nat → Option expr_ast.Node}
    {src : Nat → Option level_ast.Univ}
    (hN : ∀ u : U32, nodes u.val = L.nodes u.val)
    (hGrow : ∀ i nd, L.nodes i = some nd → nodes i = some nd)
    (hS : ∀ u : U32, src u.val = L.srcLevels u.val)
    {d : DeclInfo} {occ : Occurrence} (row : RowReadsAsC L d occ) :
    RowReadsAsC { L with nodes := nodes, srcLevels := src } d occ := by
  obtain ⟨rc, nd, ty, u, coord, read, proj, typed, den, body, former, ctor, recursor, quot⟩ := row
  refine ⟨rc, nd, ty, u, coord, queryExprDenotesLevels hS (read.mono_nodes hGrow),
    proj.mono_nodes hGrow, typed, den, ?_, ?_, ?_, ?_, quot⟩
  · intro v hints shape safe
    obtain ⟨vt, read, proj, typing, eq⟩ := body v hints shape safe
    exact ⟨vt, queryExprDenotesLevels hS (read.mono_nodes hGrow), proj.mono_nodes hGrow, typing, eq⟩
  · intro np ni ctors rec refl nst all res idx shape
    obtain ⟨ι, η, ss, dec, co, decor, pn, ins, alls, ctors, noRec, exchange, levels, ul, eq, ev, den⟩ :=
      former np ni ctors rec refl nst all res idx shape
    exact ⟨ι, η, ss, dec, co, decor, pn, ins, alls, ctors, noRec, exchange, levels, ul, eq,
      rawUnivEval_congr_u32 hS ev, den⟩
  · intro ind np nf shape
    obtain ⟨ι, η, ss, c, oi, coord, resolves, ico, p, f, tele⟩ := ctor ind np nf shape
    refine ⟨ι, η, ss, c, oi, coord, resolves, ico, p, f, fun hz hc hi dec hdec => ?_⟩
    obtain ⟨eq, hTele⟩ := tele hz hc hi dec hdec
    exact ⟨eq, writtenCtorTele_of_nodes (fun h => by simp only [Layered.Session.nodesV, Layered.Session.index, hN h]) hTele⟩
  · intro np ni nm nmin rules k ind shape
    obtain ⟨ι, η, ss, dec, oi, len, co, decor, resolves, ico, p, i, m, mm, K, rule⟩ :=
      recursor np ni nm nmin rules k ind shape
    refine ⟨ι, η, ss, dec, oi, len, co, decor, resolves, ico, p, i, m, mm, K, ?_⟩
    intro _ _ r mem
    obtain ⟨c, oc, rhs, fields, resolve, ctorCoord, read, proj, type, eq⟩ := rule r mem
    exact ⟨c, oc, rhs, fields, resolve, ctorCoord,
      queryExprDenotesLevels hS (read.mono_nodes hGrow), proj.mono_nodes hGrow, type, eq⟩

private theorem queryAgreeWithCells {W : Layered.Nbe.World} {gen : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {nodes : Nat → Option expr_ast.Node} {src : Nat → Option level_ast.Univ}
    (agree : WorldAgreesC W gen K L)
    (hN : ∀ u : U32, nodes u.val = L.nodes u.val)
    (hGrow : ∀ i nd, L.nodes i = some nd → nodes i = some nd)
    (hS : ∀ u : U32, src u.val = L.srcLevels u.val) :
    WorldAgreesC W gen K { L with nodes := nodes, srcLevels := src } :=
  { declSound := fun n d occ read eq => queryRowWithCells hN hGrow hS (agree.declSound n d occ read eq)
    resolveSafe := agree.resolveSafe
    resolvesSafeFoot := agree.resolvesSafeFoot
    spellingsAgree := agree.spellingsAgree
    knownMatch := agree.knownMatch
    nodesAgree := fun e nd h => (hN e).trans (agree.nodesAgree e nd h)
    nodesAgreeInv := fun e nd h => agree.nodesAgreeInv e nd ((hN e).symm.trans h)
    ctorCoordKind := agree.ctorCoordKind
    srcLevelsAgree := fun l u h => (hS l).trans (agree.srcLevelsAgree l u h)
    levelsAgree := fun l u h => rawUnivEval_congr_u32 hS (agree.levelsAgree l u h)
    reservedBuiltins := agree.reservedBuiltins
    nativeSound := agree.nativeSound
    propProjMotiveOK := agree.propProjMotiveOK }

private theorem queryDeclsMapAgree {ev : env.Environment} {rows : U32 → Option env.Decl} (table : EnvRows ev rows) :
    DeclsMapAgree ev := by
  intro n d
  rw [env_get_rows table]
  simp only [env.Environment.impl.decls, bind_ok]
  change lookupDeclInMap ev.decls n = Result.ok (some d) ↔ _
  rw [table.map n, Result.ok.injEq]

private theorem verifyLoopNatZero (ev : env.Environment) (ctx : synthetic.Context) :
    ∀ t vs n op closure deps i b t' vs',
      native.verify_loop t ev ctx vs n op closure deps i = Result.ok (.inr (b, t', vs')) →
      ∃ kn zero, nbe.Known.new ev ctx = Result.ok kn ∧ kn.nat_zero = some zero := by
  let motive (loop : term.Terms → NativeVerdicts → U32 → native.Op → native.Closure →
      Slice native.Op → Usize → Result (Sum (term.Terms × NativeVerdicts)
        (Bool × term.Terms × NativeVerdicts))) : Prop :=
    ∀ t vs n op closure deps i b t' vs', loop t vs n op closure deps i = Result.ok (.inr (b, t', vs')) →
      ∃ kn zero, nbe.Known.new ev ctx = Result.ok kn ∧ kn.nat_zero = some zero
  refine native.verify_loop.fixpoint_induct ev ctx (fun _ => True) (fun _ => True) motive
    (by intro c hc h; trivial) (by intro c hc h; trivial)
    (by unfold motive; admissible_call_eq_ok) (by intros; trivial) (by intros; trivial) ?_
  intro _ loop _ ih t vs n op closure deps i b t' vs' run
  dsimp only at run
  split at run
  · peel run as ⟨dep, readDep⟩
    peel run as ⟨text, textRead⟩
    peel run as ⟨o, oRead⟩
    cases o with
    | none => cases Result.ok_injective run
    | some j =>
      peel run as ⟨authOut, authRun⟩
      obtain ⟨isOk, t1, vs1⟩ := authOut
      change (if isOk = true then loop t1 vs1 n op closure deps (i.wrapping_add 1#usize)
        else Result.ok (.inl (t1, vs1))) = Result.ok (.inr (b, t', vs')) at run
      by_cases good : isOk = true
      · rw [ite_eq_left good] at run
        exact ih _ _ _ _ _ _ _ _ _ _ run
      · rw [ite_eq_right good] at run
        cases Result.ok_injective run
  · peel run as ⟨known, getKnown⟩
    cases hNat : known.nat with
    | none => rw [hNat] at run; cases Result.ok_injective run
    | some natName =>
      rw [hNat] at run
      cases hZero : known.nat_zero with
      | none => rw [hZero] at run; cases Result.ok_injective run
      | some z => exact ⟨known, z, getKnown, hZero⟩

private theorem verifyNatZero {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {vs vs' : NativeVerdicts} {n : U32}
    (run : native.verify t ev ctx vs n = Result.ok (true, t', vs')) :
    ∃ kn zero, nbe.Known.new ev ctx = Result.ok kn ∧ kn.nat_zero = some zero := by
  unfold native.verify at run
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at run
  unwind run
  all_goals
    first
    | (have same := Result.ok_injective run
       subst_vars
       exact verifyLoopNatZero ev ctx _ _ _ _ _ _ _ _ _ _ (by assumption))
    | (have impossible := congrArg Prod.fst (Result.ok_injective run)
       cases impossible)

private theorem nativeMatchNatZero {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {n : U32} (receipt : NativeMatch t ev ctx n) :
    ∃ zero, synthetic.resolve ev ctx (toStr "Nat.zero") = Result.ok (some zero) := by
  induction receipt with
  | @run _ _ _ _ _ kn _ _ _ _ _ _ _ hK hRes _ _ run _ =>
    obtain ⟨known, z, hKnown, hZero⟩ := verifyNatZero run
    have eq := Result.ok_injective (hK.symm.trans hKnown)
    exact ⟨z, hRes 1 _ _ rfl (by change some kn.nat_zero = some (some z); rw [eq, hZero])⟩
  | grow _ _ _ _ heads _ _ ih =>
    obtain ⟨z, read⟩ := ih
    exact ⟨z, heads _ (by simp [knownTexts]) _ read⟩
  | shrink _ _ _ _ _ _ ih => exact ih

private theorem queryHeadAt {P : Model.Pred} {W : Layered.Nbe.World} {gen : GenContextC}
    {decodeName : U32 → Option Model.Name} {C : List Model.Row}
    (hc : PhysWorldCoupled W gen decodeName C) {sp : Model.Name}
    (fixed : sp ∈ fixedSpellings) (fixedModel : sp ∈ Model.fixedNames)
    {h : U32} {d : DeclInfo} (resolve : gen.resolve sp = some h)
    (decl : W.decl h = some d) (safe : d.Safe) {x : Expr P.ζ 0 0}
    (head : P.ρ.head sp List.nil = some x) :
    DenotesHead (predLogicalWorld P .id W gen decodeName C hc.decodeInj List.nil List.nodup_nil false false) h 0 x := by
  obtain ⟨r, mem, named⟩ := hc.spellingsInCone sp fixed h d resolve decl safe
  have dec : decodeName h = some r.name := named ▸ hc.spellingsDecode sp fixed h resolve
  have keep := keepOfCone_eq_true_iff.mpr ⟨r, mem, dec⟩
  have hLit := (predBindingTable_litC_eq (P := P) (ν := .id) hc fixed fixedModel resolve decl safe List.nil).trans head
  let B := predBindingTable P .id gen decodeName C hc.decodeInj
  have hr : B.resolve h = some (handleOcc h) := by simp [B, predBindingTable, keep]
  have hs : B.support sp = some (handleOcc h) := by simp [B, predBindingTable, resolve, keep]
  change litC P.E B sp List.nil = some x at hLit
  unfold litC at hLit
  rw [hs] at hLit
  simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hLit
  obtain ⟨rc, coord, reading⟩ := hLit
  exact ⟨handleOcc h, rc, hr, coord, reading⟩

private theorem queryPeano {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred} (keys : NameKeysOK s.env) (rows : RepRows s k g) (envEq : en.env = s.env)
    (hc : PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (natMem : `Nat ∈ P.rows.map (·.name)) :
    let L := predLogicalWorld P .id (engineWorld en) (queryGen s keys) (queryDecodeName s)
      (Model.logical k.entries) hc.decodeInj List.nil List.nodup_nil false false
    ∃ Pe : Peano P.E, (∀ j, litN P.E L.B j = some (Pe.lit j)) ∧
      (∀ h, en.known.nat = some h → DenotesHead L h 0 Pe.nat) ∧
      (∀ h, en.known.nat_zero = some h → DenotesHead L h 0 Pe.zero) ∧
      (∀ h, en.known.nat_succ = some h → DenotesHead L h 0 Pe.succ) := by
  obtain ⟨N, Z, S, nat, zero, succ, zeroTy, succTy⟩ := P.denotes.reserved.nat natMem
  obtain ⟨hNat, dNat, rNat, dN, safeN, _⟩ := querySafeSpelling keys rows envEq (by decide : `Nat ∈ fixedSpellings)
    (pred ▸ natMem)
  obtain ⟨hZero, dZero, rZero, dZ, safeZ, _⟩ := querySafeSpelling keys rows envEq
    (by decide : `Nat.zero ∈ fixedSpellings) (pred ▸ queryHeadMem zero)
  obtain ⟨hSucc, dSucc, rSucc, dS, safeS, _⟩ := querySafeSpelling keys rows envEq
    (by decide : `Nat.succ ∈ fixedSpellings) (pred ▸ queryHeadMem succ)
  let Pe : Peano P.E := ⟨N, Z, S, peano_of_typing P.wf zeroTy succTy⟩
  refine ⟨Pe, ?_, ?_, ?_, ?_⟩
  · intro j
    have eq : Nat.rec Z (fun _ acc => .app S acc) j = Pe.lit j := by
      induction j with
      | zero => rfl
      | succ j ih => exact congrArg (Expr.app S) ih
    have read := predBindingTable_litN_eq (P := P) (ν := .id) hc rZero dZ safeZ rSucc dS safeS zero succ j
    exact read.trans (congrArg some eq)
  · intro h eq
    have same := Option.some.inj (eq.symm.trans (hc.knownMatch.nat.trans rNat))
    exact same ▸ queryHeadAt hc (by decide) (by decide) rNat dN safeN nat
  · intro h eq
    have same := Option.some.inj (eq.symm.trans (hc.knownMatch.nat_zero.trans rZero))
    exact same ▸ queryHeadAt hc (by decide) (by decide) rZero dZ safeZ zero
  · intro h eq
    have same := Option.some.inj (eq.symm.trans (hc.knownMatch.nat_succ.trans rSucc))
    exact same ▸ queryHeadAt hc (by decide) (by decide) rSucc dS safeS succ

private theorem queryBooleanSlots {ev : env.Environment} {kn : nbe.Known} {b ff tt : U32}
    (map : DeclsMapAgree ev) (run : native.boolean ev kn = .ok (some (b, ff, tt))) :
    kn.bool_false = some ff ∧ kn.bool_true = some tt ∧
      ∃ (d : env.Decl) (np nf : Usize), env.Environment.get ev tt = .ok (.Ok d) ∧
        d.kind = .Constructor b np nf := by
  unfold native.boolean at run
  cases hF : kn.bool_false with
  | none => rw [hF] at run; cases Result.ok_injective run
  | some f =>
    cases hT : kn.bool_true with
    | none => rw [hF, hT] at run; cases Result.ok_injective run
    | some t =>
      rw [hF, hT] at run
      peel run as ⟨ds, dsRead⟩
      peel run as ⟨ot, lookupT⟩
      cases ot with
      | none => cases Result.ok_injective run
      | some d =>
        simp only [lift, bind_ok, alloc.sync.Arc.deref] at run
        split at run
        · rename_i parent np nf kind
          peel run as ⟨ds', dsRead'⟩
          peel run as ⟨of_, lookupF⟩
          cases of_ with
          | none => cases Result.ok_injective run
          | some fDecl =>
            simp only [lift, bind_ok, alloc.sync.Arc.deref] at run
            split at run
            · rename_i other np' nf' kind'
              by_cases eq : (parent != other) = true
              · rw [ite_eq_left eq] at run; cases Result.ok_injective run
              · rw [ite_eq_right eq] at run
                obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj (Result.ok_injective run)
                refine ⟨rfl, rfl, d, np, nf, (map _ _).mp ?_, kind⟩
                rw [dsRead, bind_ok]
                exact lookupT
            · cases Result.ok_injective run
        · cases Result.ok_injective run

private theorem queryBoolOfCtor {k : Model.K} {P : Model.Pred} (inv : Model.Inv k)
    (pred : P.rows = Model.logical k.entries) {nm : Model.Name}
    (ctor : nm = `Bool.true ∨ nm = `Bool.false) (mem : nm ∈ P.rows.map (·.name)) :
    `Bool ∈ P.rows.map (·.name) := by
  have closed := Model.rowRefsClosed_of_pred P pred inv.rows
  obtain ⟨r, mem, named⟩ := List.mem_map.mp mem
  have inCone : r ∈ Model.logical k.entries := pred ▸ mem
  obtain ⟨before, schema⟩ := queryRowReserved inv inCone
  have shape : r.kind = .ctor `Bool 0 0 := by
    rcases ctor with rfl | rfl <;> simp [Model.ReservedOK, named] at schema
    all_goals exact schema.2.2.2.1
  obtain ⟨parent, parentMem, nameEq⟩ := closed r inCone `Bool (by simp [Model.Row.refs, shape, Model.Kind.refs])
  exact List.mem_map.mpr ⟨parent, pred.symm ▸ parentMem, nameEq⟩

private theorem queryBoolCtor {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred} {rowsKeys : NameKeysOK s.env} (rows : RepRows s k g) (envEq : en.env = s.env)
    (hc : PhysWorldCoupled (engineWorld en) (queryGen s rowsKeys) (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k) {sp : Model.Name}
    (which : sp = `Bool.true ∨ sp = `Bool.false) {h : U32} {d : DeclInfo}
    (resolved : (queryGen s rowsKeys).resolve sp = some h) (read : (engineWorld en).decl h = some d) (safe : d.Safe) :
    `Bool ∈ P.rows.map (·.name) ∧
      ∃ parent np nf, d.kind = .Constructor parent np nf ∧ queryDecodeName s parent = some `Bool := by
  have fixed : sp ∈ fixedSpellings := by rcases which with rfl | rfl <;> decide
  obtain ⟨r, mem, dec⟩ := querySafeRowInCone rows envEq read safe
  have head : r.name = sp := Option.some.inj (dec.symm.trans (hc.spellingsDecode sp fixed h resolved))
  have spMem : sp ∈ P.rows.map (·.name) := List.mem_map.mpr ⟨r, pred.symm ▸ mem, head⟩
  have boolMem := queryBoolOfCtor inv pred which spMem
  obtain ⟨before, schema⟩ := queryRowReserved inv mem
  have shape : r.kind = .ctor `Bool 0 0 := by
    rcases which with rfl | rfl <;> simp [Model.ReservedOK, head] at schema
    all_goals exact schema.2.2.2.1
  obtain ⟨d', read', phys⟩ := hc.coneRow h r mem dec
  rw [read] at read'
  cases read'
  obtain ⟨parent, np, nf, kind, parentDec, _, _⟩ := phys.kindCtorRev `Bool 0 0 shape
  exact ⟨boolMem, parent, np, nf, kind, parentDec⟩

private theorem queryBools {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred} (keys : NameKeysOK s.env) (rows : RepRows s k g)
    (envEq : en.env = s.env)
    (hc : PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k) :
    let L := predLogicalWorld P .id (engineWorld en) (queryGen s keys) (queryDecodeName s)
      (Model.logical k.entries) hc.decodeInj List.nil List.nodup_nil false false
    let Wm := restrictWorld (engineWorld en) (keepOfCone (Model.logical k.entries) (queryDecodeName s))
    ∃ Bl : Option (Bools P.E),
      (∀ h, Wm.ReservedSafe en.known.bool_true h →
        ∃ B, Bl = some B ∧ DenotesHead L h 0 B.tt) ∧
      (∀ h, Wm.ReservedSafe en.known.bool_false h →
        ∃ B, Bl = some B ∧ DenotesHead L h 0 B.ff) ∧
      (∀ b ff tt, native.boolean en.env en.known = .ok (some (b, ff, tt)) →
        ∃ B, Bl = some B ∧ DenotesHead L b 0 B.bool ∧ DenotesHead L ff 0 B.ff ∧ DenotesHead L tt 0 B.tt) := by
  have table : EnvRows en.env g.rows := envEq.symm ▸ rows.envRows
  have witness {b ff tt : U32} (run : native.boolean en.env en.known = .ok (some (b, ff, tt))) :
      `Bool ∈ P.rows.map (·.name) ∧ queryDecodeName s b = some `Bool ∧
        en.known.bool_false = some ff ∧ en.known.bool_true = some tt := by
    obtain ⟨eqF, eqT, d, np, nf, get, kind⟩ := queryBooleanSlots (queryDeclsMapAgree table) run
    have read : (engineWorld en).decl tt = some (declInfo d) := by
      rw [engineWorld_decl_rows table, (env_get_rows table _ _).mp get]
      rfl
    obtain ⟨mem, parent, np', nf', shape, dec⟩ := queryBoolCtor rows envEq hc pred inv (.inl rfl)
      (hc.knownMatch.bool_true.symm.trans eqT) read (hc.knownReservedSafe.2.2.2.1 tt _ eqT read)
    change d.kind = .Constructor parent np' nf' at shape
    rw [kind] at shape
    cases shape
    exact ⟨mem, dec, eqF, eqT⟩
  by_cases mem : `Bool ∈ P.rows.map (·.name)
  · obtain ⟨B, T, F, hb, ht, hf, _, _⟩ := P.denotes.reserved.bool mem
    let bools : Bools P.E := ⟨B, F, T⟩
    obtain ⟨b, db, rb, readB, safeB, _⟩ := querySafeSpelling keys rows envEq (by decide : `Bool ∈ fixedSpellings) (pred ▸ mem)
    obtain ⟨tt, dtt, rt, readT, safeT, _⟩ := querySafeSpelling keys rows envEq (by decide : `Bool.true ∈ fixedSpellings) (pred ▸ queryHeadMem ht)
    obtain ⟨ff, dff, rf, readF, safeF, _⟩ := querySafeSpelling keys rows envEq (by decide : `Bool.false ∈ fixedSpellings) (pred ▸ queryHeadMem hf)
    have ttDen := queryHeadAt hc (by decide) (by decide) rt readT safeT ht
    have ffDen := queryHeadAt hc (by decide) (by decide) rf readF safeF hf
    have bDen := queryHeadAt hc (by decide) (by decide) rb readB safeB hb
    have trueAt {h : U32} (hk : en.known.bool_true = some h) : h = tt :=
      Option.some.inj (hk.symm.trans (hc.knownMatch.bool_true.trans rt))
    have falseAt {h : U32} (hk : en.known.bool_false = some h) : h = ff :=
      Option.some.inj (hk.symm.trans (hc.knownMatch.bool_false.trans rf))
    refine ⟨some bools, ?_, ?_, ?_⟩
    · intro h safe
      have eq := trueAt safe.1
      subst h
      exact ⟨bools, rfl, ttDen⟩
    · intro h safe
      have eq := falseAt safe.1
      subst h
      exact ⟨bools, rfl, ffDen⟩
    · intro b' ff' tt' run
      obtain ⟨_, decode, ht', hf'⟩ := witness run
      have eq := hc.decodeInj b' b `Bool decode (hc.spellingsDecode _ (by decide) _ rb)
      subst b'
      rw [falseAt ht', trueAt hf']
      exact ⟨bools, rfl, bDen, ffDen, ttDen⟩
  · refine ⟨none, ?_, ?_, ?_⟩
    · rintro h ⟨resolved, d, read, safe⟩
      exact (mem (queryBoolCtor rows envEq hc pred inv (.inl rfl)
        (hc.knownMatch.bool_true.symm.trans resolved) (restrict_decl_some read).2 safe).1).elim
    · rintro h ⟨resolved, d, read, safe⟩
      exact (mem (queryBoolCtor rows envEq hc pred inv (.inr rfl)
        (hc.knownMatch.bool_false.symm.trans resolved) (restrict_decl_some read).2 safe).1).elim
    · intro _ _ _ run
      exact (mem (witness run).1).elim

private theorem queryVerifyRow {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {vs vs' : NativeVerdicts} {n : U32}
    (run : native.verify t ev ctx vs n = .ok (true, t', vs')) :
    ∃ d : env.Decl, lookupDeclInMap ev.decls n = .ok (some d) ∧ d.params.val = [] ∧ declSafe d := by
  have refuse {t' : term.Terms} {vs' : NativeVerdicts}
      (bad : (Result.ok (false, t, vs) : Result (Bool × term.Terms × NativeVerdicts)) = Result.ok (true, t', vs')) : False := by
    cases congrArg Prod.fst (Result.ok_injective bad)
  unfold native.verify at run
  peel run as ⟨spelling, readSpelling⟩
  peel run as ⟨text, readText⟩
  peel run as ⟨o, recognized⟩
  cases o with
  | none => exact (refuse run).elim
  | some op =>
    peel run as ⟨m, readM⟩
    peel run as ⟨o, readD⟩
    cases o with
    | none => exact (refuse run).elim
    | some d =>
      simp only [lift, bind_ok] at run
      peel run as ⟨empty, args⟩
      by_cases good : empty = true
      · rw [ite_eq_left good] at run
        try simp only [lift, bind_ok] at run
        by_cases isUnsafe : (alloc.sync.Arc.deref d).unsafe_ = true
        · rw [ite_eq_left isUnsafe] at run; exact (refuse run).elim
        · rw [ite_eq_right isUnsafe] at run
          try simp only [lift, bind_ok] at run
          by_cases isPartial : (alloc.sync.Arc.deref d).partial = true
          · rw [ite_eq_left isPartial] at run; exact (refuse run).elim
          · subst empty
            have mEq : m = ev.decls := by
              simp only [env.Environment.impl.decls, alloc.sync.Arc.deref] at readM
              exact (Result.ok_injective readM).symm
            subst m
            refine ⟨d, readD, ?_, Bool.eq_false_iff.mpr isUnsafe, Bool.eq_false_iff.mpr isPartial⟩
            change Result.ok d.params.val.isEmpty = Result.ok true at args
            simpa using Result.ok_injective args
      · rw [ite_eq_right good] at run; exact (refuse run).elim

private theorem queryNativeMatchRow {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {n : U32} (receipt : NativeMatch t ev ctx n) :
    ∃ d : env.Decl, lookupDeclInMap ev.decls n = .ok (some d) ∧ d.params.val = [] ∧ declSafe d := by
  induction receipt with
  | run _ _ _ _ _ _ _ _ run => exact queryVerifyRow run
  | grow _ _ _ _ _ rows _ ih =>
    obtain ⟨d, read, params, safe⟩ := ih
    exact ⟨d, rows.safe read safe, params, safe⟩
  | shrink _ _ _ _ _ _ ih => exact ih

private theorem queryConeNative {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred}
    (keys : NameKeysOK s.env) (rows : RepRows s k g) (envEq : en.env = s.env)
    (ctx : en.context = synthetic.Context.LIVE) (known : nbe.Known.new en.env en.context = .ok en.known)
    (store : StoreOK en.t.u.levels en.t.scope) (levels : LevelArenaWF en.t.u.levels) (inst : InstOK en.t)
    (envOK : EnvOK en.t en.env en.context g.rows) (closed : DeclsClosed en.t en.env)
    (hc : PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k)
    (spell : ∀ n op, (engineWorld en).natOp n = some op →
      NativeMatch en.t en.env en.context n → opOfSpelling en.env n op) :
    ConeNativeVerified P .id (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries) hc := by
  let W := engineWorld en
  let world := natFreeWorld en.t en.env en.known
  let gen := queryGen s keys
  let C := Model.logical k.entries
  let L := predLogicalWorld P .id W gen (queryDecodeName s) C hc.decodeInj List.nil List.nodup_nil false false
  let N := { L with srcLevels := arenaCell en.t.u.levels }
  have keepSafe : ∀ n d, W.decl n = some d → d.Safe → keepOfCone C (queryDecodeName s) n = true :=
    fun _ _ h safe => keepOfCone_eq_true_iff.mpr (querySafeRowInCone rows envEq h safe)
  have noNative := queryAgreementNoNative hc pred (Model.rowRefsClosed_of_pred P pred inv.rows) keepSafe
  rw [← queryNatFreeEq envOK.table envOK.namesWF] at noNative
  have agrees : WorldAgreesC world gen (fun _ => True) (withTerms N en.t) :=
    queryAgreeWithCells (L := L) (nodes := termCell en.t.scope) (src := arenaCell en.t.u.levels) noNative
      (fun e => (nodesOfWorld_u32 W e).symm)
      (fun i nd read => by
        change nodesOfWorld W i = some nd at read
        unfold nodesOfWorld at read
        split at read
        · rename_i hi
          change termCell en.t.scope (⟨BitVec.ofNat 32 i⟩ : U32).val = some nd at read
          have bound : i < 4294967296 := hi
          rwa [show (⟨BitVec.ofNat 32 i⟩ : U32).val = i from by
            simp [UScalar.val, Nat.mod_eq_of_lt bound]] at read
        · contradiction)
      (fun u => (srcLevelsOfWorld_u32 W u).symm)
  have liveKnown : nbe.Known.new en.env synthetic.Context.LIVE = .ok en.known := ctx ▸ known
  have kres : KnownResolutions en.env en.context en.known := by
    rw [ctx]
    exact knownResolutions_of_live_known (inp := { s with env := en.env }) liveKnown
  have vf : VerifyPhysOK en.t en.env en.context en.known :=
    ⟨store, levels, inst, ⟨g.rows, envOK⟩, kres, closed, queryDeclsMapAgree envOK.table⟩
  rintro ⟨witness, op, cls, opRead, auth⟩
  obtain ⟨z, resolve⟩ := nativeMatchNatZero auth.2
  have zKnown : en.known.nat_zero = some z :=
    Result.ok_injective ((kres 1 (toStr "Nat.zero") en.known.nat_zero rfl rfl).symm.trans resolve)
  have natSafe := authorizedNatReserved en g.rows (ctx ▸ envOK) ctx liveKnown witness auth
  obtain ⟨_, d, read, safe⟩ := natSafe.1 z zKnown
  have zeroMem := hc.spellingsInCone `Nat.zero (by decide) z d (hc.knownMatch.nat_zero.symm.trans zKnown) read safe
  obtain ⟨r, hr, hname⟩ := zeroMem
  have natMem := queryNatOfZero inv pred (List.mem_map.mpr ⟨r, pred.symm ▸ hr, hname⟩)
  obtain ⟨Pe, literals, natHead, zeroHead, succHead⟩ := queryPeano keys rows envEq hc pred natMem
  obtain ⟨Bl, trueHead, falseHead, boolHeads⟩ := queryBools keys rows envEq hc pred inv
  refine ⟨Pe, Bl, literals, ?_, ?_, ?_⟩
  · intro j safe
    obtain ⟨B, eq, o, coord, res, rc, den⟩ := trueHead j safe
    exact ⟨B, o, coord, eq, res, rc, den⟩
  · intro j safe
    obtain ⟨B, eq, o, coord, res, rc, den⟩ := falseHead j safe
    exact ⟨B, o, coord, eq, res, rc, den⟩
  · intro n op occ rc cls opRead auth res co
    obtain ⟨d, read, arity, safe⟩ := queryNativeMatchRow auth.2
    have hrow : g.rows n = some d := Result.ok_injective ((envOK.table.map n).symm.trans read)
    have readW : W.decl n = some (declInfo d) := by
      rw [engineWorld_decl_rows envOK.table, hrow]
      rfl
    have readN : world.decl n = some (declInfo d) := by
      dsimp only [world]
      rw [queryNatFreeEq envOK.table envOK.namesWF]
      exact readW
    obtain ⟨coord, nd, ty, u, coordRead, rd, proj, typed, head, rest⟩ := agrees.declSound n _ occ readN res
    have eq : rc = coord := Option.some.inj (co.symm.trans coordRead)
    subst rc
    obtain ⟨hOp, hden, htype⟩ := head (ℓ := 0) List.nil (by simp [declInfo, arity])
    have atHead : DenotesHead N n 0 hOp := ⟨occ, coord, res, co, hden⟩
    refine ⟨hOp, hden, nativeMatch_verifiedClosed (L := N) (P := Pe) (Bl := Bl)
      auth.2 vf known rfl rfl rfl agrees (spell n op opRead auth.2) (.ofKey trivial) ?_ atHead ?_ ?_⟩
    · intro d' read'
      rw [readN] at read'
      cases read'
      exact safe
    · intro na ze su hn hz hs
      exact ⟨.ofKey trivial, .ofKey trivial, .ofKey trivial, natHead na hn, zeroHead ze hz, succHead su hs, literals⟩
    · intro b ff tt run
      obtain ⟨B, eq, hb, hf, ht⟩ := boolHeads b ff tt run
      exact ⟨B, eq, .ofKey trivial, .ofKey trivial, .ofKey trivial, hb, hf, ht⟩

private theorem queryStringOfStr {bytes : Str} {text : String}
    (utf : strToUTF8? bytes = some text) : StdModel.stringOfStr bytes = .ok text := by
  unfold strToUTF8? at utf
  have ba : ByteArray.mk (bytes.val.map fun b => UInt8.ofNat b.val).toArray =
      ByteArray.mk (bytes.val.toArray.map fun b => b.val.toUInt8) := by
    congr 1
    simp [Nat.toUInt8]
  simp only [StdModel.stringOfStr, ba, utf]

private theorem querySpellingTwoStrings {ev : env.Environment} {n : U32} {label : String}
    (wf : ArenaWF ev.name_keys)
    (denotes : NameKeyDenotes (arenaCell ev.name_keys) n (.str (.str .anonymous "Nat") label))
    :
    native.spelling ev n = .ok ("Nat." ++ label) := by
  cases denotes with
  | str outer bytes outerPrefix =>
    rename_i middle piece
    cases outerPrefix with
    | str inner natBytes root =>
      rename_i rootId natPart
      cases root with
      | root rootCell =>
        have readOuter := Terms.arena_index_of_cell wf (i := UScalar.cast .Usize n) (by rwa [cast_usize_val])
        have readInner := Terms.arena_index_of_cell wf (i := UScalar.cast .Usize middle) (by rwa [cast_usize_val])
        have readRoot := Terms.arena_index_of_cell wf (i := UScalar.cast .Usize rootId) (by rwa [cast_usize_val])
        have fp : alloc.string.String.Insts.CoreConvertFromShared0Str.from piece = .ok label :=
          queryStringOfStr bytes
        have fn : alloc.string.String.Insts.CoreConvertFromShared0Str.from natPart = .ok "Nat" :=
          queryStringOfStr natBytes
        have max2 : 2 ≤ Usize.max := by
          have := Layered.Terms.u32_max_le_usize_max
          rw [U32.max_eq] at this
          omega
        let parts1 : alloc.vec.Vec (Bool × String) := .from [(false, label)] (by simp; omega)
        let parts2 : alloc.vec.Vec (Bool × String) := .from [(false, label), (false, "Nat")] (by simpa using max2)
        have push1 : alloc.vec.Vec.push (alloc.vec.Vec.new (Bool × String)) (false, label) = .ok parts1 := by
          unfold alloc.vec.Vec.push
          simp [alloc.vec.Vec.new, parts1, U32.max_eq]
        have push2 : alloc.vec.Vec.push parts1 (false, "Nat") = .ok parts2 := by
          unfold alloc.vec.Vec.push
          simp [parts1, parts2, U32.max_eq, alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val]
        have readKeys : native.spelling_loop0 n ev.name_keys (alloc.vec.Vec.new (Bool × String)) = .ok (rootId, parts2) := by
          change verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index env.NameKey.Insts.Leap_kernelStoragePageRecord
            ev.name_keys (UScalar.cast .Usize n) = _ at readOuter
          change verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index env.NameKey.Insts.Leap_kernelStoragePageRecord
            ev.name_keys (UScalar.cast .Usize middle) = _ at readInner
          change verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index env.NameKey.Insts.Leap_kernelStoragePageRecord
            ev.name_keys (UScalar.cast .Usize rootId) = _ at readRoot
          rw [native.spelling_loop0]
          simp only [lift, bind_ok, readOuter, alloc.sync.Arc.as_ref, fp, push1]
          change native.spelling_loop0 middle ev.name_keys parts1 = _
          rw [native.spelling_loop0]
          simp only [lift, bind_ok, readInner, alloc.sync.Arc.as_ref, fn, push2]
          change native.spelling_loop0 rootId ev.name_keys parts2 = _
          rw [native.spelling_loop0]
          simp only [lift, bind_ok, readRoot]
        unfold native.spelling env.Environment.impl.name_keys
        simp only [bind_ok, alloc.sync.Arc.deref, readKeys, Aeneas.Std.uncurry_apply_pair]
        have len : alloc.vec.Vec.len parts2 = 2#usize := by
          apply UScalar.eq_of_val_eq
          rfl
        have one : Usize.wrapping_sub 2#usize 1#usize = 1#usize := by
          apply UScalar.eq_of_val_eq
          exact Leap.Refinement.Models.uscalar_wrapping_sub_val _ _ (by decide)
        have zero : Usize.wrapping_sub 1#usize 1#usize = 0#usize := by
          apply UScalar.eq_of_val_eq
          exact Leap.Refinement.Models.uscalar_wrapping_sub_val _ _ (by decide)
        have gt2 : (2#usize : Usize) > 0#usize := by scalar_tac
        have gt1 : (1#usize : Usize) > 0#usize := by scalar_tac
        have ngt0 : ¬ (0#usize : Usize) > 0#usize := by scalar_tac
        have read1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Bool × String)) parts2 1#usize =
            .ok (false, "Nat") := by rfl
        have read0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Bool × String)) parts2 0#usize =
            .ok (false, label) := by rfl
        have noPrivate : alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq "Nat" (toStr "_private") = .ok false := by
          unfold alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq alloc.string.String.Insts.CoreCmpPartialEqStr.eq
          rw [strOfString_stringOfStr (queryStringOfStr natBytes), bind_ok]
          have named : natPart = toStr "Nat" :=
            strOfString_eq_toStr (strOfString_stringOfStr (queryStringOfStr natBytes))
              (lit_fits "Nat" (by decide)) |>.2 rfl
          rw [named]
          have different : toStr "Nat" ≠ toStr "_private" := by
            intro eq
            have bytes := congrArg bv eq
            simp only [bv, toStr_ascii (s := "Nat") (lit_fits _ (by decide)) (by simp),
              toStr_ascii (s := "_private") (lit_fits _ (by decide)) (by simp)] at bytes
            cases bytes
          simp [Str.Insts.CoreCmpPartialEqStr.eq, different]
        simp only [len, gt2, ↓reduceIte, lift, bind_ok, one, read1, Aeneas.Std.uncurry_apply_pair,
          Bool.false_eq_true, noPrivate, alloc.string.String.new]
        rw [native.spelling_loop2]
        simp only [gt2, ↓reduceIte, lift, bind_ok, one, read1, Aeneas.Std.uncurry_apply_pair,
          alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, strOfString_stringOfStr (queryStringOfStr natBytes),
          alloc.string.String.push_str, queryStringOfStr natBytes, gt1, alloc.string.String.push]
        change native.spelling_loop2 parts2 1#usize "Nat." = _
        rw [native.spelling_loop2]
        simp only [gt1, ↓reduceIte, lift, bind_ok, zero, read0, Aeneas.Std.uncurry_apply_pair,
          alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, strOfString_stringOfStr (queryStringOfStr bytes),
          alloc.string.String.push_str, queryStringOfStr bytes, ngt0]
        change native.spelling_loop2 parts2 0#usize ("Nat." ++ label) = _
        rw [native.spelling_loop2]
        simp [ngt0]

private def queryOpSuffix : native.Op → String
  | .Add => "add"
  | .Sub => "sub"
  | .Mul => "mul"
  | .Pow => "pow"
  | .Div => "div"
  | .Mod => "mod"
  | .Gcd => "gcd"
  | .Beq => "beq"
  | .Ble => "ble"
  | .Land => "land"
  | .Lor => "lor"
  | .Xor => "xor"
  | .ShiftLeft => "shiftLeft"
  | .ShiftRight => "shiftRight"

private theorem queryOpPrefix {s : Slice U8}
    (run : core.slice.Slice.starts_with core.cmp.PartialEqU8 s
      (Array.to_slice (Array.make 4#usize ([78#u8, 97#u8, 116#u8, 46#u8]))) = .ok true) :
    s.val.take 4 = [78#u8, 97#u8, 116#u8, 46#u8] := by
  simp only [core.slice.Slice.starts_with, to_slice_make_val, List.length_cons, List.length_nil] at run
  generalize hs : s.val = data at run ⊢
  match data with
  | a :: b :: c :: d :: rest =>
    simp [List.allM, pure] at run
    aesop
  | [] | [_] | [_, _] | [_, _, _] => simp at run

private theorem queryOpRecognize {text : Str} {op : native.Op} (call : native.Op.of text = .ok (some op)) :
    text = toStr ("Nat." ++ queryOpSuffix op) := by
  unfold native.Op.of at call
  peel call as ⟨bytes, getBytes⟩
  try simp only [lift, bind_ok] at call
  peel call as ⟨started, starts⟩
  by_cases pre : started = true
  · rw [ite_eq_left pre] at call
    peel call as ⟨i, len⟩
    peel call as ⟨tail, slice⟩
    have take := queryOpPrefix (pre ▸ starts)
    have bytesEq : bytes = text := by
      simpa only [core.str.Str.as_bytes] using (Result.ok_injective getBytes).symm
    have dropBytes : tail.val = text.val.drop 4 := by
      have iEq : i = 4#usize := by
        have litLen : core.str.Str.len (toStr "Nat.") = .ok 4#usize := by
          apply congrArg Result.ok
          apply UScalar.eq_of_val_eq
          have bytes := toStr_ascii (s := "Nat.") (lit_fits _ (by decide)) (by simp)
          simpa [Slice.len] using congrArg List.length bytes
        exact Result.ok_injective (len.symm.trans litLen)
      subst i
      change (do
        let res ← StdModel.strGet { start := 4#usize, «end» := text.len } text
        match res with | none => Result.fail .panic | some sub => Result.ok sub) = Result.ok tail at slice
      unfold StdModel.strGet at slice
      split at slice <;> simp only [bind_ok] at slice
      · cases Result.ok_injective slice
        simp [Slice.len, Slice.from_val]
      · simp at slice
    have printed (op : native.Op) : (toStr ("Nat." ++ queryOpSuffix op)).val =
        [78#u8, 97#u8, 116#u8, 46#u8] ++ (toStr (queryOpSuffix op)).val := by
      apply List.map_injective_iff.mpr (fun (a b : U8) h => UScalar.eq_of_val_eq h)
      cases op <;> simp only [queryOpSuffix] <;> rw [List.map_append] <;>
        rw [toStr_ascii (lit_fits _ (by decide)) (by simp), toStr_ascii (lit_fits _ (by decide)) (by simp)] <;> rfl
    simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok] at call
    have finish {found : native.Op} (ret : Result.ok (some found) = Result.ok (some op))
        (eq : tail = toStr (queryOpSuffix found)) : text = toStr ("Nat." ++ queryOpSuffix op) := by
      cases Option.some.inj (Result.ok_injective ret)
      apply Slice.ext
      have orig := List.take_append_drop 4 text.val
      rw [← bytesEq] at orig dropBytes
      rw [take, ← dropBytes, eq] at orig
      exact (congrArg Slice.val bytesEq).symm.trans (orig.symm.trans (printed _).symm)
    by_cases same : tail = toStr "add"
    · exact finish (found := .Add) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "sub"
    · exact finish (found := .Sub) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "mul"
    · exact finish (found := .Mul) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "pow"
    · exact finish (found := .Pow) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "div"
    · exact finish (found := .Div) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "mod"
    · exact finish (found := .Mod) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "gcd"
    · exact finish (found := .Gcd) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "beq"
    · exact finish (found := .Beq) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "ble"
    · exact finish (found := .Ble) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "land"
    · exact finish (found := .Land) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "lor"
    · exact finish (found := .Lor) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "xor"
    · exact finish (found := .Xor) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "shiftLeft"
    · exact finish (found := .ShiftLeft) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "shiftRight"
    · exact finish (found := .ShiftRight) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    cases Result.ok_injective call
  · rw [ite_eq_right pre] at call
    cases Result.ok_injective call

private theorem engineWorld_natOp_to_opOfSpelling {en : nbe.Engine} (keys : NameKeysOK en.env)
    {n : U32} {op : native.Op} (read : (engineWorld en).natOp n = some op) :
    opOfSpelling en.env n op := by
  classical
  simp only [engineWorld] at read
  split at read
  · rename_i h
    cases Option.some.inj read
    obtain ⟨text, readName, readOp⟩ := h.choose_spec
    have nameAt : arenaCell en.env.names n.val = some text := by
      simp only [nbe.View.name, engineView, env.Environment.impl.names, bind_ok, lift] at readName
      peel readName as ⟨entry, getEntry⟩
      change Result.ok entry = Result.ok text at readName
      cases Result.ok_injective readName
      have cell := arenaCell_of_index (α := alloc.sync.Arc Str) getEntry
      rwa [cast_usize_val] at cell
    have txt := queryOpRecognize readOp
    have plain : PlainName (.str (.str .anonymous "Nat") (queryOpSuffix h.choose)) := by
      generalize h.choose = op
      apply (plainName_of ?_).1
      cases op <;> rfl
    have bytes : bv text = joinBytes (.str (.str .anonymous "Nat") (queryOpSuffix h.choose)) := by
      rw [txt]
      generalize h.choose = op
      cases op <;> simp only [queryOpSuffix, bv] <;>
        rw [toStr_ascii (lit_fits _ (by decide)) (by simp)] <;> rfl
    have den := display_denotes keys.tables plain (by simp) nameAt bytes
    exact ⟨_, querySpellingTwoStrings keys.tables.2.1 den, txt ▸ readOp⟩
  · cases read

private theorem queryPassNative {s : parse.Input} {k : Model.K} {g : RepGhost}
    {en : nbe.Engine} {P : Model.Pred} {kn : nbe.Known} {t : term.Terms} {st : nbe.Store}
    (keys : NameKeysOK s.env) (rows : RepRows s k g)
    (envEq : en.env = s.env) (ctx : en.context = synthetic.Context.LIVE) (knownEq : en.known = kn)
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (state : QueryState g.rows s.env kn t st) (nodes : TermArenasExtend t.scope en.t.scope)
    (store : StoreOK en.t.u.levels en.t.scope) (levels : LevelArenaWF en.t.u.levels) (inst : InstOK en.t)
    (envOK : EnvOK en.t en.env en.context g.rows)
    (coupled : PhysWorldCoupled (engineWorld en) (queryGen s keys) (queryDecodeName s) (Model.logical k.entries))
    (pred : P.rows = Model.logical k.entries) (inv : Model.Inv k) :
    ConeNativeVerified P .id (engineWorld en) (queryGen s keys) (queryDecodeName s)
      (Model.logical k.entries) coupled := by
  have known : nbe.Known.new en.env en.context = .ok en.known := by simpa only [envEq, ctx, knownEq] using hkn
  have closed : DeclsClosed en.t en.env := envEq.symm ▸ state.closed.grow state.env nodes
  have nameKeys : NameKeysOK en.env := envEq.symm ▸ keys
  exact queryConeNative keys rows envEq ctx known store levels inst envOK closed coupled pred inv
    (fun _ _ read _ => engineWorld_natOp_to_opOfSpelling nameKeys read)

/-- Per-arm soundness of `parse.query.answer` on `.Whnf e`: `open` + `Checker.reduce` + `bind`
establishes `Model.Answers k.entries (.whnf ps eTm n) (.term ansTm)`. Proof route: `Check.whnf_under_sound`
(`Check/QueryRead`) in the world `HostBridge.query_worldAgreesC_of_pred` gives. -/
theorem query_answer_whnf_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {t : term.Terms} {st : nbe.Store} {kn : nbe.Known}
    {ck ck' : check.Checker} {e ansE : U32} {n : Usize}
    {ps : List Model.Name} {eTm ansTm : Model.Term}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k) (hquiesc : s.jobs.val = [])
    (hps : List.Forall₂ (DenotesName s) params.val ps) (hnd : ps.Nodup)
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (hstate : QueryState g.rows s.env kn t st)
    (hext : TermArenasExtend s.t.scope t.scope ∧ ArenaExtends s.t.u.levels t.u.levels) (hdenE : DenotesTerm s e eTm)
    (hnoFree : scope_backend.Storage.has_free_at s.t.scope e = .ok false)
    (hlit : HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) e → s.string_package = true)
    (hpass : QueryPass s.env params (.Whnf e) n t st ck (.Ok (.Term ansE)) ck' none)
    (hdenAns : DenotesTerm { s with t := ck'.en.t } ansE ansTm) :
    Model.Answers k.entries (.whnf ps eTm n.val) (.term ansTm) := by
  let keys := hrep.2.2.1.core.keys
  let rows := hrep.2.2.2.1
  let ndH := queryParamHandlesNodup hps hnd
  have aligned : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) params.val ps :=
    hps.imp (fun _ _ h => queryDecodeName_of h)
  let eq := aligned.length_eq
  obtain ⟨G, storeInv⟩ := hstate.inv
  have bound := queryOperandBound hstate.store hext.1 hdenE
  have nat := hstate.nat authorizedNatReserved ck.en hkn
  by_cases hn : n.val = 0
  · rw [hn]
    unfold Model.Answers
    intro P pred
    refine ⟨hnd, ?_⟩
    simp only [Model.Query.params, Model.Query.n, Model.Query.arg1, Model.peelBinders]
    intro bs body peel m Ξ readTele wf
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj peel)
    cases Ξ
    intro x T read ty
    obtain ⟨_, sem⟩ := whnf_zero_pass_sound nativeAuthorizedFrame hn hpass
      (g := queryGen s keys) (rows := g.rows) (kn := kn)
    obtain ⟨envEq, ctx, known, nodes, levels, store, levelWF, inst, Δ, sound⟩ :=
      sem G hstate.store hstate.levels hstate.inst hstate.env hkn nat storeInv bound
    obtain ⟨grow, envOK, coupled⟩ := queryPassCoupled hrep hkn hstate hext envEq ctx known store nodes levels pred
    let L := predLogicalWorld P .id (engineWorld ck'.en) (queryGen s keys) (queryDecodeName s)
      (Model.logical k.entries) coupled.decodeInj params.val ndH false false
    have agrees : Layered.Nbe.WorldAgreesC (engineWorld ck'.en) (queryGen s keys) (fun _ => True) L :=
      queryAgree rows envEq coupled pred hinv
        (queryPassNative keys rows envEq ctx known hkn hstate nodes store levelWF inst envOK coupled pred hinv)
    have tree := queryTermTree (en := ck'.en) rfl (hdenE.mono grow)
    have den := queryReadWithProj (ndH := ndH) keys rows envEq coupled pred hinv aligned tree
      (Ξ := .nil) (x := eq.symm ▸ x) (by rwa [tele_nil_cast, expr_cast_cancel eq])
    have tyH := queryTypingCast eq.symm ty
    rw [tele_nil_cast, querySubstNil] at tyH
    obtain ⟨w, dw, pw, wt, converts, unique⟩ := sound L (agrees.of_sub (fun _ _ => trivial)) rfl rfl
      (eq.symm ▸ x) (eq.symm ▸ T) den.1 den.2 tyH
    dsimp only [L, predLogicalWorld] at w wt converts unique
    have treeW := queryTermTree (en := ck'.en) rfl hdenAns
    have wt' : TypedRead P.E .all L.B L.nodes L.srcLevels params.val ndH .nil (fun _ => none) ansE w (eq.symm ▸ T) := by
      refine ⟨dw, ?_, fun y readY => ?_⟩
      · simpa only [querySubstNil, LocalTele.toCtx] using wt
      · simpa only [querySubstNil, LocalTele.toCtx] using unique y readY
    have readW := queryTypedToModel (nd := hnd) keys rows envEq coupled pred hinv aligned treeW wt'
    rw [tele_nil_cast, expr_cast_cancel eq T] at readW
    have c0 : P.E[(.nil : Ctx P.ζ params.val.length 0 0)] ⊢
        (eq.symm ▸ x : Expr P.ζ params.val.length 0).subst LocalTele.nil.letSubst ≡
        w.subst LocalTele.nil.letSubst : (eq.symm ▸ T) := by
      simpa only [querySubstNil] using converts
    have convert := queryDefeqCast eq (Ξ := .nil) c0
    rw [tele_nil_cast, expr_cast_cancel eq x, expr_cast_cancel eq T] at convert
    exact ⟨List.nil, ansTm, eq ▸ w, rfl, .nil, readW, convert⟩
  · unfold Model.Answers
    intro P pred
    refine ⟨hnd, ?_⟩
    intro bs body peel m Ξ readTele wf x T read ty
    dsimp only [Model.Query.params, Model.Query.n, Model.Query.arg1] at peel Ξ x T read ty ⊢
    obtain ⟨ck1, ck2, ls, rs, r, w0, openRun, bodies, reduceRun, bindRun, sem⟩ :=
      whnf_pass_sound nativeAuthorizedFrame (Nat.pos_of_ne_zero hn) hpass
        (g := queryGen s keys) (rows := g.rows) (kn := kn)
    obtain ⟨envEq, ctx, known, nodes, levels, store, levelWF, inst, Δ, sound⟩ :=
      sem G hstate.store hstate.levels hstate.inst hstate.env hkn nat storeInv bound
    obtain ⟨grow, envOK, coupled⟩ := queryPassCoupled hrep hkn hstate hext envEq ctx known store nodes levels pred
    let L := predLogicalWorld P .id (engineWorld ck'.en) (queryGen s keys) (queryDecodeName s)
      (Model.logical k.entries) coupled.decodeInj params.val ndH false false
    have agrees : Layered.Nbe.WorldAgreesC (engineWorld ck'.en) (queryGen s keys) (fun _ => True) L :=
      queryAgree rows envEq coupled pred hinv
        (queryPassNative keys rows envEq ctx known hkn hstate nodes store levelWF inst envOK coupled pred hinv)
    have tree := queryTermTree (en := ck'.en) rfl (hdenE.mono grow)
    obtain ⟨rawBs, rawBody, rawPeel, binderTrees, bodyTree⟩ := queryPeelBinders n.val tree peel
    let ΞH : LocalTele P.ζ params.val.length n.val m := eq.symm ▸ Ξ
    have tele : PeelTeleReads L rawBs ΞH :=
      queryPeelToDAG keys rows envEq coupled pred hinv aligned readTele binderTrees
    have wfH : LocalTeleWF P.E ΞH := queryTeleWF eq.symm wf
    have eH := queryReadWithProj (ndH := ndH) (nd := hnd) keys rows envEq coupled pred hinv aligned bodyTree
      (Ξ := ΞH) (x := eq.symm ▸ x) (by rwa [queryTeleCastCancel eq, expr_cast_cancel eq])
    obtain ⟨ds, w, wH, peelW, domains, typed, proj, conv⟩ := sound L (agrees.of_sub (fun _ _ => trivial))
      rfl rfl rawBs rawBody rawPeel m ΞH tele wfH (eq.symm ▸ x) (eq.symm ▸ T) eH.1 eH.2 (queryTypingCast eq.symm ty)
    have treeW := queryTermTree (en := ck'.en) rfl hdenAns
    obtain ⟨domainsTm, wTm, peelModel, domainTrees, wTree⟩ := queryPeelResult true n.val treeW peelW
    let A := { captureArenas { s with t := ck'.en.t } with nodes := L.nodes, levels := L.srcLevels }
    have modelDomains := queryReturnedDomainsToModel (nd := hnd) keys rows envEq coupled pred hinv aligned
      (A := A) rfl rfl (domains A rfl rfl) domainTrees
    have readW := queryTypedToModel (nd := hnd) keys rows envEq coupled pred hinv aligned wTree typed
    have converted := queryDefeqCast eq conv
    rw [queryTeleCastCancel eq] at modelDomains
    dsimp only [L, predLogicalWorld, ΞH] at readW converted
    rw [queryTeleCastCancel eq, expr_cast_cancel eq T] at readW
    rw [queryTeleCastCancel eq, expr_cast_cancel eq x, expr_cast_cancel eq T] at converted
    exact ⟨domainsTm, wTm, eq ▸ wH, peelModel, modelDomains, readW, converted⟩

/-- Per-arm soundness of `parse.query.answer` on `.Infer e`: given the public query's original-operand
no-free check and string-literal admission guard, `open` + `Checker.infer` + `bind` establishes
`Model.Answers k.entries (.infer ps eTm n) (.term ansTm)`. Proof route: `Check.infer_under_sound`
(`Check/QueryRead`) in the world `HostBridge.query_worldAgreesC_of_pred` gives. -/
theorem query_answer_infer_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {t : term.Terms} {st : nbe.Store} {kn : nbe.Known}
    {ck ck' : check.Checker} {e ansE : U32} {n : Usize}
    {ps : List Model.Name} {eTm ansTm : Model.Term}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k) (hquiesc : s.jobs.val = [])
    (hps : List.Forall₂ (DenotesName s) params.val ps) (hnd : ps.Nodup)
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (hstate : QueryState g.rows s.env kn t st)
    (hext : TermArenasExtend s.t.scope t.scope ∧ ArenaExtends s.t.u.levels t.u.levels) (hdenE : DenotesTerm s e eTm)
    (hnoFree : scope_backend.Storage.has_free_at s.t.scope e = .ok false)
    (hlit : HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) e → s.string_package = true)
    (hpass : QueryPass s.env params (.Infer e) n t st ck (.Ok (.Term ansE)) ck' none)
    (hdenAns : DenotesTerm { s with t := ck'.en.t } ansE ansTm) :
    Model.Answers k.entries (.infer ps eTm n.val) (.term ansTm) := by
  let keys := hrep.2.2.1.core.keys
  let rows := hrep.2.2.2.1
  let ndH := queryParamHandlesNodup hps hnd
  have aligned : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) params.val ps :=
    hps.imp (fun _ _ h => queryDecodeName_of h)
  let eq := aligned.length_eq
  obtain ⟨G, storeInv⟩ := hstate.inv
  have bound := queryOperandBound hstate.store hext.1 hdenE
  have nat := hstate.nat authorizedNatReserved ck.en hkn
  by_cases hn : n.val = 0
  · rw [hn]
    unfold Model.Answers
    intro P pred
    refine ⟨hnd, ?_⟩
    simp only [Model.Query.params, Model.Query.n, Model.Query.arg1, Model.peelBinders]
    intro bs body peel m Ξ readTele wf
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj peel)
    cases Ξ
    obtain ⟨_, sem⟩ := infer_zero_pass_sound nativeAuthorizedFrame hn hpass
      (g := queryGen s keys) (rows := g.rows) (kn := kn)
    obtain ⟨envEq, ctx, known, nodes, levels, store, levelWF, inst, Δ, sound⟩ :=
      sem G hstate.store hstate.levels hstate.inst hstate.env hkn nat storeInv bound
    obtain ⟨grow, envOK, coupled⟩ := queryPassCoupled hrep hkn hstate hext envEq ctx known store nodes levels pred
    let L := predLogicalWorld P .id (engineWorld ck'.en) (queryGen s keys) (queryDecodeName s)
      (Model.logical k.entries) coupled.decodeInj params.val ndH false false
    have agrees : Layered.Nbe.WorldAgreesC (engineWorld ck'.en) (queryGen s keys) (fun _ => True) L :=
      queryAgree rows envEq coupled pred hinv
        (queryPassNative keys rows envEq ctx known hkn hstate nodes store levelWF inst envOK coupled pred hinv)
    obtain ⟨x, T, u, dx, px, dt, pt, tx, tT, ux, uT⟩ := sound L (agrees.of_sub (fun _ _ => trivial)) rfl rfl
    dsimp only [L, predLogicalWorld] at x T u
    have tree := queryTermTree (en := ck'.en) rfl (hdenE.mono grow)
    have treeT := queryTermTree (en := ck'.en) rfl hdenAns
    have typedX : TypedRead P.E .all L.B L.nodes L.srcLevels params.val ndH .nil (fun _ => none) e x T := by
      refine ⟨dx, ?_, fun y readY => ?_⟩
      · rw [querySubstNil]; exact tx
      · rw [querySubstNil, querySubstNil]; exact ux y readY
    have typedT : TypedRead P.E .all L.B L.nodes L.srcLevels params.val ndH .nil (fun _ => none) ansE T (.sort u) := by
      refine ⟨dt, ?_, fun y readY => ?_⟩
      · rw [querySubstNil]; exact tT
      · rw [querySubstNil, querySubstNil]; exact uT y readY
    have readX := queryTypedToModel (nd := hnd) keys rows envEq coupled pred hinv aligned tree typedX
    have readT := queryTypedToModel (nd := hnd) keys rows envEq coupled pred hinv aligned treeT typedT
    rw [tele_nil_cast] at readX readT
    rw [querySortCast] at readT
    refine ⟨List.nil, ansTm, eq ▸ x, eq ▸ T, eq ▸ u, rfl, .nil, readT, ?_, readT.2.1, ?_⟩
    · simpa only [querySubstNil] using readX
    · simpa only [querySubstNil] using readX.2.1
  · unfold Model.Answers
    intro P pred
    refine ⟨hnd, ?_⟩
    intro bs body peel m Ξ readTele wf
    dsimp only [Model.Query.params, Model.Query.n, Model.Query.arg1] at peel Ξ ⊢
    obtain ⟨ck1, ck2, ls, rs, r, w0, openRun, bodies, inferRun, bindRun, sem⟩ :=
      infer_pass_sound nativeAuthorizedFrame (Nat.pos_of_ne_zero hn) hpass
        (g := queryGen s keys) (rows := g.rows) (kn := kn)
    obtain ⟨envEq, ctx, known, nodes, levels, store, levelWF, inst, Δ, sound⟩ :=
      sem G hstate.store hstate.levels hstate.inst hstate.env hkn nat storeInv bound
    obtain ⟨grow, envOK, coupled⟩ := queryPassCoupled hrep hkn hstate hext envEq ctx known store nodes levels pred
    let L := predLogicalWorld P .id (engineWorld ck'.en) (queryGen s keys) (queryDecodeName s)
      (Model.logical k.entries) coupled.decodeInj params.val ndH false false
    have agrees : Layered.Nbe.WorldAgreesC (engineWorld ck'.en) (queryGen s keys) (fun _ => True) L :=
      queryAgree rows envEq coupled pred hinv
        (queryPassNative keys rows envEq ctx known hkn hstate nodes store levelWF inst envOK coupled pred hinv)
    have tree := queryTermTree (en := ck'.en) rfl (hdenE.mono grow)
    obtain ⟨rawBs, rawBody, rawPeel, binderTrees, bodyTree⟩ := queryPeelBinders n.val tree peel
    let ΞH : LocalTele P.ζ params.val.length n.val m := eq.symm ▸ Ξ
    have tele : PeelTeleReads L rawBs ΞH :=
      queryPeelToDAG keys rows envEq coupled pred hinv aligned readTele binderTrees
    have wfH : LocalTeleWF P.E ΞH := queryTeleWF eq.symm wf
    have noFree : ∀ raw, RawTermDenotes L.nodes rawBody raw → ∀ i, ¬ FreeIn i raw := by
      obtain ⟨root, readRoot⟩ := store.terms.decodes e (queryOperandBound store grow.2.2.1 hdenE)
      have guard := has_free_at_of_extends store.terms.store.packed grow.2.2.1 hnoFree
      have zero := queryGuardNoFree store.terms guard readRoot
      intro raw readRaw i hi
      have r : CTermFrees (fun u => L.nodes u.val) rawBody i.val := cTermFrees_of_freeIn (fun _ => rfl) readRaw hi
      have f := queryPeeledNoFrees n.val rawPeel i.val r
      exact (freeBound_zero_iff_noFrees (nodes := termCell ck'.en.t.scope) (nodesOfWorld_u32 (engineWorld ck'.en)) readRoot).mp zero _ f
    obtain ⟨ds, w, x, T, u, peelW, domains, typedT, projT, typedX, projX, tT, tX⟩ :=
      sound L (agrees.of_sub (fun _ _ => trivial)) rfl rfl rawBs rawBody rawPeel noFree m ΞH tele wfH
    dsimp only [L, predLogicalWorld] at x T u
    have treeW := queryTermTree (en := ck'.en) rfl hdenAns
    obtain ⟨domainsTm, wTm, peelModel, domainTrees, wTree⟩ := queryPeelResult false n.val treeW peelW
    let A := { captureArenas { s with t := ck'.en.t } with nodes := L.nodes, levels := L.srcLevels }
    have modelDomains := queryReturnedDomainsToModel (nd := hnd) keys rows envEq coupled pred hinv aligned
      (A := A) rfl rfl (domains A rfl rfl) domainTrees
    have readT := queryTypedToModel (nd := hnd) keys rows envEq coupled pred hinv aligned wTree typedT
    have readX := queryTypedToModel (nd := hnd) keys rows envEq coupled pred hinv aligned bodyTree typedX
    dsimp only [L, predLogicalWorld, ΞH] at modelDomains readT readX
    rw [queryTeleCastCancel eq, querySortCast] at readT
    rw [queryTeleCastCancel eq] at modelDomains
    rw [querySubstCast, queryTeleCastCancel eq] at readX
    exact ⟨domainsTm, wTm, eq ▸ x, eq ▸ T, eq ▸ u, peelModel, modelDomains, readT, readX, readT.2.1, readX.2.1⟩

/-- Per-arm soundness of `parse.query.answer` on `.DefEq a b`: `open` + `Checker.defeq`
establishes `Model.Answers k.entries (.defEq ps aTm bTm n) (.flag b)`. Proof route: `Check.is_def_eq_under_sound`
(`Check/Query`) in the world `HostBridge.query_worldAgreesC_of_pred` gives. -/
theorem query_answer_defeq_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {t : term.Terms} {st : nbe.Store} {kn : nbe.Known}
    {ck ck' : check.Checker} {a b : U32} {n : Usize} {res : Bool}
    {ps : List Model.Name} {aTm bTm : Model.Term}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k) (hquiesc : s.jobs.val = [])
    (hps : List.Forall₂ (DenotesName s) params.val ps) (hnd : ps.Nodup)
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (hstate : QueryState g.rows s.env kn t st)
    (hext : TermArenasExtend s.t.scope t.scope ∧ ArenaExtends s.t.u.levels t.u.levels)
    (hdenA : DenotesTerm s a aTm) (hdenB : DenotesTerm s b bTm)
    (hnoFreeA : scope_backend.Storage.has_free_at s.t.scope a = .ok false)
    (hnoFreeB : scope_backend.Storage.has_free_at s.t.scope b = .ok false)
    (hlit : (HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) a ∨
      HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) b) → s.string_package = true)
    (hpass : QueryPass s.env params (.DefEq a b) n t st ck (.Ok (.DefEq res)) ck' none) :
    Model.Answers k.entries (.defEq ps aTm bTm n.val) (.flag res) := by
  unfold Model.Answers
  intro P pred
  refine ⟨hnd, ?_⟩
  intro bindersA bodyA peelA m Ξ readTele wf
  cases res with
  | false => trivial
  | true =>
    dsimp only [Model.Query.params, Model.Query.n, Model.Query.arg1] at peelA Ξ ⊢
    intro bindersB bodyB peelB x y T readA readB tyA tyB
    obtain ⟨opened, ls, bs, ra, rb, openRun, bodies, defeqRun, sem⟩ :=
      defeq_pass_sound nativeAuthorizedFrame hpass (g := queryGen s hrep.2.2.1.core.keys) (rows := g.rows) (kn := kn)
    obtain ⟨G, storeInv⟩ := hstate.inv
    obtain ⟨envEq, ctx, known, nodes, levels, _, store, levelWF, inst, Δ, sound⟩ :=
      sem G hstate.store hstate.levels hstate.inst hstate.env hkn
        (hstate.nat authorizedNatReserved ck.en hkn) storeInv
        (queryOperandBound hstate.store hext.1 hdenA) (queryOperandBound hstate.store hext.1 hdenB)
    obtain ⟨grow, envOK, coupled⟩ := queryPassCoupled hrep hkn hstate hext envEq ctx known store nodes levels pred
    let keys := hrep.2.2.1.core.keys
    let rows := hrep.2.2.2.1
    let ndH := queryParamHandlesNodup hps hnd
    let L := predLogicalWorld P .id (engineWorld opened.en) (queryGen s keys) (queryDecodeName s)
      (Model.logical k.entries) coupled.decodeInj params.val ndH false false
    have agrees : Layered.Nbe.WorldAgreesC (engineWorld opened.en) (queryGen s keys) (fun _ => True) L :=
      queryAgree rows envEq coupled pred hinv
        (queryPassNative keys rows envEq ctx known hkn hstate nodes store levelWF inst envOK coupled pred hinv)
    have aligned : List.Forall₂ (fun h nm => queryDecodeName s h = some nm) params.val ps :=
      hps.imp (fun _ _ h => queryDecodeName_of h)
    let eq := aligned.length_eq
    let ΞH : LocalTele P.ζ params.val.length n.val m := eq.symm ▸ Ξ
    have treeA := queryTermTree (en := opened.en) rfl (hdenA.mono grow)
    have treeB := queryTermTree (en := opened.en) rfl (hdenB.mono grow)
    obtain ⟨rawA, rawBodyA, rawPeelA, binderTrees, bodyTreeA⟩ := queryPeelBinders n.val treeA peelA
    obtain ⟨rawB, rawBodyB, rawPeelB, _, bodyTreeB⟩ := queryPeelBinders n.val treeB peelB
    have tele : PeelTeleReads L rawA ΞH :=
      queryPeelToDAG keys rows envEq coupled pred hinv aligned readTele binderTrees
    have wfH : LocalTeleWF P.E ΞH := queryTeleWF eq.symm wf
    have rA := queryReadWithProj (ndH := ndH) keys rows envEq coupled pred hinv aligned bodyTreeA
      (Ξ := ΞH) (x := eq.symm ▸ x) (by rwa [queryTeleCastCancel eq, expr_cast_cancel eq])
    have rB := queryReadWithProj (ndH := ndH) keys rows envEq coupled pred hinv aligned bodyTreeB
      (Ξ := ΞH) (x := eq.symm ▸ y) (by rwa [queryTeleCastCancel eq, expr_cast_cancel eq])
    have equal := sound L (agrees.of_sub (fun _ _ => trivial)) rawA rawBodyA rawPeelA m ΞH tele wfH
      rawB rawBodyB rawPeelB _ _ _ rA.1 rA.2 rB.1 rB.2
      (queryTypingCast eq.symm tyA) (queryTypingCast eq.symm tyB)
    have castBack := queryDefeqCast eq equal
    dsimp only [ΞH, L, predLogicalWorld] at castBack
    rwa [queryTeleCastCancel eq, expr_cast_cancel eq, expr_cast_cancel eq, expr_cast_cancel eq] at castBack

end AnswerSoundness

private theorem queryAnswerKind {ck ck' : check.Checker} {q : parse.query.Query}
    {n : Usize} {ans : parse.query.Answer}
    (run : parse.query.answer ck q n = .ok (.Ok ans, ck')) :
    match q, ans with
    | .Whnf _, .Term _ | .Infer _, .Term _ | .DefEq _ _, .DefEq _ => True
    | _, _ => False := by
  cases q <;> simp only [parse.query.answer, lift, bind_ok] at run <;> unwind run
  all_goals
    obtain ⟨eq, _⟩ := Prod.mk.inj (Result.ok_injective run)
    cases eq <;> trivial

/-- Soundness of `parse.query.answer` on `.Ok ans` when `wanted = none`: 3-arm dispatch to
`query_answer_{whnf,infer,defeq}_sound`. -/
theorem query_answer_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {t : term.Terms} {st : nbe.Store} {kn : nbe.Known}
    {ck ck' : check.Checker} {q : parse.query.Query} {n : Usize}
    {mq : Model.Query} {ans : parse.query.Answer} {mans : Model.QueryAnswer}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k) (hquiesc : s.jobs.val = [])
    (hps : List.Forall₂ (DenotesName s) params.val mq.params) (hnd : mq.params.Nodup)
    (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (hstate : QueryState g.rows s.env kn t st)
    (hext : TermArenasExtend s.t.scope t.scope ∧ ArenaExtends s.t.u.levels t.u.levels)
    (hq : match q, mq with
      | .Whnf e, .whnf _ tm m => DenotesTerm s e tm ∧ m = n.val
      | .Infer e, .infer _ tm m => DenotesTerm s e tm ∧ m = n.val
      | .DefEq a b, .defEq _ ta tb m => DenotesTerm s a ta ∧ DenotesTerm s b tb ∧ m = n.val
      | _, _ => False)
    (hnoFree : match q with
      | .Whnf e | .Infer e => scope_backend.Storage.has_free_at s.t.scope e = .ok false
      | .DefEq a b =>
          scope_backend.Storage.has_free_at s.t.scope a = .ok false ∧
          scope_backend.Storage.has_free_at s.t.scope b = .ok false)
    (hlit : match q with
      | .Whnf e | .Infer e =>
          HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) e → s.string_package = true
      | .DefEq a b =>
          (HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) a ∨
           HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) b) → s.string_package = true)
    (hpass : QueryPass s.env params q n t st ck (.Ok ans) ck' none)
    (hdenAns : match ans, mans with
      | .Term e, .term tm => DenotesTerm { s with t := ck'.en.t } e tm
      | .DefEq b, .flag b' => b = b'
      | _, _ => False) :
    Model.Answers k.entries mq mans := by
  have kind := queryAnswerKind hpass.2.1
  cases q <;> cases mq <;> cases ans <;> cases mans <;> try contradiction
  case Whnf.whnf.Term.term =>
    obtain ⟨den, rfl⟩ := hq
    exact query_answer_whnf_sound hrep hinv hquiesc hps hnd hkn hstate hext den hnoFree hlit hpass hdenAns
  case Infer.infer.Term.term =>
    obtain ⟨den, rfl⟩ := hq
    exact query_answer_infer_sound hrep hinv hquiesc hps hnd hkn hstate hext den hnoFree hlit hpass hdenAns
  case DefEq.defEq.DefEq.flag =>
    obtain ⟨da, db, rfl⟩ := hq
    obtain ⟨fa, fb⟩ := hnoFree
    cases hdenAns
    exact query_answer_defeq_sound hrep hinv hquiesc hps hnd hkn hstate hext da db fa fb hlit hpass

section QueryBacking

local macro "query_key_return " h:ident : tactic => `(tactic| (
  subst_pairs
  cases Result.ok_injective $h:ident
  simp_all only [NamesKey.of, NamesKey.mk.injEq, and_self]))

private theorem queryReduceKey {ck ck' : check.Checker} {e : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (run : check.Checker.reduce ck e = .ok (r, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  unfold check.Checker.reduce at run
  wind_using run [engine_eval_term_keeps_key, engine_weak_head_keeps_key, engine_read_back_keeps_key]
  all_goals query_key_return run

private theorem queryInferKey {ck ck' : check.Checker} {e : U32} {checked : Bool}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (run : check.Checker.infer ck e checked = .ok (r, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  unfold check.Checker.infer at run
  wind_using run [engine_infer_term_keeps_key, engine_read_back_keeps_key]
  all_goals query_key_return run

private theorem queryDefEqKey {ck ck' : check.Checker} {a b : U32}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (run : check.Checker.defeq ck a b = .ok (r, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  unfold check.Checker.defeq at run
  wind_using run [engine_eval_term_keeps_key, engine_types_agree_keeps_key]
  all_goals query_key_return run

private theorem queryCheckerLocalKey {ck ck' : check.Checker} {ty e : U32} {value binder : Option U32}
    (run : check.Checker.local ck ty value binder = .ok (e, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  unfold check.Checker.local nbe.Engine.push_local at run
  wind_using run []
  all_goals query_key_return run

private def queryOpenInnerChecker :
    (error_ast.Error error.Diagnostic × check.Checker) ⊕ (check.Checker × alloc.vec.Vec U32 × U32) →
      check.Checker
  | .inl out => out.2
  | .inr out => out.1

private theorem queryOpenInnerKey (n q : Usize) :
    ∀ (ck : check.Checker) (locals : alloc.vec.Vec U32) (e : U32) (i : Usize) (out),
      parse.query.open_loop0_loop0 ck n locals q e i = .ok out →
        NamesKey.of (queryOpenInnerChecker out).en = NamesKey.of ck.en := by
  partial_induct parse.query.open_loop0_loop0
  intro loop ih ck locals e i out h
  by_cases inRange : i < n
  · simp only [inRange, ↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
    obtain ⟨node, readNode, h⟩ := bind_eq_ok h
    obtain ⟨step, call, h⟩ := bind_eq_ok h
    have backing : (match step with | .inl out => NamesKey.of out.1.en | .inr out => NamesKey.of out.2.en) =
        NamesKey.of ck.en := by
      cases node
      case Lam ty body =>
        by_cases first : q = 0#usize
        · simp only [first, ↓reduceIte] at call
          peel call as ⟨sub, substType⟩
          obtain ⟨dom, t⟩ := sub
          peel call as ⟨added, addLocal⟩
          obtain ⟨f, ck2⟩ := added
          peel call as ⟨ls, _ignored⟩
          cases Result.ok_injective call
          have kept := queryCheckerLocalKey addLocal
          exact kept
        · simp only [first, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at call
          cases Result.ok_injective call
          rfl
      case Let ty rhs body =>
        by_cases first : q = 0#usize
        · simp only [first, ↓reduceIte] at call
          peel call as ⟨sub, substType⟩
          obtain ⟨dom, t⟩ := sub
          peel call as ⟨sub, substValue⟩
          obtain ⟨value, t1⟩ := sub
          peel call as ⟨added, addLocal⟩
          obtain ⟨f, ck2⟩ := added
          peel call as ⟨ls, _ignored⟩
          cases Result.ok_injective call
          have kept := queryCheckerLocalKey addLocal
          exact kept
        · simp only [first, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at call
          cases Result.ok_injective call
          rfl
      all_goals
        iterate 6 peel call as ⟨discard, _ignored⟩
        cases Result.ok_injective call
        rfl
    cases step with
    | inl state =>
      obtain ⟨ck1, ls, body⟩ := state
      exact (ih ck1 ls body _ out h).trans backing
    | inr err =>
      cases Result.ok_injective h
      exact backing
  · simp only [inRange, ↓reduceIte] at h
    cases Result.ok_injective h
    rfl

private theorem queryOpenKey {ck ck' : check.Checker} {args : Slice U32} {n : Usize} {r}
    (run : parse.query.open ck args n = .ok (r, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  have outer (n : Usize) :
      ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)) (ck : check.Checker)
        (locals bodies : alloc.vec.Vec U32) (out),
        parse.query.open_loop0 iter ck n locals bodies = .ok out → NamesKey.of out.2.en = NamesKey.of ck.en := by
    partial_induct parse.query.open_loop0
    intro loop ih iter ck locals bodies out h
    peel h as ⟨read, _ignored⟩
    obtain ⟨next, iter'⟩ := read
    cases next with
    | none =>
      cases Result.ok_injective h
      rfl
    | some index =>
      obtain ⟨q, id⟩ := index
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      peel h as ⟨step, inner⟩
      have innerBacking := queryOpenInnerKey n q ck locals id _ step inner
      cases step with
      | inl err =>
        obtain ⟨_, _⟩ := err
        cases Result.ok_injective h
        exact innerBacking
      | inr state =>
        obtain ⟨ck1, ls, t⟩ := state
        peel h as ⟨built, subst⟩
        obtain ⟨e, terms⟩ := built
        peel h as ⟨bs, _ignored⟩
        exact (ih iter' { ck1 with en := { ck1.en with t := terms } } ls bs out h).trans innerBacking
  unfold parse.query.open at run
  peel run as ⟨i, _ignored⟩
  peel run as ⟨it, _ignored⟩
  exact outer n it ck _ _ _ run

private theorem queryBindKey {ck ck' : check.Checker} {args : Slice U32} {b w : U32} {useLam : Bool}
    (run : check.Checker.bind ck args b useLam = .ok (w, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  unfold check.Checker.bind at run
  wind_using run []
  all_goals query_key_return run

private theorem queryAnswerKey {ck ck' : check.Checker} {q : parse.query.Query} {n : Usize} {r}
    (run : parse.query.answer ck q n = .ok (r, ck')) : NamesKey.of ck'.en = NamesKey.of ck.en := by
  cases q <;> simp only [parse.query.answer, lift, bind_ok] at run <;>
    wind_using run [queryOpenKey, queryReduceKey, queryInferKey, queryDefEqKey, queryBindKey]
  all_goals query_key_return run

private theorem queryBackingRefl (t : term.Terms) : TermsBackingKept t t := by
  simp [TermsBackingKept]

/-! Universe substitution and rebinding update term caches and append to the arenas. -/

private def UniverseBacking (a : verified_arena.Arena level_ast.Univ)
    (h : verified_interner.Interner level_ast.Univ U32) (b : verified_arena.Arena level_ast.Univ)
    (k : verified_interner.Interner level_ast.Univ U32) : Prop :=
  b.leases = a.leases ∧ b.base = a.base ∧ k.leases = h.leases ∧ k.base.flat.isNone = h.base.flat.isNone

private theorem UniverseBacking.refl (a : verified_arena.Arena level_ast.Univ)
    (h : verified_interner.Interner level_ast.Univ U32) : UniverseBacking a h a h :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem UniverseBacking.trans {a b c : verified_arena.Arena level_ast.Univ}
    {h j k : verified_interner.Interner level_ast.Univ U32}
    (ab : UniverseBacking a h b j) (bc : UniverseBacking b j c k) : UniverseBacking a h c k := by
  obtain ⟨a1, a2, a3, a4⟩ := ab
  obtain ⟨b1, b2, b3, b4⟩ := bc
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4⟩

private theorem terms_backing_of_universes {t t' : term.Terms}
    (keep : UniverseBacking t.u.levels t.u.map t'.u.levels t'.u.map)
    (scope : t'.scope = t.scope) : TermsBackingKept t t' := by
  obtain ⟨levelLease, levelBase, mapLease, mapFlat⟩ := keep
  unfold TermsBackingKept
  simp only [scope, levelLease, levelBase, mapLease, mapFlat, and_self]

private theorem backing_of_store_eq {a b : term.Terms}
    (scope : b.scope = a.scope) (levels : b.u = a.u) : TermsBackingKept a b := by
  simp [TermsBackingKept, scope, levels]

open Lean Elab Tactic Meta in
local elab "chain_term_backing" : tactic => withMainContext do
  let goal ← getMainGoal
  let type := (← instantiateMVars (← goal.getType)).consumeMData
  unless type.isAppOfArity ``TermsBackingKept 2 do
    throwError "expected a term backing goal, got {type}"
  let #[src, dst] := type.getAppArgs | throwError "expected endpoints"
  let mut facts := #[]
  for d in ← getLCtx do
    let ty := (← instantiateMVars d.type).consumeMData
    if ty.isAppOfArity ``TermsBackingKept 2 then
      let args := ty.getAppArgs
      facts := facts.push (args[0]!, args[1]!, d.toExpr)
  let bridge (a b : Expr) : MetaM (Option Expr) := do
    let ascope ← mkAppM ``term.Terms.scope #[a]
    let bscope ← mkAppM ``term.Terms.scope #[b]
    let au ← mkAppM ``term.Terms.u #[a]
    let bu ← mkAppM ``term.Terms.u #[b]
    let sameScope ← withReducible (isDefEq ascope bscope)
    let sameUniverses ← withReducible (isDefEq au bu)
    if sameScope && sameUniverses then
      return some (← mkAppOptM ``backing_of_store_eq #[some a, some b,
        some (← mkEqRefl ascope), some (← mkEqRefl au)])
    return none
  let rec search (src : Expr) (used : Array Expr) (fuel : Nat) : MetaM (Option Expr) := do
    if let some proof ← bridge src dst then return some proof
    match fuel with
    | 0 => return none
    | fuel + 1 =>
      for (a, b, step) in facts do
        if !used.contains step then
          if let some head ← bridge src a then
            if let some tail ← search b (used.push step) fuel then
              let middle ← mkAppM ``TermsBackingKept.trans #[head, step]
              return some (← mkAppM ``TermsBackingKept.trans #[middle, tail])
      return none
  let some proof ← search src #[] facts.size | throwError "the recorded calls do not connect {src} to {dst}"
  goal.assign proof
  replaceMainGoal []

local macro "term_backing_return " h:ident : tactic => `(tactic| (
  subst_pairs
  cases Result.ok_injective $h:ident
  chain_term_backing))

private theorem max_level_backing {a h x y o b k} (call : verified_level_store.make_max a h x y = Result.ok (o, b, k)) :
    UniverseBacking a h b k := by
  unfold verified_level_store.make_max at call
  repeat' split at call
  all_goals first | exact level_intern_backing call | cases Result.ok_injective call; exact UniverseBacking.refl _ _

private theorem imax_level_backing {a h x y o b k} (call : verified_level_store.make_imax a h x y = Result.ok (o, b, k)) :
    UniverseBacking a h b k := by
  unfold verified_level_store.make_imax at call
  repeat' split at call
  all_goals try (cases Result.ok_injective call; exact UniverseBacking.refl _ _)
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · exact max_level_backing call
  · exact level_intern_backing call

private theorem level_substitute_backing (ps us : Slice U32) : ∀ a h i out,
    verified_level_subst.substitute a h i ps us = Result.ok out → UniverseBacking a h out.2.1 out.2.2 := by
  partial_induct verified_level_subst.substitute
  intro sub ih a h i out call
  rcases out with ⟨o, b, k⟩
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨node, _, call⟩ := bind_eq_ok call
  obtain ⟨path, choose, call⟩ := bind_eq_ok call
  cases node with
  | Zero => cases Result.ok_injective choose; cases Result.ok_injective call; exact UniverseBacking.refl _ _
  | Param n =>
    obtain ⟨v, _, choose⟩ := bind_eq_ok choose
    cases v <;> cases Result.ok_injective choose <;> cases Result.ok_injective call <;> exact UniverseBacking.refl _ _
  | Succ j =>
    obtain ⟨⟨idx, a1, h1⟩, left, choose⟩ := bind_eq_ok choose
    cases idx with
    | none => cases Result.ok_injective choose; cases Result.ok_injective call; exact ih _ _ _ _ left
    | some v =>
      obtain ⟨⟨_, _, _⟩, intern, choose⟩ := bind_eq_ok choose
      cases Result.ok_injective choose
      cases Result.ok_injective call
      exact (ih _ _ _ _ left).trans (level_intern_backing intern)
  | Max x y | IMax x y =>
    cases Result.ok_injective choose
    obtain ⟨⟨v, a1, h1⟩, left, call⟩ := bind_eq_ok call
    have first := ih _ _ _ _ left
    cases v with
    | none => cases Result.ok_injective call; exact first
    | some u =>
      obtain ⟨⟨w, a2, h2⟩, right, call⟩ := bind_eq_ok call
      have both := first.trans (ih _ _ _ _ right)
      cases w with
      | none => cases Result.ok_injective call; exact both
      | some v => first | exact both.trans (max_level_backing call) | exact both.trans (imax_level_backing call)

private theorem subst_level_backing {t b e ps us i} (call : term.Terms.subst_level t e ps us = Result.ok (i, b)) :
    TermsBackingKept t b := by
  unfold term.Terms.subst_level at call
  obtain ⟨⟨_, _⟩, sub, call⟩ := bind_eq_ok call
  unfold term.Universes.subst_level at sub
  dsimp only at sub
  split at sub
  · obtain ⟨⟨_, _, _⟩, run, sub⟩ := bind_eq_ok sub
    obtain ⟨_, _, sub⟩ := bind_eq_ok sub
    cases Result.ok_injective sub
    cases Result.ok_injective call
    exact terms_backing_of_universes (level_substitute_backing _ _ _ _ _ _ run) rfl
  · obtain ⟨_, _, sub⟩ := bind_eq_ok sub
    exact (fail_not_ok sub).elim

private theorem subst_level_backing' {t : term.Terms} {e : U32} {ps us : Slice U32} {r : U32 × term.Terms}
    (call : term.Terms.subst_level t e ps us = Result.ok r) : TermsBackingKept t r.2 :=
  subst_level_backing (i := r.1) call

private theorem subst_levels_loop_backing (ps us : Slice U32) :
    ∀ iter t v (out : term.Terms × alloc.vec.Vec U32),
      term.Terms.instantiate_levels.subst_levels_loop ps us iter t v = Result.ok out →
      TermsBackingKept t out.1 := by
  partial_induct term.Terms.instantiate_levels.subst_levels_loop
  intro loop ih iter t v out call
  obtain ⟨⟨arg, next⟩, _, call⟩ := bind_eq_ok call
  cases arg with
  | none => cases Result.ok_injective call; exact queryBackingRefl _
  | some l =>
    obtain ⟨⟨i, t'⟩, sub, call⟩ := bind_eq_ok call
    obtain ⟨v', _, call⟩ := bind_eq_ok call
    exact (subst_level_backing sub).trans (ih next t' v' out call)

private theorem subst_levels_backing {t : term.Terms} {ls ps us : Slice U32}
    {r : expr_ast.universe_args.UniverseArgs × term.Terms}
    (call : term.Terms.instantiate_levels.subst_levels t ls ps us = Result.ok r) : TermsBackingKept t r.2 := by
  unfold term.Terms.instantiate_levels.subst_levels at call
  obtain ⟨iter, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨t1, v1⟩, loop, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact subst_levels_loop_backing ps us iter t _ (t1, v1) loop

private theorem term_node_arena_backing' {t : term.Terms} {nd : expr_ast.Node} {r : U32 × term.Terms}
    (call : term.Terms.node t nd = Result.ok r) : TermsBackingKept t r.2 :=
  (terms_node_backing (e := r.1) call).2

private theorem instantiate_go_backing (ps us : Slice U32) :
    ∀ t e cache (out : U32 × term.Terms × InstMap),
      term.Terms.instantiate_levels.go t e ps us cache = Result.ok out →
      TermsBackingKept t out.2.1 := by
  partial_induct term.Terms.instantiate_levels.go
  intro go ih t e cache out h
  unwind h using [subst_level_backing', subst_levels_backing, term_node_arena_backing']
  all_goals steps_with (ih _ _ _ _)
  all_goals term_backing_return h

private theorem instantiate_go_backing' {t : term.Terms} {e : U32} {ps us : Slice U32} {cache : InstMap}
    {out : U32 × term.Terms × InstMap}
    (call : term.Terms.instantiate_levels.go t e ps us cache = Result.ok out) : TermsBackingKept t out.2.1 :=
  instantiate_go_backing ps us t e cache out call

theorem terms_instantiate_levels_backing {a b : term.Terms} {e i : U32} {ps us : Slice U32}
    (call : term.Terms.instantiate_levels a e ps us = Result.ok (i, b)) :
    TermsBackingKept a b := by
  unfold term.Terms.instantiate_levels at call
  wind_using call [instantiate_go_backing']
  all_goals term_backing_return call



private theorem bind_loop0_backing {self : check.Checker} {e : env.Environment}
    {c : synthetic.Context} {s : nbe.Store} {v : alloc.vec.Vec U32}
    {v1 : alloc.vec.Vec (U32 × Option U32)} {v2 : alloc.vec.Vec (U32 × U32)}
    {t1 t2 : table.Table nbe.V} {v3 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool}
    {k : nbe.Known} {o : Option Bool} {b1 : Bool} {n : nbe.Native} {o1 : Option U32}
    {i2 i3 i4 : U32} {b2 : limits.Budget} {a : nbe.reduction.Admission} {b3 : Bool} {i5 : U32}
    {v4 : alloc.vec.Vec nbe.reduction.Evaluation} {o2 : Option U32} {b4 : Bool}
    {o3 : Option nbe.Failure} {o4 : Option inductive.Gadgets} {lambda : Bool}
    {first last first1 last1 lo : U32} :
    ∀ {iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32)} {t : term.Terms} {body : U32}
      {out : term.Terms × U32},
      (check.Checker.bind_loop0 self iter t e c s v v1 v2 t1 t2 v3 i b k o b1 n o1 i2 i3 i4 b2 a b3
        i5 v4 o2 b4 o3 o4 body lambda first last first1 last1 lo = Result.ok out) →
      TermsBackingKept t out.1 := by
  partial_induct check.Checker.bind_loop0
  intro loop ih iter t body out h
  obtain ⟨⟨next, iter'⟩, _, h⟩ := bind_eq_ok h
  cases next with
  | none =>
    cases Result.ok_injective h
    exact queryBackingRefl _
  | some i =>
    obtain ⟨locals, read, h⟩ := bind_eq_ok h
    unfold nbe.Engine.impl.locals at read
    cases Result.ok_injective read
    simp only [lift, bind_ok] at h
    obtain ⟨⟨ty, val⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨t1, ty'⟩, openDomain, h⟩ := bind_eq_ok h
    have domainBacking : TermsBackingKept t t1 := by
      split at openDomain
      · obtain ⟨⟨e, terms⟩, abstract, openDomain⟩ := bind_eq_ok openDomain
        cases Result.ok_injective openDomain
        exact terms_abstract_range_backing abstract
      · cases Result.ok_injective openDomain
        exact queryBackingRefl _
    obtain ⟨nd, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨e, t2⟩, built, h⟩ := bind_eq_ok h
    exact domainBacking.trans ((terms_node_backing built).2.trans (ih h))

private theorem bind_loop1_backing {self : check.Checker} {e : env.Environment}
    {c : synthetic.Context} {s : nbe.Store} {v : alloc.vec.Vec U32}
    {v1 : alloc.vec.Vec (U32 × Option U32)} {v2 : alloc.vec.Vec (U32 × U32)}
    {t1 t2 : table.Table nbe.V} {v3 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool}
    {k : nbe.Known} {o : Option Bool} {b1 : Bool} {n : nbe.Native} {o1 : Option U32}
    {i2 i3 i4 : U32} {b2 : limits.Budget} {a : nbe.reduction.Admission} {b3 : Bool} {i5 : U32}
    {v4 : alloc.vec.Vec nbe.reduction.Evaluation} {o2 : Option U32} {b4 : Bool}
    {o3 : Option nbe.Failure} {lambda : Bool} :
    ∀ {iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32)} {t : term.Terms} {body : U32}
      {out : term.Terms × U32},
      (check.Checker.bind_loop1 self iter t e c s v v1 v2 t1 t2 v3 i b k o b1 n o1 i2 i3 i4 b2 a b3
        i5 v4 o2 b4 o3 body lambda = Result.ok out) →
      TermsBackingKept t out.1 := by
  partial_induct check.Checker.bind_loop1
  intro loop ih iter t body out h
  obtain ⟨⟨next, iter'⟩, _, h⟩ := bind_eq_ok h
  cases next with
  | none =>
    cases Result.ok_injective h
    exact queryBackingRefl _
  | some var =>
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
    obtain ⟨nv, _, h⟩ := bind_eq_ok h
    cases nv with
    | Free index =>
      obtain ⟨⟨abstracted, t1⟩, abstract, h⟩ := bind_eq_ok h
      have opened : term.Terms.abstract_free t body index 0#u32 = .ok (abstracted, t1) := by
        unfold term.Terms.abstract_free
        exact abstract
      simp only [nbe.Engine.impl.locals, lift, bind_ok] at h
      obtain ⟨⟨ty, val⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨nd, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨e, t2⟩, built, h⟩ := bind_eq_ok h
      exact (terms_abstract_free_backing opened).trans ((terms_node_backing built).2.trans (ih h))
    | _ => simp at h

theorem checker_bind_backing {ck ck' : check.Checker}
    {vars : Slice U32} {body res : U32} {lam : Bool}
    (h : check.Checker.bind ck vars body lam = .ok (res, ck')) : TermsBackingKept ck.en.t ck'.en.t := by
  unfold check.Checker.bind at h
  simp only [lift, bind_ok] at h
  unwind h
  all_goals steps_with bind_loop0_backing
  all_goals steps_with bind_loop1_backing
  all_goals steps_with (fun h => terms_abstract_range_backing h)
  all_goals term_backing_return h

theorem queryExportLevelBacking :
    ∀ (e : nbe.Engine) (l : U32) (out : U32 × nbe.Engine),
      nbe.Engine.export_level e l = .ok out → TermsBackingKept e.t out.2.t := by
  partial_induct nbe.Engine.export_level
  intro go ih e l out run
  peel run as ⟨u, _ignored⟩
  cases u with
  | Zero | Param _ =>
    peel run as ⟨out', step⟩
    obtain ⟨l', t⟩ := out'
    cases Result.ok_injective run
    exact (terms_level_backing step).2
  | Succ _ =>
    peel run as ⟨out', recurse⟩
    obtain ⟨l', en⟩ := out'
    peel run as ⟨done, step⟩
    obtain ⟨l'', t⟩ := done
    cases Result.ok_injective run
    exact (ih _ _ _ recurse).trans (terms_level_backing step).2
  | Max _ _ | IMax _ _ =>
    peel run as ⟨out', left⟩
    obtain ⟨l', en⟩ := out'
    peel run as ⟨out'', right⟩
    obtain ⟨l'', en'⟩ := out''
    peel run as ⟨done, step⟩
    obtain ⟨l''', t⟩ := done
    cases Result.ok_injective run
    exact ((ih _ _ _ left).trans (ih _ _ _ right)).trans (terms_level_backing step).2

private theorem queryQuoteExportLevelsBacking (v : nbe.V) (head : nbe.Head) (sp n : U32)
    (l : nbe.List) (c : nbe.Class) (sp1 n1 : U32) (l1 : nbe.List)
    (env : env.Environment) (ctx : synthetic.Context) :
    ∀ (iter : core.ops.range.Range Usize) (en : nbe.Engine) (levels : alloc.vec.Vec U32)
      (out : nbe.Engine × alloc.vec.Vec U32),
      nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0
        iter v en head sp n l c sp1 n1 l1 levels env ctx = .ok out → TermsBackingKept en.t out.1.t := by
  partial_induct nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0
  intro loop ih iter en levels out h
  peel h as ⟨next, _ignored⟩
  obtain ⟨o, iter'⟩ := next
  cases o with
  | none =>
    cases Result.ok_injective h
    exact queryBackingRefl _
  | some i =>
    peel h as ⟨level, _ignored⟩
    peel h as ⟨exported, hexport⟩
    obtain ⟨l', en'⟩ := exported
    peel h as ⟨entry, _ignored⟩
    obtain ⟨_, back⟩ := entry
    exact (queryExportLevelBacking _ _ _ hexport).trans (ih iter' en' (back l') out h)
private theorem queryBackingOfEqual {a b : term.Terms} (eq : b = a) : TermsBackingKept a b := by
  subst b
  simp [TermsBackingKept]

private theorem queryLamDomainTerms {en out : nbe.Engine} {v : nbe.V} {r : core.result.Result nbe.V nbe.Fail}
    (call : nbe.Engine.lam_domain en v = .ok (r, out)) : out.t = en.t := by
  rw [← Proof.Core.lam_domain.eq_functions] at call
  terms_from_core call

private theorem queryApplyTerms {en out : nbe.Engine} {f x : nbe.V} {r : core.result.Result nbe.V nbe.Fail}
    (call : nbe.Engine.apply en f x = .ok (r, out)) : out.t = en.t := by
  rw [← Proof.Core.apply.eq_functions] at call
  terms_from_core call

private theorem queryInstantiateTerms {en out : nbe.Engine} {f x : nbe.V} {r : core.result.Result nbe.V nbe.Fail}
    (call : nbe.Engine.instantiate en f x = .ok (r, out)) : out.t = en.t := by
  rw [← Proof.Core.instantiate.eq_functions] at call
  terms_from_core call

private theorem queryPushTerms {en out : nbe.Engine} {v : nbe.Val} {idx : nbe.V}
    (call : nbe.Engine.push en v = .ok (idx, out)) : out.t = en.t := by
  unfold nbe.Engine.push at call
  unwind call
  all_goals cases Result.ok_injective call <;> rfl

private theorem queryFreshTerms {en out : nbe.Engine} {level : U32} {ty idx : nbe.V}
    (call : nbe.Engine.fresh en level ty = .ok (idx, out)) : out.t = en.t := by
  unfold nbe.Engine.fresh at call
  wind_using call [queryPushTerms]
  all_goals
    cases Result.ok_injective call
    first | assumption | rfl

private theorem queryFailStrTerms {en out : nbe.Engine} {msg : Str} {f : nbe.Fail}
    (call : nbe.Engine.fail_str en msg = .ok (f, out)) : out.t = en.t := by
  unfold nbe.Engine.fail_str at call
  unwind call
  cases Result.ok_injective call
  rfl

private theorem queryFailDepthTerms {en out : nbe.Engine} {f : nbe.Fail}
    (call : nbe.Engine.fail_depth_limit en = .ok (f, out)) : out.t = en.t := by
  unfold nbe.Engine.fail_depth_limit at call
  unwind call
  cases Result.ok_injective call
  rfl

private theorem queryBinderFailureTerms {en out : nbe.Engine} {d : nbe.V} {f : nbe.Fail}
    (call : nbe.diagnostic.Engine.binder_failure en d = .ok (f, out)) : out.t = en.t := by
  unfold nbe.diagnostic.Engine.binder_failure at call
  unwind call
  all_goals cases Result.ok_injective call <;> rfl

open Leap.Refinement.Fixpoint

private abbrev QuoteBackingResult := core.result.Result U32 nbe.Fail × nbe.Engine

private def quoteSpineOutput : (nbe.Engine × U32) ⊕ QuoteBackingResult → nbe.Engine
  | .inl out => out.1
  | .inr out => out.2

set_option maxHeartbeats 3000000 in
-- The mutual frame unfolds each readback branch and the spine loop.
private theorem quote_terms_backing :
    ∀ en v out, nbe.Engine.quote en v = .ok out → TermsBackingKept en.t out.2.t := by
  let Q : (nbe.Engine → nbe.V → Result QuoteBackingResult) → Prop :=
    fun f => ∀ en v out, f en v = .ok out → TermsBackingKept en.t out.2.t
  let C : (nbe.Engine.quote.closure → nbe.Engine → Result QuoteBackingResult) → Prop :=
    fun f => ∀ v en out, f v en = .ok out → TermsBackingKept en.t out.2.t
  let B : (nbe.Engine → nbe.V → nbe.V → Result QuoteBackingResult) → Prop :=
    fun f => ∀ en v x out, f en v x = .ok out → TermsBackingKept en.t out.2.t
  let L : (core.ops.range.Range Usize → nbe.Engine → U32 → U32 →
      Result ((nbe.Engine × U32) ⊕ QuoteBackingResult)) → Prop :=
    fun f => ∀ iter en e start out, f iter en e start = .ok out → TermsBackingKept en.t (quoteSpineOutput out).t
  refine nbe.Engine.quote.fixpoint_induct Q C B L
    (by unfold Q; admissible_call_eq_ok) (by unfold C; admissible_call_eq_ok)
    (by unfold B; admissible_call_eq_ok) (by unfold L; admissible_call_eq_ok) ?_ ?_ ?_ ?_
  · intro call ih en v out h
    unfold nbe.Engine.guarded at h
    simp only [lift, bind_ok] at h
    split at h
    · peel h as ⟨failure, hfail⟩
      obtain ⟨f, en'⟩ := failure
      cases Result.ok_injective h
      have kept := queryFailDepthTerms hfail
      exact queryBackingOfEqual kept
    · peel h as ⟨called, hcall⟩
      obtain ⟨r, en'⟩ := called
      cases Result.ok_injective h
      have kept := ih v _ (r, en') hcall
      exact kept
  · intro quote body loop ihQuote ihBody ihLoop v en out h
    peel h as ⟨view, _ignored⟩
    peel h as ⟨val, _ignored⟩
    cases val with
    | Neutral head sp =>
      obtain ⟨step, hstep, h⟩ := bind_eq_ok h
      have stepBacking : match step with
          | .inl (en', _, _, _) => TermsBackingKept en.t en'.t
          | .inr pair => TermsBackingKept en.t pair.2.t := by
        cases head with
        | Var level ty =>
          simp only at hstep
          peel hstep as ⟨branch, hbranch⟩
          · peel hstep as ⟨failed, hfail⟩
            obtain ⟨f, en'⟩ := failed
            cases Result.ok_injective hstep
            exact queryBackingOfEqual (queryFailStrTerms hfail)
          · peel hstep as ⟨built, hnode⟩
            obtain ⟨e, t⟩ := built
            cases Result.ok_injective hstep
            exact (terms_node_backing hnode).2
        | Local id =>
          peel hstep as ⟨li, _ignored⟩
          peel hstep as ⟨built, hnode⟩
          obtain ⟨e, t⟩ := built
          cases Result.ok_injective hstep
          exact (terms_node_backing hnode).2
        | Proj n i base =>
          peel hstep as ⟨quoted, hquote⟩
          obtain ⟨r, en'⟩ := quoted
          have hq := ihQuote en base (r, en') hquote
          cases r with
          | Err _ =>
            cases Result.ok_injective hstep
            exact hq
          | Ok e =>
            peel hstep as ⟨built, hnode⟩
            obtain ⟨e', t⟩ := built
            cases Result.ok_injective hstep
            exact hq.trans (terms_node_backing hnode).2
        | Const n ls cls =>
          peel hstep as ⟨view', _ignored⟩
          peel hstep as ⟨slice, _ignored⟩
          peel hstep as ⟨levels, _ignored⟩
          peel hstep as ⟨exported, hexport⟩
          obtain ⟨en', levels'⟩ := exported
          have backing := queryQuoteExportLevelsBacking _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hexport
          peel hstep as ⟨built, hconst⟩
          obtain ⟨e, t⟩ := built
          cases Result.ok_injective hstep
          unfold term.Terms.constant at hconst
          peel hconst as ⟨args, _ignored⟩
          exact backing.trans (terms_node_backing hconst).2
      cases step with
      | inr pair =>
        cases Result.ok_injective h
        exact stepBacking
      | inl state =>
        obtain ⟨en', head', sp', e⟩ := state
        peel h as ⟨spine, _ignored⟩
        peel h as ⟨result, hloop⟩
        have hresult := ihLoop _ en' e spine.start result hloop
        cases result with
        | inl finished =>
          obtain ⟨en'', e'⟩ := finished
          cases Result.ok_injective h
          exact stepBacking.trans hresult
        | inr pair =>
          cases Result.ok_injective h
          exact stepBacking.trans hresult
    | «Sort» l =>
      peel h as ⟨exported, hexport⟩
      obtain ⟨l', en'⟩ := exported
      peel h as ⟨built, hnode⟩
      obtain ⟨e, t⟩ := built
      cases Result.ok_injective h
      exact (queryExportLevelBacking _ _ _ hexport).trans (terms_node_backing hnode).2
    | Nat n =>
      peel h as ⟨a, _ignored⟩
      peel h as ⟨built, hnode⟩
      obtain ⟨e, t⟩ := built
      cases Result.ok_injective h
      exact (terms_node_backing hnode).2
    | Str e =>
      cases Result.ok_injective h
      exact queryBackingOfEqual rfl
    | Unused =>
      peel h as ⟨failed, hfail⟩
      obtain ⟨f, en'⟩ := failed
      cases Result.ok_injective h
      exact queryBackingOfEqual (queryFailStrTerms hfail)
    | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ =>
      peel h as ⟨domain, hdomain⟩
      obtain ⟨r, en1⟩ := domain
      have dBack := queryBackingOfEqual (queryLamDomainTerms hdomain)
      cases r with
      | Err _ =>
        cases Result.ok_injective h
        exact dBack
      | Ok dom =>
        peel h as ⟨quoted, hquote⟩
        obtain ⟨r, en2⟩ := quoted
        have qBack := dBack.trans (ihQuote en1 dom (r, en2) hquote)
        cases r with
        | Err _ =>
          cases Result.ok_injective h
          exact qBack
        | Ok domExpr =>
          peel h as ⟨fresh, hfresh⟩
          obtain ⟨x, en3⟩ := fresh
          peel h as ⟨quotedBody, hbody⟩
          obtain ⟨r, en4⟩ := quotedBody
          have bodyBack := ihBody _ v x (r, en4) hbody
          have bBack := (qBack.trans (queryBackingOfEqual (queryFreshTerms hfresh))).trans bodyBack
          cases r with
          | Err _ =>
            peel h as ⟨failed, hfail⟩
            obtain ⟨f, en5⟩ := failed
            cases Result.ok_injective h
            have kept := queryBinderFailureTerms hfail
            exact bBack.trans (queryBackingOfEqual kept)
          | Ok bodyExpr =>
            peel h as ⟨view', _ignored⟩
            peel h as ⟨val', _ignored⟩
            cases val' <;>
              (simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at h
               peel h as ⟨built, hnode⟩
               obtain ⟨e, t⟩ := built
               cases Result.ok_injective h
               exact bBack.trans (terms_node_backing hnode).2)
  · intro quote ih en v x out h
    peel h as ⟨view, _ignored⟩
    peel h as ⟨val, _ignored⟩
    cases val <;>
      (simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at h
       peel h as ⟨called, hcall⟩
       obtain ⟨r, en'⟩ := called
       have kept : en'.t = en.t := by first | exact queryApplyTerms hcall | exact queryInstantiateTerms hcall
       cases r with
       | Err _ =>
         cases Result.ok_injective h
         exact queryBackingOfEqual kept
       | Ok v' => exact (queryBackingOfEqual kept).trans (ih en' v' out h))
  · intro quote loop ihQuote ihLoop iter en e start out h
    peel h as ⟨next, _ignored⟩
    obtain ⟨o, iter'⟩ := next
    cases o with
    | none =>
      cases Result.ok_injective h
      exact queryBackingOfEqual rfl
    | some i =>
      peel h as ⟨arg, _ignored⟩
      peel h as ⟨quoted, hquote⟩
      obtain ⟨r, en'⟩ := quoted
      have hq := ihQuote en arg (r, en') hquote
      cases r with
      | Err _ =>
        cases Result.ok_injective h
        exact hq
      | Ok a =>
        peel h as ⟨built, happ⟩
        obtain ⟨e', t⟩ := built
        exact (hq.trans (terms_node_backing happ).2).trans (ihLoop iter' _ e' start out h)

private theorem queryPushLocalTerms {en en' : nbe.Engine} {ty i : U32} {value : Option U32}
    (call : nbe.Engine.push_local en ty value = .ok (i, en')) :
    en'.t = en.t := by
  unfold nbe.Engine.push_local at call
  unwind call
  cases Result.ok_injective call
  rfl

theorem queryCheckerLocalBacking {ck ck' : check.Checker} {ty e : U32} {value binder : Option U32}
    (run : check.Checker.local ck ty value binder = .ok (e, ck')) : TermsBackingKept ck.en.t ck'.en.t := by
  unfold check.Checker.local at run
  peel run as ⟨step, pushed⟩
  obtain ⟨i, en⟩ := step
  have eq := queryPushLocalTerms pushed
  cases binder
  · peel run as ⟨built, node⟩
    obtain ⟨e, t⟩ := built
    cases Result.ok_injective run
    exact eq ▸ (terms_node_backing node).2
  · peel run as ⟨locals, _ignored⟩
    peel run as ⟨built, node⟩
    obtain ⟨e, t⟩ := built
    cases Result.ok_injective run
    exact eq ▸ (terms_node_backing node).2

private theorem queryOpenInnerBacking (n q : Usize) :
    ∀ (ck : check.Checker) (locals : alloc.vec.Vec U32) (e : U32) (i : Usize) (out),
      parse.query.open_loop0_loop0 ck n locals q e i = .ok out →
        TermsBackingKept ck.en.t (queryOpenInnerChecker out).en.t := by
  partial_induct parse.query.open_loop0_loop0
  intro loop ih ck locals e i out h
  by_cases inRange : i < n
  · simp only [inRange, ↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
    obtain ⟨node, readNode, h⟩ := bind_eq_ok h
    obtain ⟨step, call, h⟩ := bind_eq_ok h
    have backing : TermsBackingKept ck.en.t (match step with | .inl out => out.1.en.t | .inr out => out.2.en.t) := by
      cases node
      case Lam ty body =>
        by_cases first : q = 0#usize
        · simp only [first, ↓reduceIte] at call
          peel call as ⟨sub, substType⟩
          obtain ⟨dom, t⟩ := sub
          peel call as ⟨added, addLocal⟩
          obtain ⟨f, ck2⟩ := added
          peel call as ⟨ls, _ignored⟩
          cases Result.ok_injective call
          exact (terms_subst_many_backing substType).trans (queryCheckerLocalBacking addLocal)
        · simp only [first, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at call
          cases Result.ok_injective call
          exact queryBackingRefl _
      case Let ty rhs body =>
        by_cases first : q = 0#usize
        · simp only [first, ↓reduceIte] at call
          peel call as ⟨sub, substType⟩
          obtain ⟨dom, t⟩ := sub
          peel call as ⟨sub, substValue⟩
          obtain ⟨value, t1⟩ := sub
          peel call as ⟨added, addLocal⟩
          obtain ⟨f, ck2⟩ := added
          peel call as ⟨ls, _ignored⟩
          cases Result.ok_injective call
          exact ((terms_subst_many_backing substType).trans (terms_subst_many_backing substValue)).trans
            (queryCheckerLocalBacking addLocal)
        · simp only [first, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at call
          cases Result.ok_injective call
          exact queryBackingRefl _
      all_goals
        iterate 6 peel call as ⟨discard, _ignored⟩
        cases Result.ok_injective call
        exact queryBackingRefl _
    cases step with
    | inl state =>
      obtain ⟨ck1, ls, body⟩ := state
      exact backing.trans (ih ck1 ls body _ out h)
    | inr err =>
      cases Result.ok_injective h
      exact backing
  · simp only [inRange, ↓reduceIte] at h
    cases Result.ok_injective h
    exact queryBackingRefl _

private theorem queryOpenBacking {ck ck' : check.Checker} {args : Slice U32} {n : Usize} {r}
    (run : parse.query.open ck args n = .ok (r, ck')) : TermsBackingKept ck.en.t ck'.en.t := by
  have outer (n : Usize) :
      ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)) (ck : check.Checker)
        (locals bodies : alloc.vec.Vec U32) (out),
        parse.query.open_loop0 iter ck n locals bodies = .ok out → TermsBackingKept ck.en.t out.2.en.t := by
    partial_induct parse.query.open_loop0
    intro loop ih iter ck locals bodies out h
    peel h as ⟨read, _ignored⟩
    obtain ⟨next, iter'⟩ := read
    cases next with
    | none =>
      cases Result.ok_injective h
      exact queryBackingRefl _
    | some index =>
      obtain ⟨q, id⟩ := index
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      peel h as ⟨step, inner⟩
      have innerBacking := queryOpenInnerBacking n q ck locals id _ step inner
      cases step with
      | inl err =>
        obtain ⟨_, _⟩ := err
        cases Result.ok_injective h
        exact innerBacking
      | inr state =>
        obtain ⟨ck1, ls, t⟩ := state
        peel h as ⟨built, subst⟩
        obtain ⟨e, terms⟩ := built
        peel h as ⟨bs, _ignored⟩
        exact (innerBacking.trans (terms_subst_many_backing subst)).trans
          (ih iter' { ck1 with en := { ck1.en with t := terms } } ls bs out h)
  unfold parse.query.open at run
  peel run as ⟨i, _ignored⟩
  peel run as ⟨it, _ignored⟩
  exact outer n it ck _ _ _ run

private theorem queryLookupTerms {en en' : nbe.Engine} {envId : nbe.EnvId} {i : U32}
    {r : core.result.Result nbe.V nbe.Fail}
    (h : nbe.Engine.lookup en envId i = .ok (r, en')) : en'.t = en.t :=
  (nbe.Engine.lookup.terms_kept _ _ _ _ h).2

private theorem queryExactVarsTerms {en en' : nbe.Engine} {envId : nbe.EnvId}
    (h : nbe.Engine.exact_vars en envId = .ok en') : en'.t = en.t :=
  (nbe.Engine.exact_vars.terms_kept _ _ _ h)

private abbrev QueryLevelIter := core.slice.iter.IterMut U32

private theorem queryDiagnosticExport (i e len : U32) (vars : alloc.vec.Vec U32)
    (mentioned : Usize) (values : alloc.vec.Vec U32) (subst : U32)
    (params : alloc.sync.Arc (Slice U32)) (i1 : U32)
    (packed : Slice scope_backend.PackedNode) (extra : Slice (Array U32 2#usize))
    (declMeta : Slice env.DeclMeta) (ev : env.Environment) (ctx : synthetic.Context)
    (packed' : Slice scope_backend.PackedNode) (extra' : Slice (Array U32 2#usize))
    (declMeta' : Slice env.DeclMeta) (ev' : env.Environment) (ctx' : synthetic.Context) :
    ∀ (it : QueryLevelIter) back en out,
      nbe.diagnostic.diagnostic_expr_loop0_loop0 it back en i e len vars mentioned values
        subst params i1 packed extra declMeta ev ctx packed' extra' declMeta' ev' ctx' = .ok out →
      TermsBackingKept en.t out.1.t := by
  partial_induct nbe.diagnostic.diagnostic_expr_loop0_loop0
  intro loop ih it back en out h
  peel h as ⟨step, stepRun⟩
  unfold core.slice.iter.IteratorIterMut.next at stepRun
  split at stepRun
  · cases Result.ok_injective stepRun
    peel h as ⟨exported, exportRun⟩
    obtain ⟨_, en'⟩ := exported
    exact (queryExportLevelBacking _ _ _ exportRun).trans (ih _ _ en' out h)
  · cases Result.ok_injective stepRun
    cases Result.ok_injective h
    exact queryBackingRefl _

private def queryDiagExprOutput :
    (U32 × nbe.Engine) ⊕ (core.result.Result U32 nbe.Fail × nbe.Engine ×
      core.iter.adapters.rev.Rev (core.ops.range.Range U32) ×
      (core.iter.adapters.rev.Rev (core.ops.range.Range U32) →
        core.iter.adapters.rev.Rev (core.ops.range.Range U32))) → nbe.Engine
  | .inl out => out.2
  | .inr out => out.2.1

private theorem queryDiagnosticExprLoop (envId e len : U32) (vars : alloc.vec.Vec U32)
    (packed : Slice scope_backend.PackedNode) (extra : Slice (Array U32 2#usize))
    (declMeta : Slice env.DeclMeta) (ev : env.Environment) (ctx : synthetic.Context) :
    ∀ iter en mentioned values out,
      nbe.diagnostic.diagnostic_expr_loop0 iter en envId e len vars mentioned values
        packed extra declMeta ev ctx = .ok out → TermsBackingKept en.t (queryDiagExprOutput out).t := by
  partial_induct nbe.diagnostic.diagnostic_expr_loop0
  intro loop ih iter en mentioned values out h
  peel h as ⟨step, _ignored⟩
  obtain ⟨o, iter'⟩ := step
  cases o with
  | none =>
    peel h as ⟨envNode, _ignored⟩
    obtain ⟨⟨en1, e1⟩, subst, h⟩ := bind_eq_ok h
    have backing : TermsBackingKept en.t en1.t := by
      peel subst as ⟨branch, _ignored⟩
      · cases Result.ok_injective subst
        exact queryBackingRefl _
      · iterate 5 peel subst as ⟨unused, _ignored⟩
        peel subst as ⟨iterator, iteratorRun⟩
        obtain ⟨it, set⟩ := iterator
        unfold MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
          core.slice.Slice.iter_mut at iteratorRun
        simp only [bind_ok] at iteratorRun
        cases Result.ok_injective iteratorRun
        peel subst as ⟨exported, exportedRun⟩
        obtain ⟨en2, it', set⟩ := exported
        have back := queryDiagnosticExport envId e len vars mentioned values envNode.subst _
          nbe.NONE packed extra declMeta ev ctx en.packed en.extra en.decl_meta en.env en.context
          _ _ _ _ exportedRun
        peel subst as ⟨inst, instRun⟩
        obtain ⟨e2, t⟩ := inst
        cases Result.ok_injective subst
        exact back.trans (terms_instantiate_levels_backing instRun)
    peel h as ⟨sub, subRun⟩
    obtain ⟨e2, t⟩ := sub
    cases Result.ok_injective h
    exact backing.trans (terms_subst_many_backing subRun)
  | some i =>
    obtain ⟨step, stepRun, h⟩ := bind_eq_ok h
    have backing : match step with
        | .inl _ => True
        | .inr (.inl (en', _, _, _)) => TermsBackingKept en.t en'.t
        | .inr (.inr (r, en', _, _)) => TermsBackingKept en.t en'.t := by
      peel stepRun as ⟨branch, _ignored⟩
      · peel stepRun as ⟨var, _ignored⟩
        peel stepRun as ⟨branch, _ignored⟩
        · peel stepRun as ⟨found, findRun⟩
          obtain ⟨r, en'⟩ := found
          have kept := queryLookupTerms findRun
          cases r with
          | Err _ =>
            cases Result.ok_injective stepRun
            exact queryBackingOfEqual kept
          | Ok v =>
            peel stepRun as ⟨quoted, quoteRun⟩
            obtain ⟨r, en''⟩ := quoted
            have back := (queryBackingOfEqual kept).trans (quote_terms_backing _ _ _ quoteRun)
            cases r <;> (cases Result.ok_injective stepRun; exact back)
        · cases Result.ok_injective stepRun
          trivial
      · cases Result.ok_injective stepRun
        trivial
    obtain ⟨next, nextRun, h⟩ := bind_eq_ok h
    have back : match next with
        | .inl (en', _, _, _) => TermsBackingKept en.t en'.t
        | .inr (_, en', _, _) => TermsBackingKept en.t en'.t := by
      cases step with
      | inl iter'' =>
        peel nextRun as ⟨node, nodeRun⟩
        obtain ⟨id, t⟩ := node
        cases Result.ok_injective nextRun
        exact (terms_node_backing nodeRun).2
      | inr step =>
        cases Result.ok_injective nextRun
        cases next <;> exact backing
    cases next with
    | inr refused =>
      obtain ⟨r, en', rest, put⟩ := refused
      cases Result.ok_injective h
      exact back
    | inl state =>
      obtain ⟨en', mentioned', iter'', term⟩ := state
      peel h as ⟨values', _ignored⟩
      exact back.trans (ih iter'' en' mentioned' values' out h)

private theorem queryFailTerms {en en' : nbe.Engine} {T : Type} {convert : core.convert.Into T nbe.Failure} {f : T} {r : nbe.Fail}
    (h : nbe.Engine.fail convert en f = .ok (r, en')) : en'.t = en.t :=
  (nbe.Engine.fail.terms_kept convert _ _ _ h).2

private theorem queryDiagnosticExprBacking {en : nbe.Engine} {envId : nbe.EnvId} {e : U32}
    {out : core.result.Result U32 nbe.Fail × nbe.Engine}
    (h : nbe.diagnostic.diagnostic_expr en envId e = .ok out) :
    TermsBackingKept en.t out.2.t := by
  unfold nbe.diagnostic.diagnostic_expr at h
  peel h as ⟨env, _ignored⟩
  peel h as ⟨en1, varsRun⟩
  have kept := queryExactVarsTerms varsRun
  iterate 4 peel h as ⟨unused, _ignored⟩
  peel h as ⟨branch, _ignored⟩
  · peel h as ⟨failed, failRun⟩
    obtain ⟨f, out⟩ := failed
    cases Result.ok_injective h
    exact queryBackingOfEqual ((queryFailTerms failRun).trans kept)
  · peel h as ⟨iter, _ignored⟩
    peel h as ⟨step, stepRun⟩
    have back := (queryBackingOfEqual kept).trans (queryDiagnosticExprLoop _ _ _ _ _ _ _ _ _ _ _ _ _ _ stepRun)
    cases step with
    | inl pair =>
      obtain ⟨e', en'⟩ := pair
      cases Result.ok_injective h
      exact back
    | inr pair =>
      obtain ⟨r, en', _, _⟩ := pair
      cases Result.ok_injective h
      exact back

private theorem queryQuoteBacking' {en : nbe.Engine} {v : nbe.V}
    {out : core.result.Result U32 nbe.Fail × nbe.Engine}
    (h : nbe.Engine.quote en v = .ok out) : TermsBackingKept en.t out.2.t :=
  quote_terms_backing _ _ _ h

private theorem queryNodeBacking {t : term.Terms} {node : expr_ast.Node}
    {out : U32 × term.Terms} (h : term.Terms.node t node = .ok out) :
    TermsBackingKept t out.2 :=
  (terms_node_backing (e := out.1) h).2

private theorem queryAppBacking {t : term.Terms} {f a : U32}
    {out : U32 × term.Terms} (h : term.Terms.app t f a = .ok out) :
    TermsBackingKept t out.2 := by
  unfold term.Terms.app at h
  exact queryNodeBacking h

local macro "query_backing_return " h:ident : tactic => `(tactic| (
  subst_pairs
  cases Result.ok_injective $h:ident
  first
  | exact queryBackingRefl _
  | chain_term_backing))

private theorem queryDiagnosticTermBacking {en : nbe.Engine} {expr : nbe.diagnostic.DiagnosticExpr}
    {out : core.result.Result U32 nbe.Fail × nbe.Engine}
    (h : nbe.diagnostic.diagnostic_term en expr = .ok out) : TermsBackingKept en.t out.2.t := by
  unfold nbe.diagnostic.diagnostic_term at h
  cases expr <;> simp only at h
  all_goals
    first
    | exact queryQuoteBacking' h
    | exact queryDiagnosticExprBacking h
    | (unwind h using [queryQuoteBacking', queryAppBacking, queryNodeBacking]
       all_goals query_backing_return h)

private theorem queryTyValueTerms {en en' : nbe.Engine} {ty : nbe.Ty}
    {r : core.result.Result nbe.V nbe.Fail}
    (h : nbe.Engine.ty_value en ty = .ok (r, en')) : en'.t = en.t := by
  rw [nbe.Engine.ty_value.eq_def] at h
  cases ty with
  | Value _ =>
    cases Result.ok_injective h
    rfl
  | Term _ _ => exact engine_eval_terms_frame h

private theorem queryTyValueBacking {en : nbe.Engine} {ty : nbe.Ty}
    {out : core.result.Result nbe.V nbe.Fail × nbe.Engine}
    (h : nbe.Engine.ty_value en ty = .ok out) : TermsBackingKept en.t out.2.t :=
  queryBackingOfEqual (queryTyValueTerms (r := out.1) h)

private abbrev QueryDiagnosticResult := core.result.Result (error_ast.Error error.Diagnostic) nbe.Fail

private theorem queryBuildDiagnosticBacking {en : nbe.Engine} {kind : nbe.diagnostic.DiagnosticKind}
    {out : QueryDiagnosticResult × nbe.Engine}
    (h : nbe.diagnostic.build_diagnostic en kind = .ok out) :
    TermsBackingKept en.t out.2.t := by
  unfold nbe.diagnostic.build_diagnostic at h
  cases kind <;> simp only at h <;>
    unwind h using [queryQuoteBacking', queryTyValueBacking, queryDiagnosticExprBacking, queryDiagnosticTermBacking]
  all_goals query_backing_return h

private theorem queryRestoreDiagnosticTerms {en en' : nbe.Engine} {state : nbe.diagnostic.DiagnosticState}
    (h : nbe.diagnostic.Engine.restore_diagnostic_state en state = .ok en') : en'.t = en.t := by
  unfold nbe.diagnostic.Engine.restore_diagnostic_state at h
  cases Result.ok_injective h
  rfl

private theorem querySourceBinderTerms {en en' : nbe.Engine} {source : U32} {r : nbe.Fail}
    (h : nbe.diagnostic.Engine.source_binder en source = .ok (r, en')) : en'.t = en.t :=
  (nbe.diagnostic.Engine.source_binder.terms_kept _ _ _ h).2

private theorem queryBinderFailureBacking {en : nbe.Engine} {d : nbe.V}
    {out : nbe.Fail × nbe.Engine} (h : nbe.diagnostic.Engine.binder_failure en d = .ok out) :
    TermsBackingKept en.t out.2.t :=
  queryBackingOfEqual (queryBinderFailureTerms (f := out.1) h)

private theorem querySourceBinderBacking {en : nbe.Engine} {source : U32}
    {out : nbe.Fail × nbe.Engine} (h : nbe.diagnostic.Engine.source_binder en source = .ok out) :
    TermsBackingKept en.t out.2.t :=
  queryBackingOfEqual (querySourceBinderTerms (r := out.1) h)

private theorem queryExceptionBindersBacking (ds saved : nbe.diagnostic.DiagnosticState)
    (ev : env.Environment) (ctx : synthetic.Context)
    (packed : Slice scope_backend.PackedNode) (extra : Slice (Array U32 2#usize))
    (declMeta : Slice env.DeclMeta) (ev1 : env.Environment) (ctx1 : synthetic.Context)
    (packed' : Slice scope_backend.PackedNode) (extra' : Slice (Array U32 2#usize))
    (declMeta' : Slice env.DeclMeta) (ev2 : env.Environment) (ctx2 : synthetic.Context) :
    ∀ iter en r out,
      nbe.diagnostic.exception_loop0_loop0 iter en ds saved r ev ctx packed extra declMeta ev1 ctx1
        packed' extra' declMeta' ev2 ctx2 = .ok out → TermsBackingKept en.t out.1.t := by
  partial_induct nbe.diagnostic.exception_loop0_loop0
  intro loop ih iter en r out h
  peel h as ⟨step, _ignored⟩
  obtain ⟨o, iter'⟩ := step
  cases o with
  | none =>
    cases Result.ok_injective h
    exact queryBackingRefl _
  | some binder =>
    obtain ⟨state, domain, source⟩ := binder
    peel h as ⟨en1, restore⟩
    obtain ⟨⟨en2, r2⟩, stepRun, h⟩ := bind_eq_ok h
    have back : TermsBackingKept en1.t en2.t := by
      cases r <;> simp only at stepRun <;>
        unwind stepRun using [queryQuoteBacking', queryBinderFailureBacking, querySourceBinderBacking]
      all_goals query_backing_return stepRun
    exact (queryBackingOfEqual (queryRestoreDiagnosticTerms restore)).trans
      (back.trans (ih iter' en2 r2 out h))

private theorem queryTakeFailureTerms {en en' : nbe.Engine} {f : nbe.Failure}
    (h : nbe.Engine.take_failure en = .ok (f, en')) : en'.t = en.t :=
  (nbe.Engine.take_failure.terms_kept _ _ h).2

private theorem queryExceptionLoopBacking (ev : env.Environment) (ctx : synthetic.Context) :
    ∀ en f out, nbe.diagnostic.exception_loop0 en f ev ctx = .ok out →
      TermsBackingKept en.t out.2.t := by
  partial_induct nbe.diagnostic.exception_loop0
  intro loop ih en f out h
  cases f with
  | Error err =>
    simp only [bind_ok] at h
    cases Result.ok_injective h
    exact queryBackingRefl _
  | Diagnostic pending =>
    peel h as ⟨saved, _ignored⟩
    peel h as ⟨en1, restore⟩
    peel h as ⟨built, buildRun⟩
    obtain ⟨r, en2⟩ := built
    peel h as ⟨iter, _ignored⟩
    peel h as ⟨bound, bindRun⟩
    obtain ⟨en3, r'⟩ := bound
    peel h as ⟨en4, restoreSaved⟩
    have back := (queryBackingOfEqual (queryRestoreDiagnosticTerms restore)).trans
      ((queryBuildDiagnosticBacking buildRun).trans
        ((queryExceptionBindersBacking _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bindRun).trans
          (queryBackingOfEqual (queryRestoreDiagnosticTerms restoreSaved))))
    cases r' with
    | Ok err =>
      simp only [bind_ok] at h
      cases Result.ok_injective h
      exact back
    | Err _ =>
      peel h as ⟨failed, failRun⟩
      obtain ⟨f', en5⟩ := failed
      unwind h
      exact back.trans ((queryBackingOfEqual (queryTakeFailureTerms failRun)).trans (ih en5 f' out h))

private theorem queryExceptionBacking {en : nbe.Engine} {f : nbe.Failure}
    {out : error_ast.Error error.Diagnostic × nbe.Engine}
    (h : nbe.diagnostic.exception en f = .ok out) : TermsBackingKept en.t out.2.t :=
  queryExceptionLoopBacking en.env en.context en f out h

private theorem queryTakeFailureBacking {en : nbe.Engine} {out : nbe.Failure × nbe.Engine}
    (h : nbe.Engine.take_failure en = .ok out) : TermsBackingKept en.t out.2.t :=
  queryBackingOfEqual (queryTakeFailureTerms (f := out.1) h)

theorem queryVerdictBacking {T : Type} {en : nbe.Engine} {r : core.result.Result T nbe.Fail}
    {out : core.result.Result T (error_ast.Error error.Diagnostic) × nbe.Engine}
    (h : nbe.diagnostic.verdict en r = .ok out) : TermsBackingKept en.t out.2.t := by
  unfold nbe.diagnostic.verdict at h
  cases r <;> simp only at h <;> unwind h using [queryTakeFailureBacking, queryExceptionBacking]
  all_goals query_backing_return h

private theorem queryEvalTermsBacking {en : nbe.Engine} {id : nbe.EnvId} {e : U32}
    {out : core.result.Result nbe.V nbe.Fail × nbe.Engine}
    (h : nbe.Engine.eval en id e = .ok out) : TermsBackingKept en.t out.2.t :=
  queryBackingOfEqual (engine_eval_terms_frame (r := out.1) h)

private theorem queryInferTermsBacking {en : nbe.Engine} {checked : Bool} {id : nbe.EnvId} {e : U32}
    {out : core.result.Result nbe.V nbe.Fail × nbe.Engine}
    (h : nbe.Engine.infer en checked id e = .ok out) : TermsBackingKept en.t out.2.t :=
  queryBackingOfEqual (Layered.Check.engine_infer_terms_frame (result := out.1) h)

private theorem queryWhnfTermsBacking {en : nbe.Engine} {v : nbe.V}
    {out : core.result.Result nbe.V nbe.Fail × nbe.Engine}
    (h : nbe.Engine.whnf en v = .ok out) : TermsBackingKept en.t out.2.t :=
  queryBackingOfEqual (Layered.Check.engine_whnf_terms_frame (result := out.1) h)

private theorem queryConvTypesBacking {en : nbe.Engine} {x y : nbe.V}
    {out : core.result.Result Bool nbe.Fail × nbe.Engine}
    (h : nbe.Engine.conv_types en x y = .ok out) : TermsBackingKept en.t out.2.t :=
  queryBackingOfEqual (engine_conv_types_terms_frame (r := out.1) h)

private theorem queryEvalTermBacking {en : nbe.Engine} {e : U32}
    {out : core.result.Result nbe.V (error_ast.Error error.Diagnostic) × nbe.Engine}
    (h : nbe.Engine.eval_term en e = .ok out) : TermsBackingKept en.t out.2.t := by
  unfold nbe.Engine.eval_term at h
  obtain ⟨step, call, h⟩ := bind_eq_ok h
  exact (queryEvalTermsBacking call).trans (queryVerdictBacking h)

theorem queryInferTermBacking {en : nbe.Engine} {e : U32} {checked : Bool}
    {out : core.result.Result nbe.V (error_ast.Error error.Diagnostic) × nbe.Engine}
    (h : nbe.Engine.infer_term en checked e = .ok out) : TermsBackingKept en.t out.2.t := by
  unfold nbe.Engine.infer_term at h
  obtain ⟨step, call, h⟩ := bind_eq_ok h
  exact (queryInferTermsBacking call).trans (queryVerdictBacking h)

private theorem queryWeakHeadBacking {en : nbe.Engine} {v : nbe.V}
    {out : core.result.Result nbe.V (error_ast.Error error.Diagnostic) × nbe.Engine}
    (h : nbe.Engine.weak_head en v = .ok out) : TermsBackingKept en.t out.2.t := by
  unfold nbe.Engine.weak_head at h
  obtain ⟨step, call, h⟩ := bind_eq_ok h
  exact (queryWhnfTermsBacking call).trans (queryVerdictBacking h)

private theorem queryTypesAgreeBacking {en : nbe.Engine} {x y : nbe.V}
    {out : core.result.Result Bool (error_ast.Error error.Diagnostic) × nbe.Engine}
    (h : nbe.Engine.types_agree en x y = .ok out) : TermsBackingKept en.t out.2.t := by
  unfold nbe.Engine.types_agree at h
  obtain ⟨step, call, h⟩ := bind_eq_ok h
  exact (queryConvTypesBacking call).trans (queryVerdictBacking h)

private theorem queryReadBackBacking {en : nbe.Engine} {v : nbe.V}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × nbe.Engine}
    (h : nbe.Engine.read_back en v = .ok out) : TermsBackingKept en.t out.2.t := by
  unfold nbe.Engine.read_back at h
  obtain ⟨step, call, h⟩ := bind_eq_ok h
  exact (queryQuoteBacking' call).trans (queryVerdictBacking h)

private theorem queryCheckerReduceBacking {ck : check.Checker} {e : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.reduce ck e = .ok out) : TermsBackingKept ck.en.t out.2.en.t := by
  unfold check.Checker.reduce at h
  unwind h using [queryEvalTermBacking, queryWeakHeadBacking, queryReadBackBacking]
  all_goals query_backing_return h

private theorem queryCheckerInferBacking {ck : check.Checker} {e : U32} {checked : Bool}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.infer ck e checked = .ok out) : TermsBackingKept ck.en.t out.2.en.t := by
  unfold check.Checker.infer at h
  unwind h using [queryInferTermBacking, queryReadBackBacking]
  all_goals query_backing_return h

private theorem queryCheckerDefeqBacking {ck : check.Checker} {a b : U32}
    {out : core.result.Result Bool (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.defeq ck a b = .ok out) : TermsBackingKept ck.en.t out.2.en.t := by
  unfold check.Checker.defeq at h
  unwind h using [queryEvalTermBacking, queryTypesAgreeBacking]
  all_goals query_backing_return h

private theorem queryOpenBacking' {ck : check.Checker} {args : Slice U32} {n : Usize}
    {out : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic) × check.Checker}
    (h : parse.query.open ck args n = .ok out) : TermsBackingKept ck.en.t out.2.en.t :=
  queryOpenBacking (r := out.1) h

private theorem queryBindBacking {ck : check.Checker} {vars : Slice U32} {body : U32} {lam : Bool}
    {out : U32 × check.Checker}
    (h : check.Checker.bind ck vars body lam = .ok out) : TermsBackingKept ck.en.t out.2.en.t :=
  checker_bind_backing (res := out.1) h

private theorem queryAnswerBacking {ck ck' : check.Checker} {q : parse.query.Query} {n : Usize} {r}
    (h : parse.query.answer ck q n = .ok (r, ck')) : TermsBackingKept ck.en.t ck'.en.t := by
  cases q <;> simp only [parse.query.answer, lift, bind_ok] at h <;>
    unwind h using [queryOpenBacking', queryCheckerReduceBacking, queryCheckerInferBacking,
      queryCheckerDefeqBacking, queryBindBacking]
  all_goals query_backing_return h

private theorem queryAnswerKeeps {ck ck' : check.Checker} {q : parse.query.Query} {n : Usize} {r}
    (run : parse.query.answer ck q n = .ok (r, ck')) :
    ck'.en.env = ck.en.env ∧ TermsBackingKept ck.en.t ck'.en.t :=
  ⟨congrArg NamesKey.env (queryAnswerKey run), queryAnswerBacking run⟩

/-! The verifier's builders keep the arenas and their leases. The generated proofs follow each
call and compose the backing relation at the returning verifier. -/

section VerifierBacking

-- Some schema loops capture the parameters of all preceding checks.
set_option maxRecDepth 8192
-- Unwinding the largest schema checks traverses many dependent matches.
set_option maxHeartbeats 3000000

private theorem verifierConstBacking {t : term.Terms} {nm : U32} {levels : Slice U32}
    {out : U32 × term.Terms} (h : term.Terms.constant t nm levels = .ok out) :
    TermsBackingKept t out.2 := by
  unfold term.Terms.constant at h
  peel h as ⟨unused, _ignored⟩
  exact queryNodeBacking h

private theorem verifierAppsBacking {t : term.Terms} {fn : U32} {args : Slice U32}
    {out : U32 × term.Terms} (h : term.Terms.apps t fn args = .ok out) :
    TermsBackingKept t out.2 := by
  have apps : ∀ it src f out, term.Terms.apps_loop it src f = .ok out →
      TermsBackingKept src out.2 := by
    partial_induct term.Terms.apps_loop
    intro loop ih it src f out h
    obtain ⟨⟨arg, it'⟩, _, h⟩ := bind_eq_ok h
    cases arg with
    | none => cases Result.ok_injective h; exact queryBackingRefl _
    | some a =>
      obtain ⟨⟨f', src'⟩, step, h⟩ := bind_eq_ok h
      exact (queryAppBacking step).trans (ih it' src' f' out h)
  unfold term.Terms.apps at h
  peel h as ⟨it, _ignored⟩
  exact apps it _ _ _ h

private theorem verifierAbstractBacking {t : term.Terms} {e v d : U32}
    {out : U32 × term.Terms} (h : term.Terms.abstract_free t e v d = .ok out) :
    TermsBackingKept t out.2 :=
  terms_abstract_free_backing (r := out.1) h

private theorem verifierDeclTypeBacking {en : nbe.Engine} {ty : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × nbe.Engine}
    (h : nbe.Engine.check_decl_type en ty = .ok out) : TermsBackingKept en.t out.2.t := by
  unfold nbe.Engine.check_decl_type at h
  obtain ⟨⟨r, en'⟩, call, h⟩ := bind_eq_ok h
  exact (queryBackingOfEqual (engine_check_telescope_terms_frame call)).trans (queryVerdictBacking h)

private theorem verifierDeclValueBacking {en : nbe.Engine} {e ty : U32}
    {out : core.result.Result Bool (error_ast.Error error.Diagnostic) × nbe.Engine}
    (h : nbe.Engine.check_decl_value en e ty = .ok out) : TermsBackingKept en.t out.2.t := by
  unfold nbe.Engine.check_decl_value at h
  obtain ⟨⟨r, en'⟩, call, h⟩ := bind_eq_ok h
  exact (queryBackingOfEqual (engine_check_value_terms_frame call)).trans (queryVerdictBacking h)

private abbrev verifierLoopOutput : (Option Unit × native.Verifier) ⊕ native.Verifier → native.Verifier
  | .inl out => out.2
  | .inr out => out

section
open Lean Elab Tactic Meta Command

private def verifierBackingName (n : Name) : Name :=
  Name.mkSimple ("verifier_" ++ n.getString!.replace "." "_" ++
    (if n.getPrefix.getString! == "impl" then "_impl_backing" else "_backing"))

private partial def verifierOutputExpr (out : Expr) : MetaM (Option Expr) := do
  let ty ← whnf (← inferType out)
  if ty.isConstOf ``native.Verifier then
    return some out
  if ty.isAppOfArity ``Sum 2 then
    let x ← mkAppM ``verifierLoopOutput #[out]
    return some x
  if ty.isAppOfArity ``Prod 2 then
    if let some v ← verifierOutputExpr (← mkAppM ``Prod.snd #[out]) then
      return some v
    verifierOutputExpr (← mkAppM ``Prod.fst #[out])
  else
    return none

private def verifierTermsExpr (v : Expr) : MetaM Expr := do
  mkAppM ``nbe.Engine.t #[← mkAppM ``native.Verifier.en #[v]]

private def verifierFixedParameters (fn : Name) : MetaM (Array Name) := do
  let induct := fn ++ `fixpoint_induct
  executeReservedNameAction induct
  forallTelescope (← inferType (← mkConstWithFreshMVarLevels induct)) fun xs _ => do
    (xs.extract 0 (xs.size - 3)).mapM fun x => return (← x.fvarId!.getDecl).userName

private def verifierBackingType (fn : Name) (fixed : Array Name) : TermElabM Expr := do
  let f ← mkConstWithFreshMVarLevels fn
  forallTelescope (← inferType f) fun xs resultType => do
    let fvs ← xs.mapM fun x => x.fvarId!.getDecl
    let some input := fvs.find? (fun x => x.type.isConstOf ``native.Verifier)
      | throwError "expected a verifier argument"
    let outTy := resultType.appArg!
    withLocalDecl `out .implicit outTy fun out => do
      let some result ← verifierOutputExpr out | throwError "expected a returning verifier"
      let premise ← mkEq (mkAppN f xs) (← mkAppM ``Result.ok #[out])
      let target ← mkAppM ``TermsBackingKept #[← verifierTermsExpr input.toExpr, ← verifierTermsExpr result]
      let flags := fvs.map fun x => fixed.contains x.userName
      let fixedArgs := (xs.zip flags).filterMap fun (x, keep) => if keep then some x else none
      let rest := (xs.zip flags).filterMap fun (x, keep) => if keep then none else some x
      let ty ← mkForallFVars (fixedArgs ++ rest ++ #[out]) (← mkArrow premise target)
      let rec implicitize (n : Nat) (type : Expr) : Expr :=
        match n, type with
        | n + 1, .forallE nm domain body _ =>
          .forallE nm domain (implicitize n body) .implicit
        | _, t => t
      let ty := implicitize (xs.size + 1) ty
      pure ty

private def verifierBackingSteps (call : Ident) (routineLemmas : Array Ident) : TacticM Unit := do
  let action ← `(tactic| unwind_step $call:ident $routineLemmas:ident*)
  evalTactic (← `(tactic| repeat' ($action:tactic)))
  let goals ← getGoals
  let mut remaining := []
  for goal in goals do
    setGoals [goal]
    withMainContext do
      let h ← getLocalDeclFromUserName call.getId
      let some (_, lhs, _) := (← instantiateMVars h.type).eq? | return
      let head := lhs.consumeMData.getAppFn.constName?
      for frame in routineLemmas do
        if head.isSome && (← unwindLemmaHead frame.getId) == head then
          evalTactic (← `(tactic| have := $frame $call))
    remaining := remaining ++ (← getGoals)
  setGoals remaining

private def verifierFrameLemmas (fn : Name) : TacticM (Array Ident) := do
  let some info := (← getEnv).find? fn | throwError "missing verifier function"
  let equation := fn ++ `eq_def
  executeReservedNameAction equation
  let body := ((← getEnv).find? equation).map (·.type) |>.getD (info.value?.getD info.type)
  let names := body.getUsedConstants
  let env ← getEnv
  let methods := names.filterMap fun callee =>
    if (``native.Verifier).isPrefixOf callee then
      let frame := mkPrivateName env (`Layered.Stateful ++ verifierBackingName callee)
      if env.contains frame then some (mkIdent frame) else none
    else none
  let primitives := #[mkIdent ``queryNodeBacking, mkIdent ``verifierConstBacking,
    mkIdent ``verifierAppsBacking, mkIdent ``verifierAbstractBacking, mkIdent ``verifierDeclTypeBacking,
    mkIdent ``verifierDeclValueBacking, mkIdent ``queryEvalTermBacking, mkIdent ``queryTypesAgreeBacking]
  pure (methods ++ primitives)

local elab "walk_verifier_backing " call:ident " for " fn:ident : tactic => withMainContext do
  let fnName ← realizeGlobalConstNoOverloadWithInfo fn
  verifierBackingSteps call (← verifierFrameLemmas fnName)

local elab "intro_verifier_fixed " count:num : tactic => do
  let (_, g) ← (← getMainGoal).introN count.getNat
  replaceMainGoal [g]

elab "derive_verifier_backing " fn:ident : command => do
  let (fnName, sig, fixedCount, isLoop) ← liftTermElabM do
    let callee ← realizeGlobalConstNoOverloadWithInfo fn
    let isLoop := (PartialFixpoint.eqnInfoExt.find? (← getEnv) callee).isSome
    let fixed ← if isLoop then verifierFixedParameters callee else pure #[]
    return (callee, ← verifierBackingType callee fixed, fixed.size, isLoop)
  let frameName := mkPrivateName (← getEnv) (`Layered.Stateful ++ verifierBackingName fnName ++ `Spec)
  liftTermElabM do
    addDecl (.defnDecl {
      «name» := frameName
      levelParams := []
      type := mkSort .zero
      value := sig
      hints := .regular 0
      safety := .safe })
  let spec := mkIdent frameName
  let theoremName := mkIdent (verifierBackingName fnName)
  let fixedCount := Syntax.mkNumLit (toString fixedCount)
  if isLoop then
    elabCommand (← `(command| private theorem $theoremName:ident : $spec := by
      unfold $spec
      intro_verifier_fixed $fixedCount:num
      partial_induct $fn
      intro loop ih
      intros
      name_last h
      walk_verifier_backing h for $fn
      all_goals
        first
        | (steps_with ih; query_backing_return h)
        | (have := ih h; subst_pairs; chain_term_backing)
        | (subst_pairs; chain_term_backing)))
  else
    elabCommand (← `(command| private theorem $theoremName:ident : $spec := by
      unfold $spec
      intros
      name_last h
      unfold $fn at h
      walk_verifier_backing h for $fn
      all_goals first | query_backing_return h | (subst_pairs; chain_term_backing)))

end

derive_verifier_backing native.Verifier.arrow
derive_verifier_backing native.Verifier.c
derive_verifier_backing native.Verifier.bool_arrow2
derive_verifier_backing native.Verifier.app
derive_verifier_backing native.Verifier.c1
derive_verifier_backing native.Verifier.eq
derive_verifier_backing native.Verifier.impl.nat
derive_verifier_backing native.Verifier.eq_nat
derive_verifier_backing native.Verifier.pi
derive_verifier_backing native.Verifier.lam
derive_verifier_backing native.Verifier.holds_loop
derive_verifier_backing native.Verifier.holds
derive_verifier_backing native.Verifier.typed
derive_verifier_backing native.Verifier.app2
derive_verifier_backing native.Verifier.hole
derive_verifier_backing native.Verifier.congruence
derive_verifier_backing native.Verifier.bool_lit
derive_verifier_backing native.Verifier.bits_function_schemas_loop
derive_verifier_backing native.Verifier.bits_function_schemas
derive_verifier_backing native.Verifier.konst
derive_verifier_backing native.Verifier.family
derive_verifier_backing native.Verifier.sig
derive_verifier_backing native.Verifier.measure
derive_verifier_backing native.Verifier.mu
derive_verifier_backing native.Verifier.le
derive_verifier_backing native.Verifier.impl.succ
derive_verifier_backing native.Verifier.lt
derive_verifier_backing native.Verifier.rec_ty
derive_verifier_backing native.Verifier.pair
derive_verifier_backing native.Verifier.step_context
derive_verifier_backing native.Verifier.bits_context
derive_verifier_backing native.Verifier.lit
derive_verifier_backing native.Verifier.odd
derive_verifier_backing native.Verifier.dite
derive_verifier_backing native.Verifier.not
derive_verifier_backing native.Verifier.cdite
derive_verifier_backing native.Verifier.if_true
derive_verifier_backing native.Verifier.bits_step
derive_verifier_backing native.Verifier.bits_right
derive_verifier_backing native.Verifier.bits_on_false
derive_verifier_backing native.Verifier.bits_body
derive_verifier_backing native.Verifier.step_abstraction
derive_verifier_backing native.Verifier.bits_lam
derive_verifier_backing native.Verifier.bits_schemas
derive_verifier_backing native.Verifier.eager
derive_verifier_backing native.Verifier.start
derive_verifier_backing native.Verifier.fix_go
derive_verifier_backing native.Verifier.go_lam
derive_verifier_backing native.Verifier.fuel_ty
derive_verifier_backing native.Verifier.step_ty
derive_verifier_backing native.Verifier.step_lam
derive_verifier_backing native.Verifier.fun_ty
derive_verifier_backing native.Verifier.fix_step_schemas
derive_verifier_backing native.Verifier.decidable
derive_verifier_backing native.Verifier.prop
derive_verifier_backing native.Verifier.fix_logic_schemas
derive_verifier_backing native.Verifier.fix_measure_schemas
derive_verifier_backing native.Verifier.fix_context
derive_verifier_backing native.Verifier.descent
derive_verifier_backing native.Verifier.recursion
derive_verifier_backing native.Verifier.fix_recursion_schemas
derive_verifier_backing native.Verifier.fix_schemas
derive_verifier_backing native.Verifier.fuel_lemma
derive_verifier_backing native.Verifier.lt_succ_self
derive_verifier_backing native.Verifier.fuel_schemas
derive_verifier_backing native.Verifier.reflects_decide
derive_verifier_backing native.Verifier.reflects
derive_verifier_backing native.Verifier.intro
derive_verifier_backing native.Verifier.decides_bool_loop0_loop0
derive_verifier_backing native.Verifier.decides_bool_loop0
derive_verifier_backing native.Verifier.decides_bool
derive_verifier_backing native.Verifier.relation
derive_verifier_backing native.Verifier.decides
derive_verifier_backing native.Verifier.dite_schemas_loop
derive_verifier_backing native.Verifier.dite_schemas
derive_verifier_backing native.Verifier.fix_common
derive_verifier_backing native.Verifier.op_lam
derive_verifier_backing native.Verifier.unfolds_to_fix
derive_verifier_backing native.Verifier.bitwise
derive_verifier_backing native.Verifier.euclid_call
derive_verifier_backing native.Verifier.euclid_on_false
derive_verifier_backing native.Verifier.euclid_body
derive_verifier_backing native.Verifier.euclid_lam
derive_verifier_backing native.Verifier.euclid_schemas
derive_verifier_backing native.Verifier.gcd
derive_verifier_backing native.Verifier.mod_short
derive_verifier_backing native.Verifier.mod_fits
derive_verifier_backing native.Verifier.mod_branch_schemas
derive_verifier_backing native.Verifier.mod_branch
derive_verifier_backing native.Verifier.impl.zero
derive_verifier_backing native.Verifier.mod_unfold_schemas
derive_verifier_backing native.Verifier.fuel_context
derive_verifier_backing native.Verifier.base_case
derive_verifier_backing native.Verifier.on_short
derive_verifier_backing native.Verifier.step
derive_verifier_backing native.Verifier.go
derive_verifier_backing native.Verifier.on_fits
derive_verifier_backing native.Verifier.fuel_step_branch_schemas
derive_verifier_backing native.Verifier.fuel_step_schemas
derive_verifier_backing native.Verifier.on_zero
derive_verifier_backing native.Verifier.on_positive
derive_verifier_backing native.Verifier.fuel_entry_branch_schemas
derive_verifier_backing native.Verifier.fuel_entry_schemas
derive_verifier_backing native.Verifier.decides_le
derive_verifier_backing native.Verifier.fuel_recursion
derive_verifier_backing native.Verifier.modulo
derive_verifier_backing native.Verifier.succ_succ
derive_verifier_backing native.Verifier.ble
derive_verifier_backing native.Verifier.beq
derive_verifier_backing native.Verifier.base
derive_verifier_backing native.Verifier.shift_right
derive_verifier_backing native.Verifier.shift_left
derive_verifier_backing native.Verifier.power
derive_verifier_backing native.Verifier.sub
derive_verifier_backing native.Verifier.add
derive_verifier_backing native.Verifier.op

end VerifierBacking

private theorem verifierSuccBacking {t t' : term.Terms} {l out : U32}
    (h : term.Terms.succ t l = .ok (out, t')) : TermsBackingKept t t' := by
  unfold term.Terms.succ term.Universes.succ at h
  obtain ⟨step, call, h⟩ := bind_eq_ok h
  obtain ⟨i, u⟩ := step
  have leveled : term.Terms.level t (.Succ l) = .ok (i, { t with u }) := by
    simp only [term.Terms.level, call, bind_ok, Aeneas.Std.uncurry_apply_pair]
  have kept := (terms_level_backing leveled).2
  cases Result.ok_injective h
  exact kept

private theorem validation_named_const_backing {ck : check.Checker} {nm : Str} {us : Slice U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (h : check.Checker.named_const ck nm us = .ok out) : TermsBackingKept ck.en.t out.2.en.t := by
  unfold check.Checker.named_const at h
  unwind h using [verifierConstBacking]
  all_goals query_backing_return h

private theorem validation_local_backing {ck : check.Checker} {ty : U32} {value binder : Option U32}
    {out : U32 × check.Checker} (h : check.Checker.local ck ty value binder = .ok out) :
    TermsBackingKept ck.en.t out.2.en.t := queryCheckerLocalBacking (e := out.1) h

private theorem validation_succ_backing {t : term.Terms} {l : U32} {out : U32 × term.Terms}
    (h : term.Terms.succ t l = .ok out) : TermsBackingKept t out.2 :=
  verifierSuccBacking (out := out.1) h

set_option maxHeartbeats 3000000 in
-- The expected type branches on every reserved name.
private theorem validation_expected_type_backing {ck : check.Checker} {nm : Str} {u : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (h : builtins.expected_type ck nm u = .ok out) : TermsBackingKept ck.en.t out.2.en.t := by
  unfold builtins.expected_type at h
  repeat' (first
    | ite_split h
    | unwind_step h validation_succ_backing queryNodeBacking validation_named_const_backing
        validation_local_backing queryBindBacking verifierAppsBacking queryAppBacking verifierConstBacking)
  all_goals first
    | query_backing_return h
    | (have := validation_named_const_backing h; chain_term_backing)

private theorem validation_check_signature_backing {ck : check.Checker} {nm : Str} {u ty : U32}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker}
    (h : builtins.check_signature ck nm u ty = .ok out) : TermsBackingKept ck.en.t out.2.en.t := by
  unfold builtins.check_signature at h
  unwind h using [validation_expected_type_backing]
  all_goals query_backing_return h

private theorem validate_level_backing {t : term.Terms} {u : level_ast.Univ} {out : U32 × term.Terms}
    (h : term.Terms.level t u = .ok out) : TermsBackingKept t out.2 :=
  (terms_level_backing (l := out.1) h).2

private theorem validate_checker_backing {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {s : nbe.Store} {ps : alloc.vec.Vec U32} {ck : check.Checker}
    (h : check.Checker.new t ev ctx s ps = .ok ck) : TermsBackingKept t ck.en.t :=
  queryBackingOfEqual (checker_new_terms h)

private theorem validate_into_parts_backing {ck : check.Checker} {out : term.Terms × nbe.Store}
    (h : check.Checker.into_parts ck = .ok out) : TermsBackingKept ck.en.t out.1 :=
  queryBackingOfEqual (Layered.Session.into_parts_terms (s := out.2) h)

private theorem validate_take_backing {t : term.Terms} {out : term.Terms × term.Terms}
    (h : core.mem.take term.Terms.Insts.CoreDefaultDefault t = .ok out) : TermsBackingKept t out.1 :=
  queryBackingOfEqual (Layered.Session.mem_take_terms (z := out.2) h)

set_option maxHeartbeats 3000000 in
-- The validator branches on the declaration kind and reserved shape.
/-- Built-in signature validation preserves the leases and backing of the caller's term store. -/
theorem builtins_validate_backing {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {d : env.Decl} {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × term.Terms}
    (h : builtins.validate t ev ctx d = .ok out) : TermsBackingKept t out.2 := by
  unfold builtins.validate at h
  repeat' (first
    | ite_split h
    | unwind_step h validate_level_backing validation_check_signature_backing validate_checker_backing
        validate_into_parts_backing validate_take_backing)
  all_goals query_backing_return h

private theorem verifierStartTerms {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {budget : U64} {depth : U32} {en : nbe.Engine}
    (h : nbe.Engine.without_native t ev ctx budget depth = .ok en) : en.t = t := by
  unfold nbe.Engine.without_native at h
  peel h as ⟨st, _ignored⟩
  peel h as ⟨en1, newRun⟩
  peel h as ⟨limits, _ignored⟩
  cases Result.ok_injective h
  exact (Layered.Check.engine_new_fields newRun).1

private theorem queryHintLeases {t t' : term.Terms} (backing : TermsBackingKept t t')
    (unleased : t.scope.hints.heads.leases = 0#usize ∧ t.scope.hints.previous.leases = 0#usize) :
    t'.scope.hints.heads.leases = 0#usize ∧ t'.scope.hints.previous.leases = 0#usize := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, heads, previous, _, _, _, _, _, _⟩ := backing
  exact ⟨heads.trans unleased.1, previous.trans unleased.2⟩

private abbrev QueryNativeResult := Bool × term.Terms × NativeVerdicts
private abbrev QueryVerifyLoopResult := (term.Terms × NativeVerdicts) ⊕ QueryNativeResult

private def queryVerifyLoopTerms : QueryVerifyLoopResult → term.Terms
  | .inl out => out.1
  | .inr out => out.2.1

private def QueryAuthorizationBacking (f : term.Terms → NativeVerdicts → U32 → Result QueryNativeResult) : Prop :=
  ∀ t vs n out, f t vs n = .ok out →
    (t.scope.hints.heads.leases = 0#usize ∧ t.scope.hints.previous.leases = 0#usize) →
    TermsBackingKept t out.2.1

private def QueryVerifyLoopBacking (f : term.Terms → NativeVerdicts → U32 → native.Op →
    native.Closure → Slice native.Op → Usize → Result QueryVerifyLoopResult) : Prop :=
  ∀ t vs n op closure deps i out, f t vs n op closure deps i = .ok out →
    (t.scope.hints.heads.leases = 0#usize ∧ t.scope.hints.previous.leases = 0#usize) →
    TermsBackingKept t (queryVerifyLoopTerms out)

private theorem queryVerifierRunBacking {t out : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {vs after : NativeVerdicts} {n : U32} {op : native.Op} {closure : native.Closure}
    {deps : Slice native.Op} {i : Usize} {answer : Bool}
    (hints : t.scope.hints.heads.leases = 0#usize ∧ t.scope.hints.previous.leases = 0#usize)
    (done_ : ¬ i < Slice.len deps)
    (call : native.verify_loop t ev ctx vs n op closure deps i = .ok (.inr (answer, out, after))) :
    TermsBackingKept t out := by
  obtain ⟨kn, nat, zero, succ, mark, hb, en, one, built, boolean, r, v, hknew, -, -, -, hcp, _,
    newRun, succRun, -, opRun, _, rewindRun, _⟩ := verify_loop_op_calls done_ call
  have keepStart := verifierStartTerms newRun
  have keepSucc := verifierSuccBacking succRun
  have keepOp := verifier_op_backing opRun
  have beforeRewind : TermsBackingKept t v.en.t :=
    (queryBackingOfEqual keepStart).trans (keepSucc.trans keepOp)
  have h := queryHintLeases beforeRewind hints
  exact beforeRewind.trans (terms_rewind_backing_kept h.1 h.2 rewindRun)

private theorem queryAuthorizedBacking (ev : env.Environment) (ctx : synthetic.Context) :
    QueryAuthorizationBacking (fun t vs n => native.authorized t ev ctx vs n) := by
  refine native.authorized.fixpoint_induct ev ctx QueryAuthorizationBacking QueryAuthorizationBacking
    QueryVerifyLoopBacking (by unfold QueryAuthorizationBacking; admissible_call_eq_ok)
    (by unfold QueryAuthorizationBacking; admissible_call_eq_ok)
    (by unfold QueryVerifyLoopBacking; admissible_call_eq_ok) ?_ ?_ ?_
  · intro verify ih t vs n out h hints
    dsimp only at h
    obtain ⟨o, -, h⟩ := bind_eq_ok h
    cases o with
    | none =>
      obtain ⟨⟨b, t1, vs1⟩, call, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, vs2⟩, -, h⟩ := bind_eq_ok h
      have keep := ih t vs n (b, t1, vs1) call hints
      cases Result.ok_injective h
      exact keep
    | some verdict =>
      cases Result.ok_injective h
      exact queryBackingRefl _
  · intro verifyLoop ih t vs n out h hints
    dsimp only at h
    unwind h
    all_goals steps_with (fun run => ih _ _ _ _ _ _ _ _ run hints)
    all_goals
      subst_vars
      subst_pairs
      cases Result.ok_injective h
      first
      | exact queryBackingRefl _
      | (simp only [queryVerifyLoopTerms] at *; assumption)
  · intro auth verifyLoop authIH loopIH t vs n op closure deps i out h hints
    dsimp only at h
    by_cases inRange : i < Slice.len deps
    · simp only [inRange, ↓reduceIte] at h
      iterate 2 peel h as ⟨discard, _ignored⟩
      peel h as ⟨res, _ignored⟩
      cases res with
      | none =>
        cases Result.ok_injective h
        exact queryBackingRefl _
      | some dep =>
        peel h as ⟨step, call⟩
        obtain ⟨b, t1, vs1⟩ := step
        have keep := authIH t vs dep _ call hints
        change (if b then verifyLoop t1 vs1 n op closure deps (i.wrapping_add 1#usize)
          else .ok (.inl (t1, vs1))) = .ok out at h
        by_cases yes : b = true
        · rw [ite_eq_left yes] at h
          exact keep.trans (loopIH _ _ _ _ _ _ _ _ h (queryHintLeases keep hints))
        · rw [ite_eq_right yes] at h
          cases Result.ok_injective h
          exact keep
    · simp only [inRange, ↓reduceIte] at h
      cases out with
      | inl out =>
        unwind h
        all_goals cases Result.ok_injective h <;> exact queryBackingRefl _
      | inr out =>
        obtain ⟨answer, t', after⟩ := out
        change TermsBackingKept t t'
        apply queryVerifierRunBacking hints inRange
        rw [native.verify_loop.eq_def]
        simpa only [inRange, ↓reduceIte] using h

private theorem queryLiveContextNames (a : verified_arena.Arena (alloc.sync.Arc Str)) :
    ContextNamesIn synthetic.Context.LIVE a := by
  simp [ContextNamesIn, synthetic.Context.LIVE, KnownNamesIn, nbe.Known.NONE, Array.repeat]

private theorem queryCheckerPhysical {ev : env.Environment} {rows : U32 → Option env.Decl}
    {t : term.Terms} {st : nbe.Store} {params : alloc.vec.Vec U32} {ck : check.Checker}
    (ht : TermsPhysOK t) (hn : TermNamesIn t ev.names) (hrows : EnvRows ev rows)
    (he : EnvNamesIn rows (arenaLen ev.names)) (keys : NameKeysOK ev)
    (hs : StorePhysOK st t.scope ev.names) (ps : ∀ p ∈ params.val, p.val < arenaLen ev.names)
    (checker : QueryChecker ev params t st ck) :
    EnginePhysOK rows ck.en ∧ ck.en.t = t ∧ ck.en.env = ev := by
  obtain ⟨cloned, ck0, clone, new, rfl⟩ := checker
  have same : cloned.val = params.val := by
    unfold alloc.vec.CloneVec.clone at clone
    obtain ⟨slice, call, clone⟩ := bind_eq_ok clone
    cases Result.ok_injective clone
    have spec := Slice.clone_spec (s := params.slice) (clone := core.clone.CloneU32.clone) (fun _ _ => rfl)
    rw [call, WP.spec_ok] at spec
    exact (congrArg Slice.val spec).symm
  unfold check.Checker.new check.Checker.with_safety at new
  peel new as ⟨st1, localRun⟩
  peel new as ⟨en, engineRun⟩
  cases Result.ok_injective new
  have store1 : StorePhysOK st1 t.scope ev.names := by
    unfold nbe.Store.new_local_context at localRun
    unwind localRun
    cases Result.ok_injective localRun
    exact ⟨⟨hs.termsIn.1, hs.termsIn.2⟩, ⟨hs.names.lvlNames, hs.names.valNames⟩⟩
  have hp := engine_new_phys_ok ht hn hrows he keys (queryLiveContextNames ev.names) store1
    (by simpa only [same] using ps) (fun fz impossible => by cases impossible) engineRun
  obtain ⟨hT, hE, _⟩ := Layered.Check.engine_new_fields engineRun
  exact ⟨⟨⟨hp.terms.terms, hp.terms.storeTerms, hp.terms.locals, hp.terms.frozen, hp.terms.failureExpr⟩,
    ⟨hp.names.tNames, hp.names.storeNames, hp.names.envRows, hp.names.envNames, hp.names.keys, hp.names.known,
      hp.names.ctxNames, hp.names.params, hp.names.failureNames⟩⟩, hT, hE⟩

private theorem queryParameterBounds {s : parse.Input} {params : List U32} {ps : List Model.Name}
    (keys : NameKeysOK s.env) (denotes : List.Forall₂ (DenotesName s) params ps) :
    ∀ p ∈ params, p.val < arenaLen s.env.names := by
  intro p mem
  obtain ⟨nm, _, den⟩ := HostBridge.forall₂_mem_right denotes.flip mem
  have cell : ∃ key, arenaCell s.env.name_keys p.val = some key := by
    cases den <;> exact ⟨_, ‹_›⟩
  obtain ⟨key, read⟩ := cell
  rw [keys.tables.2.2.1]
  exact keys.tables.2.1.some_lt read

private theorem queryOperandsBounds {t : term.Terms} {q : parse.query.Query} :
    (match q with
    | .Whnf e | .Infer e => e.val < termLen t.scope
    | .DefEq a b => a.val < termLen t.scope ∧ b.val < termLen t.scope) ↔
    ∀ e ∈ queryOperands q, e.val < termLen t.scope := by
  cases q <;> simp [queryOperands]

private theorem queryStorePhysGrow {rows : U32 → Option env.Decl} {ev : env.Environment}
    {t2 : term.Terms} {ck' : check.Checker} {hm : NativeVerdicts}
    (hp : EnginePhysOK rows ck'.en)
    (envEq : ck'.en.env = ev) (ht : TermsPhysOK t2)
    (pre : TermsPrefix ck'.en.t t2) :
    StorePhysOK { ck'.en.s with native := hm } t2.scope ev.names := by
  have bound := termLen_le_of_prefix hp.terms.terms.store.terms.store ht.store.terms.store pre
  rw [← envEq]
  exact ⟨hp.terms.storeTerms.mono bound, ⟨hp.names.storeNames.lvlNames, hp.names.storeNames.valNames⟩⟩

private theorem queryPrefixLen {t t' : term.Terms} (ht : TermsPhysOK t) (ht' : TermsPhysOK t')
    (pre : TermsPrefix t t') : termLen t.scope ≤ termLen t'.scope :=
  termLen_le_of_prefix ht.store.terms.store ht'.store.terms.store pre

private theorem queryAuthPhysical {ev : env.Environment} {rows : U32 → Option env.Decl} {kn : nbe.Known}
    {t t₂ : term.Terms} {vs vs' : NativeVerdicts} {op : U32} {b : Bool}
    (ht : TermsPhysOK t) (names : TermNamesIn t ev.names)
    (envOK : EnvOK t ev synthetic.Context.LIVE rows)
    (hkn : nbe.Known.new ev synthetic.Context.LIVE = .ok kn)
    (hkr : KnownResolutions ev synthetic.Context.LIVE kn)
    (run : native.authorized t ev synthetic.Context.LIVE vs op = .ok (b, t₂, vs')) :
    TermsPhysOK t₂ ∧ TermNamesIn t₂ ev.names ∧ TermsPrefix t t₂ := by
  obtain ⟨ht2, hn2, eq, levels⟩ := native_authorized_phys_frame ht names envOK hkn hkr run
  exact ⟨ht2, hn2, TermsPrefix.of_arenasEq (TermsPrefix.refl _) eq levels⟩

private theorem queryArenaGrowth {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α}
    (hwa : ArenaWF a) (hwb : ArenaWF b) (hp : arenaVals a <+: arenaVals b) :
    ArenaExtends a b := by
  intro k v hv
  rw [arenaCell_eq_vals hwa] at hv
  rw [arenaCell_eq_vals hwb]
  have hlt : k < (arenaVals a).length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hv; cases hv
  obtain ⟨t, ht⟩ := hp
  rw [← ht, List.getElem?_append_left hlt]; exact hv

private theorem queryPrefixGrowth {t t' : term.Terms} (ht : TermsPhysOK t) (ht' : TermsPhysOK t')
    (pre : TermsPrefix t t') : TermArenasExtend t.scope t'.scope ∧ ArenaExtends t.u.levels t'.u.levels := by
  let a := ht.store.terms.store
  let b := ht'.store.terms.store
  exact ⟨⟨queryArenaGrowth a.packed b.packed pre.packed, queryArenaGrowth a.extra b.extra pre.extra,
    queryArenaGrowth a.level_args b.level_args pre.level_args, queryArenaGrowth a.wide_masks b.wide_masks pre.wide_masks,
    queryArenaGrowth a.nats b.nats pre.nats, queryArenaGrowth a.strs b.strs pre.strs⟩,
    queryArenaGrowth ht.levels.mem ht'.levels.mem pre.levels⟩

private theorem queryPassesPhysical {rows : U32 → Option env.Decl} {ev : env.Environment} {kn : nbe.Known}
    {params : alloc.vec.Vec U32} {q : parse.query.Query} {n : Usize}
    {t : term.Terms} {st : nbe.Store} {out : term.Terms × nbe.Store}
    (hkr : KnownResolutions ev synthetic.Context.LIVE kn)
    (hkn : nbe.Known.new ev synthetic.Context.LIVE = .ok kn)
    (keys : NameKeysOK ev) (table : EnvRows ev rows)
    (envNames : EnvNamesIn rows (arenaLen ev.names)) (ps : ∀ p ∈ params.val, p.val < arenaLen ev.names)
    (passes : QueryPasses ev params q n t st out) :
    QueryState rows ev kn t st → TermsPhysOK t → TermNamesIn t ev.names →
    StorePhysOK st t.scope ev.names →
    (t.scope.hints.heads.leases = 0#usize ∧ t.scope.hints.previous.leases = 0#usize) →
    (∀ e ∈ queryOperands q, e.val < termLen t.scope) →
    QueryState rows ev kn out.1 out.2 ∧ TermsPhysOK out.1 ∧ TermNamesIn out.1 ev.names ∧ StorePhysOK out.2 out.1.scope ev.names ∧
      TermsPrefix t out.1 ∧ TermsBackingKept t out.1 := by
  induction passes with
  | done =>
    intro state ht names store _ _
    exact ⟨state, ht, names, store, .refl _, queryBackingRefl _⟩
  | @retry t st ck r ck' op b t2 vs out pass authorize rest ih =>
    intro state ht names hs hints operands
    obtain ⟨hp, htEq, heEq⟩ := queryCheckerPhysical ht names table envNames keys hs ps pass.1
    have answerBounds := (queryOperandsBounds (t := ck.en.t) (q := q)).mpr (by simpa only [htEq] using operands)
    obtain ⟨hp', pre₁, _⟩ := query_answer_phys_frame hp answerBounds pass.2.1
    obtain ⟨keepEnv, keepTerms⟩ := queryAnswerKeeps pass.2.1
    have ev' := keepEnv.trans heEq
    have pre : TermsPrefix t ck'.en.t := htEq ▸ pre₁
    obtain ⟨grow, lvls⟩ := queryPrefixGrowth ht hp'.terms.terms pre
    have envOK := state.env.grow grow ht.levels.mem hp'.terms.terms.levels.mem lvls
    obtain ⟨ht₂, hn₂, pre₂⟩ := queryAuthPhysical hp'.terms.terms (ev' ▸ hp'.names.tNames) envOK hkn hkr authorize
    have hs₂ := queryStorePhysGrow (hm := vs) hp' ev' ht₂ pre₂
    have state₂ := (query_retry_step nativeAuthorizedFrame (verifierFrame_of_base arcGetMutLaw.base)
      authorizedNatReserved hkn hkr state operands pass authorize).1
    have keep₁ : TermsBackingKept t ck'.en.t := htEq ▸ keepTerms
    have answerHints := queryHintLeases keep₁ hints
    have keep₂ := queryAuthorizedBacking ev synthetic.Context.LIVE _ _ _ _ authorize answerHints
    have keep₁₂ := keep₁.trans keep₂
    have pre₁₂ := pre.trans pre₂
    have hlen := queryPrefixLen ht ht₂ pre₁₂
    obtain ⟨state₃, ht₂₃, hn₂₃, hs₂₃, pre₂₃, keep₂₃⟩ :=
      ih state₂ ht₂ hn₂ hs₂ (queryHintLeases keep₁₂ hints) fun e mem => Nat.lt_of_lt_of_le (operands e mem) hlen
    exact ⟨state₃, ht₂₃, hn₂₃, hs₂₃, pre₁₂.trans pre₂₃, keep₁₂.trans keep₂₃⟩

end QueryBacking

/-- `parse.query.Input.query_loop0_loop0` preserves full `Rep` (never poisoning, even on `Err`, via
`EngineFrame` + `native_authorized_phys_frame` + `rep_phys_after_refused_query`), grows `s.t`
monotonically (`TermsPrefix`), leaves `s.env` unchanged, and on `.Ok ans` establishes
`Model.Answers k.entries`. Proof route: the authorization rounds by `Check.query_last_pass_state`
(`Check/QueryRetry`), the answer by the three `query_answer_*_sound`. -/
theorem query_loop_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {q : parse.query.Query} {n : Usize} {st : nbe.Store}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    {ps : List Model.Name}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hquiesc : s.jobs.val = [])
    (hps : List.Forall₂ (DenotesName s) params.val ps) (hnd : ps.Nodup)
    (hst : StorePhysOK st s.t.scope s.env.names)
    (hhold : HolderOK s.t s.env st.verdict_known st.native)
    {kn : nbe.Known} (hkn : nbe.Known.new s.env synthetic.Context.LIVE = .ok kn)
    (hkr : KnownResolutions s.env synthetic.Context.LIVE kn)
    (hstate : QueryState g.rows s.env kn s.t st)
    (hq : match q with
      | .Whnf e | .Infer e => e.val < termLen s.t.scope
      | .DefEq a b => a.val < termLen s.t.scope ∧ b.val < termLen s.t.scope)
    (hnoFree : match q with
      | .Whnf e | .Infer e => scope_backend.Storage.has_free_at s.t.scope e = .ok false
      | .DefEq a b =>
          scope_backend.Storage.has_free_at s.t.scope a = .ok false ∧
          scope_backend.Storage.has_free_at s.t.scope b = .ok false)
    (hlit : match q with
      | .Whnf e | .Infer e =>
          HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) e → s.string_package = true
      | .DefEq a b =>
          (HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) a ∨
           HostBridge.TermHasStr (fun u => termCell s.t.scope u.val) b) → s.string_package = true)
    (hcall : parse.query.Input.query_loop0_loop0 s params q n st = .ok (r, s')) :
    Rep s' k g ctr ∧ ArenasExtend s s' ∧ s'.env = s.env ∧
    (∀ res, r = .Ok (.Term res) → res.val < termLen s'.t.scope) ∧
    (∀ ans, r = .Ok ans → ∀ (mq : Model.Query) (mans : Model.QueryAnswer),
      (match q, mq with
        | .Whnf e, .whnf ps' tm m => ps' = ps ∧ DenotesTerm s e tm ∧ m = n.val
        | .Infer e, .infer ps' tm m => ps' = ps ∧ DenotesTerm s e tm ∧ m = n.val
        | .DefEq a b, .defEq ps' ta tb m =>
            ps' = ps ∧ DenotesTerm s a ta ∧ DenotesTerm s b tb ∧ m = n.val
        | _, _ => False) →
      (match ans, mans with
        | .Term e, .term tm => DenotesTerm s' e tm
        | .DefEq b, .flag b' => b = b'
        | _, _ => False) →
      Model.Answers k.entries mq mans) := by
  obtain ⟨notFailed, modelOK, phys, rows, marks, caches, jobs⟩ := hrep
  obtain ⟨t, store, ck, ck', passes, pass, rfl⟩ := query_loop_passes params q n s st r s' hcall
  have operands := (queryOperandsBounds (t := s.t) (q := q)).mp hq
  have paramBounds := queryParameterBounds phys.core.keys hps
  have hintLeases : s.t.scope.hints.heads.leases = 0#usize ∧ s.t.scope.hints.previous.leases = 0#usize := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hh, hp, _, _, _⟩ := phys.core.unleased
    exact ⟨hh, hp⟩
  obtain ⟨state, ht, names, storePhys, pre, backing⟩ :=
    queryPassesPhysical hkr hkn phys.core.keys phys.core.envRows phys.core.envNames paramBounds
      passes hstate phys.core.terms phys.core.termNames hst hintLeases operands
  obtain ⟨chkPhys, chkTerms, chkEnv⟩ :=
    queryCheckerPhysical ht names phys.core.envRows phys.core.envNames phys.core.keys storePhys paramBounds pass.1
  have bounds : ∀ e ∈ queryOperands q, e.val < termLen ck.en.t.scope := by
    intro e mem
    rw [chkTerms]
    exact Nat.lt_of_lt_of_le (operands e mem) (queryPrefixLen phys.core.terms ht pre)
  obtain ⟨outPhys, outPre, outBound⟩ := query_answer_phys_frame chkPhys (queryOperandsBounds.mpr bounds) pass.2.1
  obtain ⟨outEnv, outBacking⟩ := queryAnswerKeeps pass.2.1
  have envEq := outEnv.trans chkEnv
  have finalBacking : TermsBackingKept s.t ck'.en.t := backing.trans (chkTerms ▸ outBacking)
  have finalPre : TermsPrefix s.t ck'.en.t := pre.trans (chkTerms ▸ outPre)
  have envBacking : EnvBackingKept s.env s.env := by simp [EnvBackingKept]
  have unpacked : InputUnpacked { s with t := ck'.en.t } := InputUnpacked.of_backing phys.core.unpacked envBacking finalBacking
  have unleased : Unleased { s with t := ck'.en.t } := Unleased.of_backing phys.core.unleased envBacking finalBacking
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hint, base, _, _, _, _⟩ := finalBacking
  obtain ⟨outPhys', marks', caches', jobs'⟩ := rep_phys_after_refused_query phys marks caches jobs outPhys.terms.terms
    (envEq ▸ outPhys.names.tNames) finalPre unpacked
    ⟨hint.trans phys.core.freshBase.1, base.trans phys.core.freshBase.2⟩ unleased
  have extension := arenasExtend_of_prefix_wf phys.core outPhys'.core finalPre ⟨List.prefix_refl _, List.prefix_refl _⟩
  have original : Rep s k g ctr := ⟨notFailed, modelOK, phys, rows, marks, caches, jobs⟩
  have output : Rep { s with t := ck'.en.t } k g ctr :=
    ⟨notFailed, modelOK, outPhys', rows.of_arenasExtend extension rows.envRows, marks', caches', jobs'⟩
  refine ⟨output, extension, rfl, outBound, ?_⟩
  intro ans eq mq mans hQuery hAns
  subst r
  have grow := queryPrefixGrowth phys.core.terms ht pre
  cases q <;> cases mq <;> cases ans <;> cases mans <;> try contradiction
  all_goals
    obtain ⟨eq, operands⟩ := hQuery
    cases eq
    exact query_answer_sound original hinv hquiesc hps hnd hkn state grow operands hnoFree hlit pass hAns

/-! ### Read-only inspections (`get_decl`, `name_key`, `get_level`, `get_node`) -/

/-- `get_decl` on an unpoisoned input (`Rep`) returns an installed row whose handle `n` denotes
`nm` and which denotes an entry in `allRows k.entries` matching `nm`. -/
theorem get_decl_rep_sim {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {n : U32} {raw : env.Decl}
    (hrep : Rep s k g ctr)
    (hcall : parse.Input.get_decl s n = .ok (.Ok raw)) :
    ∃ nm, DenotesName s n nm ∧
      ∃ row ∈ Model.allRows k.entries, DenotesRow s raw row ∧ row.name = nm := by
  obtain ⟨_, _, _, rows, _⟩ := hrep
  have hit := (env_get_rows rows.envRows n raw).mp hcall
  obtain ⟨row, mem, den⟩ := rows.sound n raw hit
  exact ⟨row.name, rows.envRows.names n raw hit ▸ den.name, row, mem, den, rfl⟩

/-- `get_decl` on a failed input (`RepFailed`, co-signed Flag 2a-4): returns an installed row whose
handle `n` denotes `nm`, denoting some `row : Model.Row` with `row.name = nm` that agrees with
every accepted row `r ∈ allRows k.entries` sharing `nm`. -/
theorem get_decl_failed_sim {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {n : U32} {raw : env.Decl}
    (hfail : RepFailed s k g ctr)
    (hcall : parse.Input.get_decl s n = .ok (.Ok raw)) :
    ∃ nm row, DenotesName s n nm ∧ DenotesRow s raw row ∧ row.name = nm ∧
      ∀ r ∈ Model.allRows k.entries, r.name = nm → DenotesRow s raw r := by
  obtain ⟨_, _, phys, rows, _⟩ := hfail
  have hit := (env_get_rows phys.envRows n raw).mp hcall
  obtain ⟨row, den⟩ := denotesRow_total_of_wf phys hit
  have dn : DenotesName s n row.name := phys.envRows.names n raw hit ▸ den.name
  refine ⟨row.name, row, dn, den, rfl, ?_⟩
  intro r mem ename
  obtain ⟨handle, other, hother, dr⟩ := rows r mem
  have dh : DenotesName s handle row.name := by
    rw [← ename, ← phys.envRows.names handle other hother]
    exact dr.name
  rw [DenotesName.inj phys.keys dh dn, hit] at hother
  rw [Option.some.inj hother]
  exact dr

/-- `name_key` returns the exact cell in `s.env.name_keys` at `n` (forcing `n` in-range). -/
theorem name_key_phys_sim {s : parse.Input} {rows : U32 → Option env.Decl}
    {n : U32} {nk : env.NameKey}
    (hp : RepPhysFailed s rows)
    (hcall : parse.Input.name_key s n = .ok nk) :
    arenaCell s.env.name_keys n.val = some nk ∧ n.val < arenaLen s.env.name_keys := by
  unfold parse.Input.name_key env.Environment.name_key at hcall
  simp only [lift, bind_ok] at hcall
  have hcell := arenaCell_of_index (α := env.NameKey) hcall
  rw [Layered.Terms.cast_usize_val] at hcell
  exact ⟨hcell, hp.keys.tables.2.1.some_lt hcell⟩

/-- `get_level` returns the exact cell in `s.t.u.levels` at `l`. -/
theorem get_level_phys_sim {s : parse.Input} {rows : U32 → Option env.Decl}
    {l : U32} {u : level_ast.Univ}
    (hp : RepPhysFailed s rows)
    (hcall : parse.Input.get_level s l = .ok u) :
    arenaCell s.t.u.levels l.val = some u ∧ UnivNamesIn (arenaLen s.env.names) u := by
  unfold parse.Input.get_level at hcall
  simp only [lift, bind_ok] at hcall
  have hcell := arenaCell_of_index (α := level_ast.Univ) hcall
  rw [Layered.Terms.cast_usize_val] at hcell
  exact ⟨hcell, hp.termNames.levels _ _ hcell⟩

private theorem getElem?_of_index_usize {α : Type} {n : Usize} {a : Array α n} {i : Usize} {x : α}
    (h : a.index_usize i = Result.ok x) : a.val[i.val]? = some x := by
  unfold Array.index_usize at h
  split at h
  · exact (vis_not_ok h).elim
  · rename_i y hy
    cases Result.ok_injective h
    simpa using hy

private theorem query_unpack_cell {sc : scope_backend.Storage} {e : U32}
    {n : expr_ast.Node} {L : verified_arena.Arena level_ast.Univ} (hw : TermStoreOK L sc) (h : scope_backend.Storage.unpack sc e = Result.ok n) : termCell sc e.val = some n := by
  unfold scope_backend.Storage.unpack at h
  simp only [lift, bind_ok] at h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  have hcell : arenaCell sc.packed e.val = some p := by
    have := arenaCell_of_index (α := scope_backend.PackedNode) hp
    rwa [Layered.Terms.cast_usize_val] at this
  obtain ⟨raw, hraw⟩ := hw.decodes e (hw.store.packed.some_lt hcell)
  obtain ⟨nd, hnd⟩ := rawTermDenotes_cell hraw
  rw [termCell_eq, hcell, Option.bind_some] at hnd ⊢
  unfold packedTerm at hnd ⊢
  unfold scope_backend.Storage.unpack_packed scope_backend.PackedNode.decode_view at h
  cases hk : p.kind <;> simp only [hk, bind_ok] at h hnd ⊢
  case Bound | Free | «Sort» | App | Lam | Pi => cases Result.ok_injective h; rfl
  case Const =>
    obtain ⟨us, hus, h⟩ := bind_eq_ok h
    obtain ⟨levels, hl, _⟩ := Option.bind_eq_some_iff.mp hnd
    have hl' := const_universe_args_spec hw.store.level_args hw.store.levelArgsBound hl hus
    rw [hl, ← hl']
    simp only [smallvec.SmallVec.into_vec, bind_ok] at h
    unfold expr_ast.universe_args.UniverseArgs.new at h
    simp only [alloc.vec.Vec.is_empty, bind_ok, lift] at h
    unfold universeArgsOfList
    by_cases he : us.data.val = []
    · simp only [he, List.isEmpty_nil, ↓reduceIte, bind_ok] at h ⊢
      cases Result.ok_injective h
      simp
    · have hne : us.data.val.isEmpty = false := by simpa using he
      simp only [hne, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
      cases Result.ok_injective h
      simp only [Option.bind_eq_bind, Option.bind_some, he, ↓reduceIte, dite_eq_left (alloc.vec.Vec.property us.data)]
      congr
      exact Slice.ext _ _ (by rw [Slice.from_val]; rfl)
  case Let | Proj =>
    obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
    obtain ⟨a, ha, hnv⟩ := bind_eq_ok hnv
    obtain ⟨v, hv, hnv⟩ := bind_eq_ok hnv
    obtain ⟨b, hb, hnv⟩ := bind_eq_ok hnv
    cases Result.ok_injective hnv
    dsimp only at h
    cases Result.ok_injective h
    unfold scope_backend.Storage.unpack_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once at ha
    simp only [lift, bind_ok] at ha
    have hx := arenaCell_of_index (a := sc.extra) ha
    rw [Layered.Terms.cast_usize_val] at hx
    have h0 := getElem?_of_index_usize hv
    have h1 := getElem?_of_index_usize hb
    have hz0 : (0#usize).val = 0 := rfl
    have hz1 : (1#usize).val = 1 := rfl
    rw [hz0] at h0
    rw [hz1] at h1
    simp only [hx, Option.bind_eq_bind, Option.bind_some, h0, h1]
  case Nat =>
    simp only [lift, bind_ok] at h
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    simp only [alloc.sync.Arc.clone] at h
    cases Result.ok_injective h
    have hx := arenaCell_of_index (a := sc.nats) ha
    rw [Layered.Terms.cast_usize_val] at hx
    simp [hx]
  case Str =>
    simp only [lift, bind_ok] at h
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    simp only [alloc.sync.Arc.clone] at h
    cases Result.ok_injective h
    have hx := arenaCell_of_index (a := sc.strs) ha
    rw [Layered.Terms.cast_usize_val] at hx
    simp [hx]

/-- `get_node` returns the node `s.t.scope` decodes at `e`. -/
theorem get_node_phys_sim {s : parse.Input} {rows : U32 → Option env.Decl}
    {e : U32} {nd : expr_ast.Node}
    (hp : RepPhysFailed s rows)
    (hcall : parse.Input.get_node s e = .ok nd) :
    termCell s.t.scope e.val = some nd ∧ NodeNamesIn (arenaLen s.env.names) nd := by
  simp only [parse.Input.get_node, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at hcall
  have hc := query_unpack_cell hp.terms.store.terms hcall
  exact ⟨hc, hp.termNames.nodes _ _ hc⟩

end Layered.Stateful
