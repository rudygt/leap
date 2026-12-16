import Layered.Stateful.Declare
import Layered.Stateful.PackedTermFrames
import Layered.Stateful.PackedRewind
import Layered.Stateful.PackedNestedFrames

/-!
# Milestone 3 Row N4: `check_zero_rank` and `check_zero_rank_inner` helper split (`inductive.rs`, `fd7185ea7f`)

Complete statement decomposition for Row N4 of `stateful-layer-m3-inductive.md` (§§2.2, 2.4) against
the `fd7185ea7f` extraction (`inductive.rs:2376-2663, 3350-3567`):
- Handle/name well-formedness bundles for `inductive.Ind`, `inductive.Ctor`, and `inductive.Nested`
  (`IndHandlesIn`, `IndNamesIn`, `CtorHandlesIn`, `CtorNamesIn`, name-blind `NestedTermsWF`, and
  full `NestedWF`);
- Pure/read-only N4 helpers (`collect_tmpl_ctor_tys_spec`, `collect_block_ctors_spec`,
  `find_nested_key_spec`, `zero_rank_peel_domains_spec`, `zero_rank_scan_field_spec`,
  `zero_rank_scan_ctor_spec`, `zero_rank_scan_family_spec`, `zero_rank_kahn_order_sound`,
  `zero_rank_check_acyclic_spec`);
- Name-blind template-run frames under `EngineTermsPhysOK` / `TermsPhysOK` (Flag 2a-7, no global
  `TermNamesIn` while synthetic `local_names` ids live in `input.t`):
  `nested_fresh_local_name_spec`, `zero_rank_param_locals_terms_frame`,
  `nested_new_template_terms_frame`, `nested_bind_terms_frame`,
  `nested_instantiate_params_frame`, `nested_add_auxiliary_ctor_terms_frame`,
  `nested_add_auxiliary_terms_frame`,
  `nested_replace_ctors_terms_frame`, `zero_rank_ordinary_family_spec`,
  `zero_rank_nested_family_spec`;
- Top-level `check_zero_rank_inner_terms_frame`, `zero_rank_rewind_restores_phys` (using
  `term.Terms.checkpoint` / `term.Terms.rewind`), and `check_zero_rank_frame`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Leap.Refinement.Fixpoint
open Layered.Terms Layered.Check Layered.Session Layered.Sim

namespace Layered.Stateful

/-- Full well-formedness of a non-template `inductive.Nested` state against `s`. -/
structure NestedWF (nst : inductive.Nested) (s : parse.Input) : Prop where
  terms : NestedTermsWF nst s.t
  noLocalNames : nst.local_names = none
  ps : ∀ p ∈ nst.ps.val, p.val < arenaLen s.env.names
  inds : ∀ ind ∈ nst.inds.val, IndNamesIn (arenaLen s.env.names) ind
  indNames : ∀ n ∈ nst.ind_names.val, n.val < arenaLen s.env.names
  ctors : ∀ c ∈ nst.ctors.val, CtorNamesIn (arenaLen s.env.names) c
  mappingNames : ∀ p ∈ nst.mapping.val, p.1.val < arenaLen s.env.names
  ctorMapping : ∀ t ∈ nst.ctor_mapping.val,
    t.1.val < arenaLen s.env.names ∧ t.2.1.val < arenaLen s.env.names ∧
    t.2.2.val < arenaLen s.env.names
  skipNames : ∀ n ∈ nst.skip_containers.val, n.val < arenaLen s.env.names

/-- All template constructor types and block constructors in a zero-rank family entry lie in `t`. -/
def ZeroRankFamilyHandlesIn (t : term.Terms)
    (family : List (Usize × alloc.vec.Vec U32 × alloc.vec.Vec inductive.Ctor)) : Prop :=
  ∀ entry ∈ family,
    (∀ ty ∈ entry.2.1.val, ty.val < termLen t.scope) ∧
    (∀ c ∈ entry.2.2.val, CtorHandlesIn t c)

/-! ### Pure/read-only Row N4 helpers (`inductive.rs:3350-3567`) -/

private theorem collectTmplCtorTysLoop (parent : U32) :
    ∀ it acc out, inductive.collect_tmpl_ctor_tys_loop it parent acc = .ok out →
      out.val = acc.val ++ ((sliceRest it).filter (fun c => c.induct == parent)).map (fun c => c.d.ty) := by
  partial_induct inductive.collect_tmpl_ctor_tys_loop
  intro loop ih it acc out call
  obtain ⟨⟨step, it'⟩, iter, call⟩ := bind_eq_ok call
  obtain ⟨head, tail⟩ := slice_next_rest iter
  cases src : sliceRest it with
  | nil =>
    simp only [src, List.head?_nil] at head
    subst step
    cases Result.ok_injective call
    simp
  | cons c cs =>
    simp only [src, List.head?_cons, List.tail_cons] at head tail
    subst step
    change (if c.induct = parent then alloc.vec.Vec.push acc c.d.ty >>= loop it'
      else loop it' acc) = .ok out at call
    split at call
    · rename_i same
      obtain ⟨acc', push, call⟩ := bind_eq_ok call
      rw [ih _ _ _ call, tail, Layered.Check.vec_push_val push]
      simp [same, List.append_assoc]
    · rename_i other
      rw [ih _ _ _ call, tail]
      simp [other]

/-- `collect_tmpl_ctor_tys`: filters `ctors` to those with `c.induct == induct` and projects `c.d.ty`. -/
theorem collect_tmpl_ctor_tys_spec {ctors : Slice inductive.Ctor} {induct : U32}
    {out : alloc.vec.Vec U32}
    (hcall : inductive.collect_tmpl_ctor_tys ctors induct = .ok out) :
    out.val = (ctors.val.filter (fun c => c.induct == induct)).map (fun c => c.d.ty) := by
  unfold inductive.collect_tmpl_ctor_tys at hcall
  obtain ⟨it, start, call⟩ := bind_eq_ok hcall
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at start
  cases Result.ok_injective start
  simpa [sliceRest, alloc.vec.Vec.new] using collectTmplCtorTysLoop induct _ _ _ call

private theorem ctorClone {c c' : inductive.Ctor}
    (call : inductive.Ctor.Insts.CoreCloneClone.clone c = .ok c') : c' = c := by
  unfold inductive.Ctor.Insts.CoreCloneClone.clone at call
  obtain ⟨decl, clone, call⟩ := bind_eq_ok call
  have eq := decl_clone_eq clone
  subst decl
  simp only [core.clone.impls.CloneU32.clone, core.clone.impls.CloneUsize.clone, lift, bind_ok] at call
  cases Result.ok_injective call
  cases c
  rfl

private theorem collectBlockCtorsLoop (parent : U32) :
    ∀ it acc out, inductive.collect_block_ctors_loop it parent acc = .ok out →
      out.val = acc.val ++ (sliceRest it).filter (fun c => c.induct == parent) := by
  partial_induct inductive.collect_block_ctors_loop
  intro loop ih it acc out call
  obtain ⟨⟨step, it'⟩, iter, call⟩ := bind_eq_ok call
  obtain ⟨head, tail⟩ := slice_next_rest iter
  cases src : sliceRest it with
  | nil =>
    simp only [src, List.head?_nil] at head
    subst step
    cases Result.ok_injective call
    simp
  | cons c cs =>
    simp only [src, List.head?_cons, List.tail_cons] at head tail
    subst step
    change (if c.induct = parent then
      inductive.Ctor.Insts.CoreCloneClone.clone c >>= fun c' =>
        alloc.vec.Vec.push acc c' >>= loop it'
      else loop it' acc) = .ok out at call
    split at call
    · rename_i same
      obtain ⟨c', clone, call⟩ := bind_eq_ok call
      obtain ⟨acc', push, call⟩ := bind_eq_ok call
      have collected := ih _ _ _ call
      rw [ctorClone clone] at push
      rw [collected, tail, Layered.Check.vec_push_val push]
      simp [same, List.append_assoc]
    · rename_i other
      rw [ih _ _ _ call, tail]
      simp [other]

/-- `collect_block_ctors`: filters `ctors` to those with `c.induct == induct`. -/
theorem collect_block_ctors_spec {ctors : Slice inductive.Ctor} {induct : U32}
    {out : alloc.vec.Vec inductive.Ctor}
    (hcall : inductive.collect_block_ctors ctors induct = .ok out) :
    out.val = ctors.val.filter (fun c => c.induct == induct) := by
  unfold inductive.collect_block_ctors at hcall
  obtain ⟨it, start, call⟩ := bind_eq_ok hcall
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at start
  cases Result.ok_injective start
  simpa [sliceRest, alloc.vec.Vec.new] using collectBlockCtorsLoop induct _ _ _ call

private theorem findNestedKeyLoop (mapping : Slice (U32 × U32)) (t : term.Terms) (inst_occ : U32) :
    ∀ i out, inductive.find_nested_key_loop mapping t inst_occ i = .ok out →
      (∀ aux, out = some aux →
        ∃ (j : Nat), ∃ cand, mapping.val[j]? = some (aux, cand) ∧
          term.Terms.same_nested_key t cand inst_occ = .ok true) ∧
      (out = none →
        ∀ p ∈ mapping.val.drop i.val, term.Terms.same_nested_key t p.2 inst_occ = .ok false) := by
  partial_induct inductive.find_nested_key_loop
  intro loop ih i out call
  dsimp only at call
  split at call
  · rename_i inRange
    obtain ⟨⟨aux, cand⟩, auxRead, call⟩ := bind_eq_ok call
    obtain ⟨⟨aux', cand'⟩, candRead, call⟩ := bind_eq_ok call
    have same := Prod.mk.inj (Result.ok_injective (auxRead.symm.trans candRead))
    obtain ⟨rfl, rfl⟩ := same
    have read := Layered.Nbe.slice_index_usize_eq auxRead
    obtain ⟨equal, compare, call⟩ := bind_eq_ok call
    split at call
    · rename_i success
      cases Result.ok_injective call
      refine ⟨?_, by simp⟩
      intro named eq
      cases Option.some.inj eq
      exact ⟨i.val, cand, read, by simpa [success] using compare⟩
    · rename_i different
      obtain ⟨next, increment, call⟩ := bind_eq_ok call
      have below : i.val < mapping.val.length := by simpa [Slice.len] using inRange
      have nextVal : next.val = i.val + 1 := by
        rw [← Result.ok_injective increment]
        exact Leap.Refinement.Models.usize_wrapping_add_val _ _ (by have bound := mapping.bound; scalar_tac)
      have drop : mapping.val.drop i.val = (aux, cand) :: mapping.val.drop next.val := by
        rw [nextVal, ← List.cons_getElem_drop_succ (h := below)]
        have entry : mapping.val[i.val] = (aux, cand) := by
          apply Option.some.inj
          rw [← List.getElem?_eq_getElem below]
          exact read
        rw [entry]
      obtain ⟨someKey, noKey⟩ := ih _ _ call
      refine ⟨someKey, fun missing p mem => ?_⟩
      rw [drop, List.mem_cons] at mem
      rcases mem with rfl | rest
      · simpa [Bool.eq_false_of_not_eq_true different] using compare
      · exact noKey missing p rest
  · rename_i notInRange
    cases Result.ok_injective call
    have le : mapping.val.length ≤ i.val := by
      exact Nat.le_of_not_gt (by simpa [Slice.len] using notInRange)
    simp [List.drop_eq_nil_of_le le]

/-- `find_nested_key`: linear search over `mapping` using `Terms.same_nested_key`. -/
theorem find_nested_key_spec {mapping : Slice (U32 × U32)} {t : term.Terms}
    {inst_occ : U32} {res : Option U32}
    (hcall : inductive.find_nested_key mapping t inst_occ = .ok res) :
    (∀ aux, res = some aux →
      ∃ (i : Nat), ∃ cand_occ, mapping.val[i]? = some (aux, cand_occ) ∧
        term.Terms.same_nested_key t cand_occ inst_occ = .ok true) ∧
    (res = none →
      ∀ p ∈ mapping.val, term.Terms.same_nested_key t p.2 inst_occ = .ok false) := by
  simpa using findNestedKeyLoop mapping t inst_occ 0#usize res hcall

/-- Syntactic peeling of `k` leading `Pi` binders from `cur` to `body` in `sc`. -/
inductive PeelsPis (sc : scope_backend.Storage) : Nat → U32 → U32 → Prop where
  | zero {cur} : PeelsPis sc 0 cur cur
  | succ {k cur dom body out} :
      termCell sc cur.val = some (.Pi dom body) →
      PeelsPis sc k body out →
      PeelsPis sc (k + 1) cur out

/-- Syntactic peeling of leading `Pi` domains `doms` starting at `cur` in `sc`. -/
inductive PeelsPiDomains (sc : scope_backend.Storage) : List U32 → U32 → Prop where
  | nil {cur} : PeelsPiDomains sc ([] : List _) cur
  | cons {dom doms cur body} :
      termCell sc cur.val = some (.Pi dom body) →
      PeelsPiDomains sc doms body →
      PeelsPiDomains sc (dom :: doms) cur

private theorem peelDomainsLoop0Terms (arity_msg : Str) (t : term.Terms) :
    ∀ (iter : core.ops.range.Range Usize) (cur : U32)
      (out : Sum U32 (error_ast.Error error.Diagnostic)),
      inductive.zero_rank_peel_domains_loop0 arity_msg iter t cur = .ok out →
      TermsPhysOK t → cur.val < termLen t.scope →
      match out with
      | Sum.inl cur' =>
          cur'.val < termLen t.scope ∧
          PeelsPis t.scope (iter.«end».val - iter.start.val) cur cur'
      | Sum.inr _ => True := by
  partial_induct inductive.zero_rank_peel_domains_loop0
  intro loop ih iter cur out run ht hcur
  dsimp only at run
  obtain ⟨⟨step, iter1⟩, nextCall, run⟩ := bind_eq_ok run
  rcases range_next_cases nextCall with ⟨endReached, rfl, _⟩ | ⟨valid, rfl, bumped, endEq⟩
  · cases Result.ok_injective run
    refine ⟨hcur, ?_⟩
    rw [Nat.sub_eq_zero_of_le endReached]
    exact PeelsPis.zero
  · simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at run
    obtain ⟨view, read, run⟩ := bind_eq_ok run
    have shape := view_node_spec read
    cases view with
    | Pi dom body =>
      have cell : termCell t.scope cur.val = some (.Pi dom body) := by simpa using shape
      obtain ⟨_, bodyIn⟩ := children_lt_of_storeOK ht.store shape
      have hrec := ih iter1 body out run ht bodyIn
      cases out with
      | inr _ => trivial
      | inl cur' =>
        obtain ⟨bound, peels⟩ := hrec
        refine ⟨bound, ?_⟩
        have hend : iter1.«end» = iter.«end» := endEq
        have hk : iter.«end».val - iter.start.val =
            (iter1.«end».val - iter1.start.val) + 1 := by
          rw [hend]
          omega
        rw [hk]
        exact PeelsPis.succ cell peels
    | _ =>
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      cases Result.ok_injective run
      trivial

private theorem peelDomainsLoop1Terms (field_msg : Str) (t : term.Terms) :
    ∀ (iter : core.ops.range.Range Usize) (cur : U32) (domains : alloc.vec.Vec U32)
      (out : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)),
      inductive.zero_rank_peel_domains_loop1 field_msg iter t cur domains = .ok out →
      TermsPhysOK t → cur.val < termLen t.scope →
      (∀ d ∈ domains.val, d.val < termLen t.scope) →
      match out with
      | .Ok outDoms =>
          (∀ d ∈ outDoms.val, d.val < termLen t.scope) ∧
          outDoms.val.length = domains.val.length + (iter.«end».val - iter.start.val) ∧
          ∃ added, outDoms.val = domains.val ++ added ∧
            PeelsPiDomains t.scope added cur
      | .Err _ => True := by
  partial_induct inductive.zero_rank_peel_domains_loop1
  intro loop ih iter cur domains out run ht hcur hdoms
  dsimp only at run
  obtain ⟨⟨step, iter1⟩, nextCall, run⟩ := bind_eq_ok run
  rcases range_next_cases nextCall with ⟨endReached, rfl, _⟩ | ⟨valid, rfl, bumped, endEq⟩
  · cases Result.ok_injective run
    refine ⟨hdoms, ?_, [], ?_, PeelsPiDomains.nil⟩
    · rw [Nat.sub_eq_zero_of_le endReached, Nat.add_zero]
    · simp
  · simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at run
    obtain ⟨view, read, run⟩ := bind_eq_ok run
    have shape := view_node_spec read
    cases view with
    | Pi dom body =>
      have cell : termCell t.scope cur.val = some (.Pi dom body) := by simpa using shape
      obtain ⟨domIn, bodyIn⟩ := children_lt_of_storeOK ht.store shape
      obtain ⟨domains1, push, run⟩ := bind_eq_ok run
      have hdomains1 : ∀ d ∈ domains1.val, d.val < termLen t.scope := by
        intro d mem
        rw [Layered.Nbe.vec_push push, List.mem_append, List.mem_singleton] at mem
        rcases mem with old | rfl
        · exact hdoms d old
        · exact domIn
      have hrec := ih iter1 body domains1 out run ht bodyIn hdomains1
      cases out with
      | Err _ => trivial
      | Ok outDoms =>
        obtain ⟨outBounds, lenEq, added, outEq, peels⟩ := hrec
        refine ⟨outBounds, ?_, dom :: added, ?_, ?_⟩
        · rw [lenEq, Layered.Nbe.vec_push push, List.length_append, List.length_singleton]
          have hend : iter1.«end».val = iter.«end».val := by rw [endEq]
          omega
        · rw [outEq, Layered.Nbe.vec_push push]
          simp only [List.append_assoc, List.singleton_append]
        · exact PeelsPiDomains.cons cell peels
    | _ =>
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      cases Result.ok_injective run
      trivial

/-- `zero_rank_peel_domains`: skips `skip` leading `Pi`s and collects the next `fields` `Pi`
domains, all in range of `t.scope`. -/
theorem zero_rank_peel_domains_spec {t : term.Terms} {cur : U32} {skip fields : Usize}
    {arity_msg field_msg : Str} {doms : alloc.vec.Vec U32}
    (ht : TermsPhysOK t) (hcur : cur.val < termLen t.scope)
    (hcall : inductive.zero_rank_peel_domains t cur skip fields arity_msg field_msg =
      .ok (.Ok doms)) :
    doms.val.length = fields.val ∧
    (∀ d ∈ doms.val, d.val < termLen t.scope) ∧
    ∃ mid, mid.val < termLen t.scope ∧
      PeelsPis t.scope skip.val cur mid ∧ PeelsPiDomains t.scope doms.val mid := by
  unfold inductive.zero_rank_peel_domains at hcall
  obtain ⟨stage, loop0Call, hcall⟩ := bind_eq_ok hcall
  cases stage with
  | inr err =>
    cases Result.ok_injective hcall
  | inl cur1 =>
    obtain ⟨cur1Bound, peelsPis⟩ :=
      peelDomainsLoop0Terms arity_msg t { start := 0#usize, «end» := skip } cur
        (Sum.inl cur1) loop0Call ht hcur
    have peelsPis' : PeelsPis t.scope skip.val cur cur1 := by simpa using peelsPis
    simp only at hcall
    obtain ⟨domsBound, lenEq, added, domsEq, peelsDoms⟩ :=
      peelDomainsLoop1Terms field_msg t { start := 0#usize, «end» := fields } cur1
        (alloc.vec.Vec.with_capacity U32 fields) (.Ok doms) hcall ht cur1Bound
        (by simp [alloc.vec.Vec.with_capacity])
    have lenDoms : doms.val.length = fields.val := by
      simpa [alloc.vec.Vec.with_capacity] using lenEq
    have domsEq' : doms.val = added := by
      simpa [alloc.vec.Vec.with_capacity] using domsEq
    refine ⟨lenDoms, domsBound, ⟨cur1, cur1Bound, peelsPis', ?_⟩⟩
    rw [domsEq']
    exact peelsDoms

/-- Syntactic constant-mention reachability in `sc` matching `zero_rank_scan_field`'s DFS
(`inductive.rs:3508-3535`, following `App`/`Pi`/`Lam`/`Let`/`Proj` children). -/
inductive ZeroRankNodeReaches (sc : scope_backend.Storage) : U32 → U32 → Prop where
  | refl {e} : ZeroRankNodeReaches sc e e
  | appL {e a b x} : termCell sc e.val = some (.App a b) →
      ZeroRankNodeReaches sc a x → ZeroRankNodeReaches sc e x
  | appR {e a b x} : termCell sc e.val = some (.App a b) →
      ZeroRankNodeReaches sc b x → ZeroRankNodeReaches sc e x
  | piL {e a b x} : termCell sc e.val = some (.Pi a b) →
      ZeroRankNodeReaches sc a x → ZeroRankNodeReaches sc e x
  | piR {e a b x} : termCell sc e.val = some (.Pi a b) →
      ZeroRankNodeReaches sc b x → ZeroRankNodeReaches sc e x
  | lamL {e a b x} : termCell sc e.val = some (.Lam a b) →
      ZeroRankNodeReaches sc a x → ZeroRankNodeReaches sc e x
  | lamR {e a b x} : termCell sc e.val = some (.Lam a b) →
      ZeroRankNodeReaches sc b x → ZeroRankNodeReaches sc e x
  | letTy {e a b c x} : termCell sc e.val = some (.Let a b c) →
      ZeroRankNodeReaches sc a x → ZeroRankNodeReaches sc e x
  | letVal {e a b c x} : termCell sc e.val = some (.Let a b c) →
      ZeroRankNodeReaches sc b x → ZeroRankNodeReaches sc e x
  | letBody {e a b c x} : termCell sc e.val = some (.Let a b c) →
      ZeroRankNodeReaches sc c x → ZeroRankNodeReaches sc e x
  | proj {e nm idx a x} : termCell sc e.val = some (.Proj nm idx a) →
      ZeroRankNodeReaches sc a x → ZeroRankNodeReaches sc e x

/-- Constant handle `n` is syntactically mentioned inside one of `roots` in `sc`. -/
def ZeroRankMentionsConst (sc : scope_backend.Storage) (roots : List U32) (n : U32) : Prop :=
  ∃ r ∈ roots, ∃ e ls, ZeroRankNodeReaches sc r e ∧ termCell sc e.val = some (.Const n ls)

/-- Syntactic spine decomposition `App (... (App hd a₁) ...) aₖ` in `sc` where `hd` is not an `App`. -/
inductive SpineOf (sc : scope_backend.Storage) : U32 → U32 → List U32 → Prop where
  | head {e} : (∀ a b, termCell sc e.val ≠ some (.App a b)) → SpineOf sc e e ([] : List _)
  | app {e a b hd args} : termCell sc e.val = some (.App a b) →
      SpineOf sc a hd args → SpineOf sc e hd (args ++ [b])

/-- Syntactic maximal `Pi` peeling of `e` into `(doms, tail)` where `tail` is not a `Pi`. -/
inductive PeelAllPis (sc : scope_backend.Storage) : U32 → List U32 → U32 → Prop where
  | done {e} : (∀ d b, termCell sc e.val ≠ some (.Pi d b)) → PeelAllPis sc e ([] : List _) e
  | step {e d b doms tail} : termCell sc e.val = some (.Pi d b) →
      PeelAllPis sc b doms tail → PeelAllPis sc e (d :: doms) tail

/-- The root list `zero_rank_scan_field` scans for unmatched auxiliary mentions on field pair
`(ti, bi)` (`inductive.rs:3480-3506`): if `bi`'s peeled spine head matches `target_map[tau]`
for `ti`'s peeled spine head `tau`, scan `pi_doms ++ b_args`; otherwise scan `[bi]`. -/
def ZeroRankFieldScanRoots (sc : scope_backend.Storage) (target_map : U32 → Option U32)
    (ti bi : U32) (roots : List U32) : Prop :=
  ∃ tDoms tTail th tArgs bDoms bTail bh bArgs,
    PeelAllPis sc ti tDoms tTail ∧ SpineOf sc tTail th tArgs ∧
    PeelAllPis sc bi bDoms bTail ∧ SpineOf sc bTail bh bArgs ∧
    let expectedAux := match termCell sc th.val with
      | some (.Const tau _) => target_map tau
      | _ => none
    let matched := match expectedAux, termCell sc bh.val with
      | some exp, some (.Const h _) => h == exp
      | _, _ => false
    roots = if matched then bDoms ++ bArgs else [bi]

private theorem lawfulEq_pair_usize :
    Layered.Check.LawfulEq (Pair.Insts.CoreCmpEq core.cmp.EqUsize core.cmp.EqUsize) := by
  intro a b
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  change Pair.Insts.CoreCmpPartialEqPair.eq _ _ (a1, a2) (b1, b2) = _
  unfold Pair.Insts.CoreCmpPartialEqPair.eq
  rw [Leap.Refinement.Models.eqSpec_usize a1 b1]
  by_cases h1 : a1 = b1
  · subst h1
    simp only [decide_true, bind_ok, ↓reduceIte]
    by_cases h2 : a2 = b2 <;> simp [liftFun2, core.cmp.impls.PartialEqUsize.eq, h2]
  · simp [h1]

private theorem setMem_iff_hashSetMem {K S A : Type}
    {st : std.collections.hash.set.HashSet K S A} {k : K} :
    Layered.Check.SetMem st k ↔ Leap.Refinement.Models.hashSetMem st k := by
  simp [Layered.Check.SetMem, Leap.Refinement.Models.hashSetMem, KernelModel.FiniteMap.lookup,
    List.find?_isSome]

private theorem view_node_pi_eq {sc : scope_backend.Storage} {e : U32} {nv : scope_backend.NodeView}
    (hview : scope_backend.Storage.view_node sc e = .ok nv) {d b : U32}
    (hcell : termCell sc e.val = some (.Pi d b)) : nv = .Pi d b := by
  have hcg := view_node_cell hview hcell
  cases nv with
  | Pi x y =>
    dsimp only at hcg
    cases hcg
    rfl
  | _ => simp at hcg

private theorem view_node_app_eq {sc : scope_backend.Storage} {e : U32} {nv : scope_backend.NodeView}
    (hview : scope_backend.Storage.view_node sc e = .ok nv) {f a : U32}
    (hcell : termCell sc e.val = some (.App f a)) : nv = .App f a := by
  have hcg := view_node_cell hview hcell
  cases nv with
  | App x y =>
    dsimp only at hcg
    cases hcg
    rfl
  | _ => simp at hcg

private theorem peelAllPis_unique {sc : scope_backend.Storage} {e : U32}
    {doms₁ doms₂ : List U32} {tail₁ tail₂ : U32}
    (h₁ : PeelAllPis sc e doms₁ tail₁) (h₂ : PeelAllPis sc e doms₂ tail₂) :
    doms₁ = doms₂ ∧ tail₁ = tail₂ := by
  induction h₁ generalizing doms₂ tail₂ with
  | done hnot =>
    cases h₂ with
    | done _ => exact ⟨rfl, rfl⟩
    | step hcell _ => exact absurd hcell (hnot _ _)
  | step hcell hrest ih =>
    cases h₂ with
    | done hnot => exact absurd hcell (hnot _ _)
    | step hcell₂ hrest₂ =>
      rw [hcell] at hcell₂
      cases hcell₂
      obtain ⟨hd, ht⟩ := ih hrest₂
      exact ⟨by rw [hd], ht⟩

private theorem spineOf_unique {sc : scope_backend.Storage} {e : U32}
    {hd₁ hd₂ : U32} {args₁ args₂ : List U32}
    (h₁ : SpineOf sc e hd₁ args₁) (h₂ : SpineOf sc e hd₂ args₂) :
    hd₁ = hd₂ ∧ args₁ = args₂ := by
  induction h₁ generalizing hd₂ args₂ with
  | head hnot =>
    cases h₂ with
    | head _ => exact ⟨rfl, rfl⟩
    | app hcell _ => exact absurd hcell (hnot _ _)
  | app hcell hrest ih =>
    cases h₂ with
    | head hnot => exact absurd hcell (hnot _ _)
    | app hcell₂ hrest₂ =>
      rw [hcell] at hcell₂
      cases hcell₂
      obtain ⟨hh, ha⟩ := ih hrest₂
      exact ⟨hh, by rw [ha]⟩

private theorem spineLoopOf (sc : scope_backend.Storage) :
    ∀ (head : U32) (args : small_args.Arguments) (out : U32 × small_args.Arguments),
      verified_structural.spine_loop head sc args = .ok out →
      ArgsOK args →
      ∃ extra, ArgsOK out.2 ∧ SpineOf sc head out.1 extra ∧
        argsVal out.2 = argsVal args ++ extra.reverse := by
  partial_induct verified_structural.spine_loop
  intro loop ih head args out run hok
  dsimp only at run
  obtain ⟨view, read, run⟩ := bind_eq_ok run
  cases view with
  | App f a =>
    obtain ⟨args1, pushCall, run⟩ := bind_eq_ok run
    obtain ⟨hok1, hv1⟩ := args_push hok pushCall
    obtain ⟨extra, hokOut, hspine, hval⟩ := ih f args1 out run hok1
    have hcell : termCell sc head.val = some (.App f a) := by simpa using view_node_spec read
    refine ⟨extra ++ [a], hokOut, SpineOf.app hcell hspine, ?_⟩
    rw [hval, hv1, List.append_assoc, List.reverse_append, List.reverse_singleton]
  | _ =>
    cases Result.ok_injective run
    refine ⟨[], hok, SpineOf.head ?_, by simp⟩
    intro f a hcell
    have hview := view_node_app_eq read hcell
    cases hview

private theorem terms_spine_SpineOf {t : term.Terms} {e h : U32} {args : small_args.Arguments}
    (hs : term.Terms.spine t e = .ok (h, args)) :
    SpineOf t.scope e h (argsVal args) := by
  unfold term.Terms.spine verified_structural.spine at hs
  obtain ⟨a0, hnew, hs⟩ := bind_eq_ok hs
  obtain ⟨hok0, hv0⟩ := args_new hnew
  obtain ⟨⟨head1, a1⟩, hloop, hs⟩ := bind_eq_ok hs
  obtain ⟨a2, hrev, hs⟩ := bind_eq_ok hs
  obtain ⟨hEq, argsEq⟩ := Prod.mk.inj (Result.ok_injective hs)
  obtain ⟨extra, hok1, hspine, hval⟩ :=
    spineLoopOf t.scope e a0 (head1, a1) hloop hok0
  obtain ⟨_, hv2⟩ := args_reverse hok1 hrev
  have hva2 : argsVal a2 = extra := by
    rw [hv2, hval, hv0]
    simp
  rw [← hEq, ← argsEq]
  simpa [hva2] using hspine

private theorem scanFieldLoop0Terms (t : term.Terms) :
    ∀ (cur out : U32),
      inductive.zero_rank_scan_field_loop0 t cur = .ok out →
      TermsPhysOK t → cur.val < termLen t.scope →
      out.val < termLen t.scope ∧ ∃ doms, PeelAllPis t.scope cur doms out := by
  partial_induct inductive.zero_rank_scan_field_loop0
  intro loop ih cur out run ht hcur
  dsimp only at run
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at run
  obtain ⟨view, read, run⟩ := bind_eq_ok run
  cases view with
  | Pi dom body =>
    have shape := view_node_spec read
    have hcell : termCell t.scope cur.val = some (.Pi dom body) := by simpa using shape
    obtain ⟨_, bodyIn⟩ := children_lt_of_storeOK ht.store shape
    obtain ⟨bound, doms, peels⟩ := ih body out run ht bodyIn
    exact ⟨bound, dom :: doms, PeelAllPis.step hcell peels⟩
  | _ =>
    cases Result.ok_injective run
    refine ⟨hcur, [], PeelAllPis.done ?_⟩
    intro d b hcell
    have hview := view_node_pi_eq read hcell
    cases hview

private theorem scanFieldLoop1Terms (t : term.Terms) :
    ∀ (acc : alloc.vec.Vec U32) (cur : U32) (out : alloc.vec.Vec U32 × U32),
      inductive.zero_rank_scan_field_loop1 t acc cur = .ok out →
      TermsPhysOK t → cur.val < termLen t.scope →
      ∃ extra, out.1.val = acc.val ++ extra ∧
        PeelAllPis t.scope cur extra out.2 ∧
        out.2.val < termLen t.scope ∧ ∀ d ∈ extra, d.val < termLen t.scope := by
  partial_induct inductive.zero_rank_scan_field_loop1
  intro loop ih acc cur out run ht hcur
  dsimp only at run
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at run
  obtain ⟨view, read, run⟩ := bind_eq_ok run
  cases view with
  | Pi dom body =>
    have shape := view_node_spec read
    have hcell : termCell t.scope cur.val = some (.Pi dom body) := by simpa using shape
    obtain ⟨domIn, bodyIn⟩ := children_lt_of_storeOK ht.store shape
    obtain ⟨acc1, pushCall, run⟩ := bind_eq_ok run
    obtain ⟨extra, hv, peels, bound, bounds⟩ := ih acc1 body out run ht bodyIn
    refine ⟨dom :: extra, ?_, PeelAllPis.step hcell peels, bound, ?_⟩
    · rw [hv, Layered.Nbe.vec_push pushCall]
      simp
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact domIn
      · exact bounds d hd
  | _ =>
    cases Result.ok_injective run
    refine ⟨[], by simp, PeelAllPis.done ?_, hcur, by simp⟩
    intro d b hcell
    have hview := view_node_pi_eq read hcell
    cases hview

private def ScanEdgeGood
    (group_of : std.collections.hash.map.HashMap U32 Usize rustc_hash.FxBuildHasher alloc.alloc.Global)
    (g : Usize) (e : Usize × Usize) : Prop :=
  e.2 = g ∧ e.1 ≠ g ∧ ∃ n, group_of.contents.lookup n = some e.1

private theorem walkOK_step {sc : scope_backend.Storage}
    {seen seenNext : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {todo todo1 todoNext : alloc.vec.Vec U32} {e : U32}
    (hwalk : WalkOK (termCell sc) (fun _ => True) seen todo.val)
    (htodo : todo.val = todo1.val ++ [e])
    (hseen : ∀ q, SetMem seenNext q ↔ q = e ∨ SetMem seen q)
    (hnew : ∃ nd, termCell sc e.val = some nd ∧
      ∀ c ∈ nodeChildren nd, SetMem seenNext c ∨ c ∈ todoNext.val)
    (hpush : ∀ q, q ∈ todo1.val → q ∈ todoNext.val) :
    WalkOK (termCell sc) (fun _ => True) seenNext todoNext.val := by
  intro x hx
  rcases (hseen x).1 hx with rfl | hxOld
  · rcases hnew with ⟨nd, hcell, hkids⟩
    exact ⟨nd, hcell, trivial, hkids⟩
  · obtain ⟨nd, hcell, _, hkids⟩ := hwalk x hxOld
    refine ⟨nd, hcell, trivial, fun c hc => ?_⟩
    rcases hkids c hc with hsc | htc
    · exact Or.inl ((hseen c).2 (Or.inr hsc))
    · rw [htodo, List.mem_append, List.mem_singleton] at htc
      rcases htc with h1 | rfl
      · exact Or.inr (hpush c h1)
      · exact Or.inl ((hseen c).2 (Or.inl rfl))

private theorem seenConst_step {sc : scope_backend.Storage}
    {group_of : std.collections.hash.map.HashMap U32 Usize rustc_hash.FxBuildHasher alloc.alloc.Global}
    {g : Usize}
    {seen seenNext : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {edges edgesNext : std.collections.hash.set.HashSet (Usize × Usize)
      rustc_hash.FxBuildHasher alloc.alloc.Global} {e : U32}
    (hseen : ∀ q, SetMem seenNext q ↔ q = e ∨ SetMem seen q)
    (hmono : ∀ q, SetMem edges q → SetMem edgesNext q)
    (hcons : ∀ x n ls, SetMem seen x → termCell sc x.val = some (.Const n ls) →
      ∀ g', group_of.contents.lookup n = some g' → g' ≠ g ∧ SetMem edges (g', g))
    (hnewE : ∀ n ls, termCell sc e.val = some (.Const n ls) →
      ∀ g', group_of.contents.lookup n = some g' → g' ≠ g ∧ SetMem edgesNext (g', g)) :
    ∀ x n ls, SetMem seenNext x → termCell sc x.val = some (.Const n ls) →
      ∀ g', group_of.contents.lookup n = some g' → g' ≠ g ∧ SetMem edgesNext (g', g) := by
  intro x n ls hx hcell g' hgroup
  rcases (hseen x).1 hx with rfl | hxOld
  · exact hnewE n ls hcell g' hgroup
  · obtain ⟨hne, hed⟩ := hcons x n ls hxOld hcell g' hgroup
    exact ⟨hne, hmono (g', g) hed⟩

private theorem zeroRankNodeReaches_of_walkOK {sc : scope_backend.Storage}
    {seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {todo : List U32}
    (hwalk : WalkOK (termCell sc) (fun _ => True) seen todo)
    (htodo : todo = []) :
    ∀ {r x : U32}, SetMem seen r → ZeroRankNodeReaches sc r x → SetMem seen x := by
  have childrenSeen : ∀ {e nd c}, SetMem seen e → termCell sc e.val = some nd →
      c ∈ nodeChildren nd → SetMem seen c := by
    intro e nd c hse hcell hmem
    obtain ⟨nd', hnd', _, hkids⟩ := hwalk e hse
    rw [hcell] at hnd'
    cases hnd'
    rcases hkids c hmem with hs | htd
    · exact hs
    · simp [htodo] at htd
  have main : ∀ {r x : U32}, ZeroRankNodeReaches sc r x →
      SetMem seen r → SetMem seen x := by
    intro r x hreach
    induction hreach with
    | refl =>
      intro hsr
      exact hsr
    | appL hcell _ ih =>
      intro hsr
      exact ih (childrenSeen hsr hcell (by simp [nodeChildren]))
    | appR hcell _ ih =>
      intro hsr
      exact ih (childrenSeen hsr hcell (by simp [nodeChildren]))
    | piL hcell _ ih =>
      intro hsr
      exact ih (childrenSeen hsr hcell (by simp [nodeChildren]))
    | piR hcell _ ih =>
      intro hsr
      exact ih (childrenSeen hsr hcell (by simp [nodeChildren]))
    | lamL hcell _ ih =>
      intro hsr
      exact ih (childrenSeen hsr hcell (by simp [nodeChildren]))
    | lamR hcell _ ih =>
      intro hsr
      exact ih (childrenSeen hsr hcell (by simp [nodeChildren]))
    | letTy hcell _ ih =>
      intro hsr
      exact ih (childrenSeen hsr hcell (by simp [nodeChildren]))
    | letVal hcell _ ih =>
      intro hsr
      exact ih (childrenSeen hsr hcell (by simp [nodeChildren]))
    | letBody hcell _ ih =>
      intro hsr
      exact ih (childrenSeen hsr hcell (by simp [nodeChildren]))
    | proj hcell _ ih =>
      intro hsr
      exact ih (childrenSeen hsr hcell (by simp [nodeChildren]))
  intro r x hsr hreach
  exact main hreach hsr

private theorem scanFieldLoop2Finish
    {group_of : std.collections.hash.map.HashMap U32 Usize rustc_hash.FxBuildHasher alloc.alloc.Global}
    {t : term.Terms} {g : Usize}
    {seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {todo todo1 todoNext : alloc.vec.Vec U32} {e : U32}
    {edges edgesNext : std.collections.hash.set.HashSet (Usize × Usize)
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    {seenNext : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {outEdges : std.collections.hash.set.HashSet (Usize × Usize)
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    (htodoEq : todo.val = todo1.val ++ [e])
    (hrec :
      (∀ q, SetMem edgesNext q → SetMem outEdges q) ∧
      (∀ q, SetMem outEdges q → SetMem edgesNext q ∨ ScanEdgeGood group_of g q) ∧
      (∀ roots : List U32, (∀ r ∈ roots, SetMem seenNext r ∨ r ∈ todoNext.val) →
        ∀ r ∈ roots, ∀ x n ls, ZeroRankNodeReaches t.scope r x →
          termCell t.scope x.val = some (.Const n ls) →
          ∀ g', group_of.contents.lookup n = some g' →
            g' ≠ g ∧ SetMem outEdges (g', g)))
    (hseenOld : ∀ x, SetMem seen x → SetMem seenNext x)
    (holdTodo : ∀ x, x ∈ todo1.val → SetMem seenNext x ∨ x ∈ todoNext.val)
    (hnewSeenE : SetMem seenNext e)
    (hedgesIn : ∀ q, SetMem edges q → SetMem edgesNext q)
    (hedgesOut : ∀ q, SetMem edgesNext q → SetMem edges q ∨ ScanEdgeGood group_of g q) :
    (∀ q, SetMem edges q → SetMem outEdges q) ∧
    (∀ q, SetMem outEdges q → SetMem edges q ∨ ScanEdgeGood group_of g q) ∧
    (∀ roots : List U32, (∀ r ∈ roots, SetMem seen r ∨ r ∈ todo.val) →
      ∀ r ∈ roots, ∀ x n ls, ZeroRankNodeReaches t.scope r x →
        termCell t.scope x.val = some (.Const n ls) →
        ∀ g', group_of.contents.lookup n = some g' →
          g' ≠ g ∧ SetMem outEdges (g', g)) := by
  obtain ⟨hrecMono, hrecNew, hrecRoots⟩ := hrec
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    exact hrecMono q (hedgesIn q hq)
  · intro q hq
    rcases hrecNew q hq with hNext | hgood
    · rcases hedgesOut q hNext with hOrig | hgood2
      · exact Or.inl hOrig
      · exact Or.inr hgood2
    · exact Or.inr hgood
  · intro roots hroots r hr x n ls hreach hcell g' hgroup
    have hrootsNext : ∀ q ∈ roots, SetMem seenNext q ∨ q ∈ todoNext.val := by
      intro q hq
      rcases hroots q hq with hsq | htq
      · exact Or.inl (hseenOld q hsq)
      · rw [htodoEq, List.mem_append, List.mem_singleton] at htq
        rcases htq with h1 | rfl
        · exact holdTodo q h1
        · exact Or.inl hnewSeenE
    exact hrecRoots roots hrootsNext r hr x n ls hreach hcell g' hgroup

private theorem scanFieldLoop2Terms
    (group_of : std.collections.hash.map.HashMap U32 Usize rustc_hash.FxBuildHasher alloc.alloc.Global)
    (t : term.Terms) (g : Usize) :
    ∀ (todo : alloc.vec.Vec U32)
      (edges : std.collections.hash.set.HashSet (Usize × Usize) rustc_hash.FxBuildHasher alloc.alloc.Global)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (out : (core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
        std.collections.hash.set.HashSet (Usize × Usize) rustc_hash.FxBuildHasher alloc.alloc.Global),
      inductive.zero_rank_scan_field_loop2 group_of todo t g edges seen = .ok out →
      TermsPhysOK t →
      (∀ x ∈ todo.val, x.val < termLen t.scope) →
      WalkOK (termCell t.scope) (fun _ => True) seen todo.val →
      (∀ x n ls, SetMem seen x → termCell t.scope x.val = some (.Const n ls) →
        ∀ g', group_of.contents.lookup n = some g' →
          g' ≠ g ∧ SetMem edges (g', g)) →
      out.1 = .Ok () →
          (∀ e, SetMem edges e → SetMem out.2 e) ∧
          (∀ e, SetMem out.2 e → SetMem edges e ∨ ScanEdgeGood group_of g e) ∧
          (∀ (roots : List U32), (∀ r ∈ roots, SetMem seen r ∨ r ∈ todo.val) →
            ∀ r ∈ roots, ∀ x n ls, ZeroRankNodeReaches t.scope r x →
              termCell t.scope x.val = some (.Const n ls) →
              ∀ g', group_of.contents.lookup n = some g' →
                g' ≠ g ∧ SetMem out.2 (g', g)) := by
  partial_induct inductive.zero_rank_scan_field_loop2
  intro loop ih todo edges seen out run ht htodo hwalk hseen hresOk
  obtain ⟨res, outEdges⟩ := out
  dsimp only at run hresOk ⊢
  subst res
  peel run as ⟨p, popCall⟩
  obtain ⟨o, todo1⟩ := p
  rcases Layered.Check.vec_pop_spec popCall with ⟨rfl, htodoNil⟩ | ⟨e, rfl, htodoEq⟩
  · obtain ⟨_, houtEq⟩ := Prod.mk.inj (Result.ok_injective run)
    rw [← houtEq]
    refine ⟨?_, ?_, ?_⟩
    · intro q hq; exact hq
    · intro q hq; exact Or.inl hq
    · intro roots hroots r hr x n ls hreach hcell g' hgroup
      have hseenR : SetMem seen r := by
        rcases hroots r hr with h | ht
        · exact h
        · rw [htodoNil] at ht; simp at ht
      have hwalkNil := hwalk
      rw [htodoNil] at hwalkNil
      have hxSeen := zeroRankNodeReaches_of_walkOK hwalkNil rfl hseenR hreach
      exact hseen x n ls hxSeen hcell g' hgroup
  · peel run as ⟨p, insSeen⟩
    obtain ⟨b, seen1⟩ := p
    obtain ⟨_, hmFalse, hmEq⟩ :=
      Layered.Check.hashset_insert_mem _ _ _ Layered.Check.lawfulEq_u32 insSeen
    have hseen1E : SetMem seen1 e := (hmEq e).2 (Or.inl rfl)
    have hseen1Old : ∀ x, SetMem seen x → SetMem seen1 x :=
      fun x hx => (hmEq x).2 (Or.inr hx)
    have htodoBound1 : ∀ x ∈ todo1.val, x.val < termLen t.scope := by
      intro x hx
      exact htodo x (by rw [htodoEq]; exact List.mem_append_left _ hx)
    have finish {edgesNext : std.collections.hash.set.HashSet (Usize × Usize)
          rustc_hash.FxBuildHasher alloc.alloc.Global}
        {todoNext : alloc.vec.Vec U32}
        {seenNext : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
        (runNext : loop todoNext edgesNext seenNext = .ok (core.result.Result.Ok (), outEdges))
        (htodoBoundNext : ∀ x ∈ todoNext.val, x.val < termLen t.scope)
        (hwalkNext : WalkOK (termCell t.scope) (fun _ => True) seenNext todoNext.val)
        (hseenConstNext : ∀ x n ls, SetMem seenNext x →
          termCell t.scope x.val = some (.Const n ls) →
          ∀ g', group_of.contents.lookup n = some g' →
            g' ≠ g ∧ SetMem edgesNext (g', g))
        (hseenOld : ∀ x, SetMem seen x → SetMem seenNext x)
        (holdTodo : ∀ x, x ∈ todo1.val → SetMem seenNext x ∨ x ∈ todoNext.val)
        (hnewSeenE : SetMem seenNext e)
        (hedgesIn : ∀ q, SetMem edges q → SetMem edgesNext q)
        (hedgesOut : ∀ q, SetMem edgesNext q → SetMem edges q ∨ ScanEdgeGood group_of g q) :
        (∀ q, SetMem edges q → SetMem outEdges q) ∧
        (∀ q, SetMem outEdges q → SetMem edges q ∨ ScanEdgeGood group_of g q) ∧
        (∀ (roots : List U32), (∀ r ∈ roots, SetMem seen r ∨ r ∈ todo.val) →
          ∀ r ∈ roots, ∀ x n ls, ZeroRankNodeReaches t.scope r x →
            termCell t.scope x.val = some (.Const n ls) →
            ∀ g', group_of.contents.lookup n = some g' →
              g' ≠ g ∧ SetMem outEdges (g', g)) := by
      have hrec := ih todoNext edgesNext seenNext (core.result.Result.Ok (), outEdges) runNext ht
        htodoBoundNext hwalkNext hseenConstNext rfl
      exact scanFieldLoop2Finish htodoEq hrec hseenOld holdTodo hnewSeenE hedgesIn hedgesOut
    cases b with
    | true =>
      simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at run
      obtain ⟨view, read, run⟩ := bind_eq_ok run
      have heMem : e ∈ todo.val := by rw [htodoEq]; simp
      have heBound : e.val < termLen t.scope := htodo e heMem
      obtain ⟨raw, hraw⟩ := ht.store.terms.decodes e heBound
      obtain ⟨nd, hcell⟩ := rawTermDenotes_cell hraw
      have viewOK := view_node_cell read hcell
      cases view <;> simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at viewOK run
      case App a b1 | Lam a b1 | Pi a b1 =>
        subst nd
        peel run as ⟨todo2, pushA⟩
        peel run as ⟨todo3, pushB⟩
        simp only [Aeneas.Std.uncurry_apply_pair] at run
        have hnext : todo3.val = todo1.val ++ [a, b1] := by
          rw [Layered.Nbe.vec_push pushB, Layered.Nbe.vec_push pushA]
          simp [List.append_assoc]
        obtain ⟨haBound, hbBound⟩ := children_lt_of_storeOK ht.store hcell
        have htodoBoundNext : ∀ x ∈ todo3.val, x.val < termLen t.scope := by
          intro x hx
          rw [Layered.Nbe.vec_push pushB, Layered.Nbe.vec_push pushA] at hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with (h1 | rfl) | rfl
          · exact htodoBound1 x h1
          · exact haBound
          · exact hbBound
        have hwalkNext := walkOK_step hwalk htodoEq hmEq
          (by
            refine ⟨_, hcell, fun c hc => ?_⟩
            have hcmem : c ∈ [a, b1] := by simpa [nodeChildren] using hc
            exact Or.inr (by rw [hnext]; exact List.mem_append_right _ hcmem))
          (fun q hq => hnext ▸ List.mem_append_left _ hq)
        have hseenConstNext := seenConst_step hmEq (fun q hq => hq) hseen
          (fun n ls hcellC g' hgroup => by
            rw [hcell] at hcellC
            cases hcellC)
        exact finish run htodoBoundNext hwalkNext hseenConstNext hseen1Old
          (fun x hx => Or.inr (hnext ▸ List.mem_append_left _ hx)) hseen1E
          (fun q hq => hq) (fun q hq => Or.inl hq)
      case Let a b1 c0 =>
        subst nd
        peel run as ⟨todo2, pushA⟩
        peel run as ⟨todo3, pushB⟩
        peel run as ⟨todo4, pushC⟩
        simp only [Aeneas.Std.uncurry_apply_pair] at run
        have hnext : todo4.val = todo1.val ++ [a, b1, c0] := by
          rw [Layered.Nbe.vec_push pushC, Layered.Nbe.vec_push pushB, Layered.Nbe.vec_push pushA]
          simp [List.append_assoc]
        obtain ⟨haBound, hbBound, hcBound⟩ := children_lt_of_storeOK ht.store hcell
        have htodoBoundNext : ∀ x ∈ todo4.val, x.val < termLen t.scope := by
          intro x hx
          rw [Layered.Nbe.vec_push pushC, Layered.Nbe.vec_push pushB, Layered.Nbe.vec_push pushA] at hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with ((h1 | rfl) | rfl) | rfl
          · exact htodoBound1 x h1
          · exact haBound
          · exact hbBound
          · exact hcBound
        have hwalkNext := walkOK_step hwalk htodoEq hmEq
          (by
            refine ⟨_, hcell, fun c hc => ?_⟩
            have hcmem : c ∈ [a, b1, c0] := by simpa [nodeChildren] using hc
            exact Or.inr (by rw [hnext]; exact List.mem_append_right _ hcmem))
          (fun q hq => hnext ▸ List.mem_append_left _ hq)
        have hseenConstNext := seenConst_step hmEq (fun q hq => hq) hseen
          (fun n ls hcellC g' hgroup => by
            rw [hcell] at hcellC
            cases hcellC)
        exact finish run htodoBoundNext hwalkNext hseenConstNext hseen1Old
          (fun x hx => Or.inr (hnext ▸ List.mem_append_left _ hx)) hseen1E
          (fun q hq => hq) (fun q hq => Or.inl hq)
      case Proj owner idx a =>
        subst nd
        peel run as ⟨todo2, pushA⟩
        simp only [Aeneas.Std.uncurry_apply_pair] at run
        have hnext : todo2.val = todo1.val ++ [a] := by
          rw [Layered.Nbe.vec_push pushA]
        have haBound := children_lt_of_storeOK ht.store hcell
        have htodoBoundNext : ∀ x ∈ todo2.val, x.val < termLen t.scope := by
          intro x hx
          rw [Layered.Nbe.vec_push pushA] at hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with h1 | rfl
          · exact htodoBound1 x h1
          · exact haBound
        have hwalkNext := walkOK_step hwalk htodoEq hmEq
          (by
            refine ⟨_, hcell, fun c hc => ?_⟩
            have hcmem : c ∈ [a] := by simpa [nodeChildren] using hc
            exact Or.inr (by rw [hnext]; exact List.mem_append_right _ hcmem))
          (fun q hq => hnext ▸ List.mem_append_left _ hq)
        have hseenConstNext := seenConst_step hmEq (fun q hq => hq) hseen
          (fun n ls hcellC g' hgroup => by
            rw [hcell] at hcellC
            cases hcellC)
        exact finish run htodoBoundNext hwalkNext hseenConstNext hseen1Old
          (fun x hx => Or.inr (hnext ▸ List.mem_append_left _ hx)) hseen1E
          (fun q hq => hq) (fun q hq => Or.inl hq)
      case Const n empty =>
        obtain ⟨_, _, us, _, _, _, rfl, _⟩ := viewOK
        peel run as ⟨o1, getCall⟩
        have hgetEq : std.collections.hash.map.HashMap.get core.cmp.EqU32
            U32.Insts.CoreHashHash
            rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
            (core.borrow.Borrow.Blanket Std.U32) U32.Insts.CoreHashHash
            core.cmp.EqU32 group_of n = .ok (group_of.contents.lookup n) := by
          rw [Leap.Refinement.Models.hashMap_get_borrow_spec
            (eqK := core.cmp.EqU32) (hashK := U32.Insts.CoreHashHash)
            (build := rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher)
            (borrow := core.borrow.Borrow.Blanket Std.U32)
            (hashQ := U32.Insts.CoreHashHash) (eqQ := core.cmp.EqU32)
            (view := id) (hB := ⟨fun _ => rfl, Leap.Refinement.Models.eqSpec_u32⟩)]
          rfl
        have ho1 : o1 = group_of.contents.lookup n :=
          Result.ok_injective (getCall.symm.trans hgetEq)
        rw [ho1] at run
        cases hlu : group_of.contents.lookup n with
        | none =>
          rw [hlu] at run
          dsimp only at run
          simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at run
          have hwalkNext := walkOK_step hwalk htodoEq hmEq
            (by
              refine ⟨_, hcell, fun c hc => ?_⟩
              simp [nodeChildren] at hc)
            (fun q hq => hq)
          have hseenConstNext := seenConst_step hmEq (fun q hq => hq) hseen
            (fun m ls hcellC g'' hgroup => by
              rw [hcell] at hcellC
              cases hcellC
              rw [hlu] at hgroup
              cases hgroup)
          exact finish run htodoBound1 hwalkNext hseenConstNext hseen1Old
            (fun x hx => Or.inr hx) hseen1E
            (fun q hq => hq) (fun q hq => Or.inl hq)
        | some g' =>
          rw [hlu] at run
          dsimp only at run
          by_cases hgg : g' = g
          · rw [ite_eq_left hgg] at run
            peel run as ⟨e1, convCall⟩
            obtain ⟨hfirst, _⟩ := Prod.mk.inj (Result.ok_injective run)
            cases hfirst
          · rw [ite_eq_right hgg] at run
            peel run as ⟨p, insEdge⟩
            obtain ⟨bEdge, edges1⟩ := p
            simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at run
            obtain ⟨_, _, hmEdge⟩ :=
              Layered.Check.hashset_insert_mem _ _ _ lawfulEq_pair_usize insEdge
            have hwalkNext := walkOK_step hwalk htodoEq hmEq
              (by
                refine ⟨_, hcell, fun c hc => ?_⟩
                simp [nodeChildren] at hc)
              (fun q hq => hq)
            have hseenConstNext := seenConst_step hmEq
              (fun q hq => (hmEdge q).2 (Or.inr hq)) hseen
              (fun m ls hcellC g'' hgroup => by
                rw [hcell] at hcellC
                cases hcellC
                have hg'' : g'' = g' := by
                  have hs := hgroup.symm.trans hlu
                  exact Option.some.inj hs
                subst g''
                refine ⟨hgg, ?_⟩
                exact (hmEdge (g', g)).2 (Or.inl rfl))
            have hedgesOut : ∀ q, SetMem edges1 q →
                SetMem edges q ∨ ScanEdgeGood group_of g q := by
              intro q hq
              rcases (hmEdge q).1 hq with rfl | hqOld
              · exact Or.inr ⟨rfl, hgg, ⟨n, hlu⟩⟩
              · exact Or.inl hqOld
            exact finish run htodoBound1 hwalkNext hseenConstNext hseen1Old
              (fun x hx => Or.inr hx) hseen1E
              (fun q hq => (hmEdge q).2 (Or.inr hq)) hedgesOut
      case Bound | Free | «Sort» =>
        subst nd
        have hwalkNext := walkOK_step hwalk htodoEq hmEq
          (by
            refine ⟨_, hcell, fun c hc => ?_⟩
            simp [nodeChildren] at hc)
          (fun q hq => hq)
        have hseenConstNext := seenConst_step hmEq (fun q hq => hq) hseen
          (fun n ls hcellC g' hgroup => by
            rw [hcell] at hcellC
            cases hcellC)
        exact finish run htodoBound1 hwalkNext hseenConstNext hseen1Old
          (fun x hx => Or.inr hx) hseen1E
          (fun q hq => hq) (fun q hq => Or.inl hq)
      case Nat =>
        obtain ⟨_, rfl⟩ := viewOK
        have hwalkNext := walkOK_step hwalk htodoEq hmEq
          (by
            refine ⟨_, hcell, fun c hc => ?_⟩
            simp [nodeChildren] at hc)
          (fun q hq => hq)
        have hseenConstNext := seenConst_step hmEq (fun q hq => hq) hseen
          (fun n ls hcellC g' hgroup => by
            rw [hcell] at hcellC
            cases hcellC)
        exact finish run htodoBound1 hwalkNext hseenConstNext hseen1Old
          (fun x hx => Or.inr hx) hseen1E
          (fun q hq => hq) (fun q hq => Or.inl hq)
      case Str =>
        obtain ⟨_, rfl⟩ := viewOK
        have hwalkNext := walkOK_step hwalk htodoEq hmEq
          (by
            refine ⟨_, hcell, fun c hc => ?_⟩
            simp [nodeChildren] at hc)
          (fun q hq => hq)
        have hseenConstNext := seenConst_step hmEq (fun q hq => hq) hseen
          (fun n ls hcellC g' hgroup => by
            rw [hcell] at hcellC
            cases hcellC)
        exact finish run htodoBound1 hwalkNext hseenConstNext hseen1Old
          (fun x hx => Or.inr hx) hseen1E
          (fun q hq => hq) (fun q hq => Or.inl hq)
    | false =>
      simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at run
      have hnewNode : ∃ nd, termCell t.scope e.val = some nd ∧
          ∀ c ∈ nodeChildren nd, SetMem seen1 c ∨ c ∈ todo1.val := by
        obtain ⟨nd, hcell, _, hkids⟩ := hwalk e (hmFalse rfl)
        refine ⟨nd, hcell, fun c hc => ?_⟩
        rcases hkids c hc with hsc | htc
        · exact Or.inl ((hmEq c).2 (Or.inr hsc))
        · rw [htodoEq, List.mem_append, List.mem_singleton] at htc
          rcases htc with h1 | rfl
          · exact Or.inr h1
          · exact Or.inl ((hmEq c).2 (Or.inl rfl))
      have hwalkNext := walkOK_step hwalk htodoEq hmEq hnewNode (fun _ hx => hx)
      have hseenConstNext := seenConst_step hmEq (fun q hq => hq) hseen
        (fun n ls hcellC g' hgroup =>
          hseen e n ls (hmFalse rfl) hcellC g' hgroup)
      exact finish run htodoBound1 hwalkNext hseenConstNext hseen1Old
        (fun x hx => Or.inr hx) hseen1E
        (fun q hq => hq) (fun q hq => Or.inl hq)

private theorem terms_spine_bounds {t : term.Terms} (ht : TermsPhysOK t)
    {e h : U32} {args : small_args.Arguments}
    (he : e.val < termLen t.scope)
    (hs : term.Terms.spine t e = .ok (h, args)) :
    h.val < termLen t.scope ∧ ArgsOK args ∧
      ∀ a ∈ argsVal args, a.val < termLen t.scope := by
  obtain ⟨raw, hraw⟩ := ht.store.terms.decodes e he
  obtain ⟨argsOK, hhead, hargs⟩ := terms_spine_spec hraw hs
  refine ⟨rawTermDenotes_lt ht.store.terms.store hhead, argsOK, ?_⟩
  intro a ha
  obtain ⟨_, harg⟩ := forall₂_mem_left hargs ha
  exact rawTermDenotes_lt ht.store.terms.store harg

private theorem view_node_const_of_cell {sc : scope_backend.Storage} {e : U32}
    {nv : scope_backend.NodeView}
    (hview : scope_backend.Storage.view_node sc e = .ok nv)
    {tau : U32} {us : expr_ast.universe_args.UniverseArgs}
    (hcell : termCell sc e.val = some (.Const tau us)) :
    ∃ empty, nv = .Const tau empty := by
  have hc := view_node_cell hview hcell
  cases nv with
  | Const tau' empty =>
    obtain ⟨p, ls, us', _, _, _, heq, _⟩ := hc
    cases heq
    exact ⟨empty, rfl⟩
  | _ => simp_all

private theorem option_match_const_none {nd : expr_ast.Node}
    (lookup : U32 → Option U32)
    (h : ∀ tau us, nd ≠ .Const tau us) :
    (match (some nd : Option expr_ast.Node) with
      | some (.Const tau _) => lookup tau
      | _ => none) = none := by
  cases nd with
  | Const tau us => exact (h tau us rfl).elim
  | _ => rfl

private noncomputable def expectedAuxOfView
    (target_map : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (nv : scope_backend.NodeView) : Option U32 :=
  match nv with
  | .Const tau _ => target_map.contents.lookup tau
  | _ => none

private theorem expectedAuxOfView_const
    {target_map : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {nv : scope_backend.NodeView} {tau : U32} {empty : Bool}
    (h : nv = .Const tau empty) :
    expectedAuxOfView target_map nv = target_map.contents.lookup tau := by
  rw [h]
  rfl

private theorem expectedAuxOfView_none_of_not_const
    {target_map : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {nv : scope_backend.NodeView}
    (h : ∀ tau empty, nv ≠ .Const tau empty) :
    expectedAuxOfView target_map nv = none := by
  cases nv with
  | Const tau empty => exact (h tau empty rfl).elim
  | _ => rfl

private theorem scanExpectedAux_run
    (target_map : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (nv : scope_backend.NodeView) :
    ∃ expAux : Option U32,
      (match nv with
        | .Const tau _ =>
            (do
              let o ← std.collections.hash.map.HashMap.get core.cmp.EqU32
                U32.Insts.CoreHashHash
                rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
                (core.borrow.Borrow.Blanket Std.U32) U32.Insts.CoreHashHash
                core.cmp.EqU32 target_map tau
              core.option.OptionShared0T.copied core.marker.CopyU32 o)
        | _ => Result.ok none) = Result.ok expAux ∧
      expAux = expectedAuxOfView target_map nv := by
  have hcopied : ∀ o : Option U32,
      core.option.OptionShared0T.copied core.marker.CopyU32 o = Result.ok o :=
    fun o => rfl
  cases nv with
  | Const tau empty =>
    have hgetEq : std.collections.hash.map.HashMap.get core.cmp.EqU32
        U32.Insts.CoreHashHash
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
        (core.borrow.Borrow.Blanket Std.U32) U32.Insts.CoreHashHash
        core.cmp.EqU32 target_map tau = .ok (target_map.contents.lookup tau) := by
      rw [Leap.Refinement.Models.hashMap_get_borrow_spec
        (eqK := core.cmp.EqU32) (hashK := U32.Insts.CoreHashHash)
        (build := rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher)
        (borrow := core.borrow.Borrow.Blanket Std.U32)
        (hashQ := U32.Insts.CoreHashHash) (eqQ := core.cmp.EqU32)
        (view := id) (hB := ⟨fun _ => rfl, Leap.Refinement.Models.eqSpec_u32⟩)]
      rfl
    refine ⟨target_map.contents.lookup tau, ?_, rfl⟩
    dsimp only
    rw [hgetEq]
    simp [hcopied]
  | _ =>
    exact ⟨none, rfl, rfl⟩

private theorem expectedAuxOfView_eq_cell {t : term.Terms} (ht : TermsPhysOK t)
    {th : U32} (hth : th.val < termLen t.scope)
    {nv : scope_backend.NodeView}
    (hview : scope_backend.Storage.view_node t.scope th = .ok nv)
    (target_map : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global) :
    expectedAuxOfView target_map nv =
      (match termCell t.scope th.val with
        | some (.Const tau _) => target_map.contents.lookup tau
        | _ => none) := by
  obtain ⟨raw, hraw⟩ := ht.store.terms.decodes th hth
  obtain ⟨nd, hcell⟩ := rawTermDenotes_cell hraw
  by_cases hconst : ∃ tau us, termCell t.scope th.val = some (.Const tau us)
  · obtain ⟨tau, us, hcellC⟩ := hconst
    obtain ⟨empty, hnv⟩ := view_node_const_of_cell hview hcellC
    rw [expectedAuxOfView_const hnv, hcellC]
  · have hnvNot : ∀ tau empty, nv ≠ .Const tau empty := by
      intro tau empty hnv
      have hv' := hview
      rw [hnv] at hv'
      have hcv := view_node_cell hv' hcell
      obtain ⟨_, _, us, _, _, _, hnd, _⟩ := hcv
      exact hconst ⟨tau, us, by rw [hcell, hnd]⟩
    have hndNot : ∀ tau us, nd ≠ .Const tau us := by
      intro tau us hnd
      exact hconst ⟨tau, us, by rw [hcell, hnd]⟩
    rw [expectedAuxOfView_none_of_not_const hnvNot, hcell]
    exact (option_match_const_none target_map.contents.lookup hndNot).symm

private noncomputable def matchedOf (expAux : Option U32) (node : Option expr_ast.Node) : Bool :=
  match expAux, node with
  | some exp, some (.Const h _) => h == exp
  | _, _ => false

private noncomputable def matchedOfView (expAux : Option U32) (nv : scope_backend.NodeView) : Bool :=
  match expAux with
  | none => false
  | some exp =>
    match nv with
    | .Const h _ => h == exp
    | _ => false

private theorem matchedOfView_none_of_not_const {expAux : Option U32}
    {nv : scope_backend.NodeView}
    (h : ∀ tau empty, nv ≠ .Const tau empty) :
    matchedOfView expAux nv = false := by
  cases expAux with
  | none => rfl
  | some exp =>
    cases nv with
    | Const tau empty => exact (h tau empty rfl).elim
    | _ => rfl

private theorem matchedOf_some_none {exp : U32} {nd : expr_ast.Node}
    (h : ∀ tau us, nd ≠ .Const tau us) :
    matchedOf (some exp) (some nd) = false := by
  cases nd with
  | Const tau us => exact (h tau us rfl).elim
  | _ => rfl

private theorem scanMatched_run (expAux : Option U32) (nv1 : scope_backend.NodeView) :
    ∃ matched : Bool,
      (match expAux with
        | none => Result.ok false
        | some exp =>
          match nv1 with
          | .Const h _ => if h = exp then Result.ok true else Result.ok false
          | _ => Result.ok false) = Result.ok matched ∧
      matched = matchedOfView expAux nv1 := by
  cases expAux with
  | none => exact ⟨false, rfl, rfl⟩
  | some exp =>
    cases nv1 with
    | Const h empty =>
      by_cases hh : h = exp
      · refine ⟨true, ?_, ?_⟩
        · simp [hh]
        · simp [matchedOfView, hh]
      · refine ⟨false, ?_, ?_⟩
        · simp [hh]
        · simp [matchedOfView, hh]
    | _ => exact ⟨false, rfl, rfl⟩

private theorem matchedOfView_eq_cell {t : term.Terms} (ht : TermsPhysOK t)
    {bh : U32} (hbh : bh.val < termLen t.scope)
    {nv : scope_backend.NodeView}
    (hview : scope_backend.Storage.view_node t.scope bh = .ok nv)
    (expAux : Option U32) :
    matchedOfView expAux nv = matchedOf expAux (termCell t.scope bh.val) := by
  obtain ⟨raw, hraw⟩ := ht.store.terms.decodes bh hbh
  obtain ⟨nd, hcell⟩ := rawTermDenotes_cell hraw
  cases expAux with
  | none => rfl
  | some exp =>
    by_cases hconst : ∃ tau us, termCell t.scope bh.val = some (.Const tau us)
    · obtain ⟨tau, us, hcellC⟩ := hconst
      obtain ⟨empty, hnv⟩ := view_node_const_of_cell hview hcellC
      rw [hnv, hcellC]
      rfl
    · have hnvNot : ∀ tau empty, nv ≠ .Const tau empty := by
        intro tau empty hnv
        have hv' := hview
        rw [hnv] at hv'
        have hcv := view_node_cell hv' hcell
        obtain ⟨_, _, us, _, _, _, hnd, _⟩ := hcv
        exact hconst ⟨tau, us, by rw [hcell, hnd]⟩
      have hndNot : ∀ tau us, nd ≠ .Const tau us := by
        intro tau us hnd
        exact hconst ⟨tau, us, by rw [hcell, hnd]⟩
      rw [matchedOfView_none_of_not_const hnvNot, hcell]
      exact (matchedOf_some_none hndNot).symm

private theorem scanTodo_true_spec {v : alloc.vec.Vec U32}
    {bArgs : small_args.Arguments} {todo : alloc.vec.Vec U32}
    (hArgsOK : ArgsOK bArgs)
    (h : (do
      let s2 ← small_args.Arguments.as_slice bArgs
      alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v s2) = Result.ok todo) :
    todo.val = v.val ++ argsVal bArgs := by
  peel h as ⟨s2, asSliceCall⟩
  have hs := args_as_slice hArgsOK asSliceCall
  have hext := Layered.Check.vec_extend_from_slice_u32 h
  rw [hext, hs]

/-- `zero_rank_scan_field`: R3/R4 edge collection for one field pair `(ti, bi)`.
On `.Ok ()`, `edges` grows monotonically, no scanned constant maps to `g` in `group_of`, and every
scanned constant mapping to `g' ≠ g` inserts `(g', g)` into `edges'`. -/
theorem zero_rank_scan_field_spec {t : term.Terms} {g : Usize} {ti bi : U32}
    {target_map : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {group_of : std.collections.hash.map.HashMap U32 Usize rustc_hash.FxBuildHasher alloc.alloc.Global}
    {edges edges' : std.collections.hash.set.HashSet (Usize × Usize)
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    (ht : TermsPhysOK t) (hti : ti.val < termLen t.scope) (hbi : bi.val < termLen t.scope)
    (hcall : inductive.zero_rank_scan_field t g ti bi target_map group_of edges =
      .ok (.Ok (), edges')) :
    (∀ e, (edges.map.contents.lookup e).isSome → (edges'.map.contents.lookup e).isSome) ∧
    (∀ e, (edges'.map.contents.lookup e).isSome →
      (edges.map.contents.lookup e).isSome ∨
        (e.2 = g ∧ e.1 ≠ g ∧ ∃ n, group_of.contents.lookup n = some e.1)) ∧
    (∀ roots, ZeroRankFieldScanRoots t.scope target_map.contents.lookup ti bi roots →
      ∀ n g', ZeroRankMentionsConst t.scope roots n → group_of.contents.lookup n = some g' →
        g' ≠ g ∧ (edges'.map.contents.lookup (g', g)).isSome) := by
  unfold inductive.zero_rank_scan_field at hcall
  peel hcall as ⟨tTail, loop0Call⟩
  obtain ⟨tTailBound, tPis, peelT⟩ := scanFieldLoop0Terms t ti tTail loop0Call ht hti
  peel hcall as ⟨pT, spineT⟩
  obtain ⟨th, tArgs⟩ := pT
  have spineTSpec : SpineOf t.scope tTail th (argsVal tArgs) := terms_spine_SpineOf spineT
  obtain ⟨thBound, _, _⟩ := terms_spine_bounds ht tTailBound spineT
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at hcall
  peel hcall as ⟨nvTh, readTh⟩
  obtain ⟨expAux, expCall, hcall⟩ := bind_eq_ok hcall
  obtain ⟨expAux0, expRun, expEqView⟩ := scanExpectedAux_run target_map nvTh
  have hExpAuxView : expAux = expectedAuxOfView target_map nvTh := by
    have h0 : expAux0 = expAux := Result.ok_injective (expRun.symm.trans expCall)
    exact h0.symm.trans expEqView
  have hExpCell : expAux = (match termCell t.scope th.val with
      | some (.Const tau _) => target_map.contents.lookup tau
      | _ => none) :=
    hExpAuxView.trans (expectedAuxOfView_eq_cell ht thBound readTh target_map)
  peel hcall as ⟨p1, loop1Call⟩
  obtain ⟨v, bTail⟩ := p1
  obtain ⟨extra, hv, peelB, bTailBound, bExtraBound⟩ :=
    scanFieldLoop1Terms t (alloc.vec.Vec.new U32) bi (v, bTail) loop1Call ht hbi
  have hvExtra : v.val = extra := by simpa [alloc.vec.Vec.new] using hv
  peel hcall as ⟨pB, spineB⟩
  obtain ⟨bh, bArgs⟩ := pB
  have spineBSpec : SpineOf t.scope bTail bh (argsVal bArgs) := terms_spine_SpineOf spineB
  obtain ⟨bhBound, bArgsOK, bArgsBound⟩ := terms_spine_bounds ht bTailBound spineB
  peel hcall as ⟨nvBh, readBh⟩
  obtain ⟨matched, matchedCall, hcall⟩ := bind_eq_ok hcall
  obtain ⟨matched0, matchedRun, matchedView0⟩ := scanMatched_run expAux nvBh
  have matchedView : matched = matchedOfView expAux nvBh := by
    have h0 : matched0 = matched := Result.ok_injective (matchedRun.symm.trans matchedCall)
    exact h0.symm.trans matchedView0
  have matchedCell : matched = matchedOf expAux (termCell t.scope bh.val) := by
    rw [matchedView]
    exact matchedOfView_eq_cell ht bhBound readBh expAux
  obtain ⟨todo, todoCall, hcall⟩ := bind_eq_ok hcall
  have htodoValEq : todo.val = if matched then v.val ++ argsVal bArgs else [bi] := by
    by_cases hm : matched = true
    · have htrue := todoCall
      rw [ite_eq_left hm] at htrue
      rw [ite_eq_left hm]
      exact scanTodo_true_spec bArgsOK htrue
    · have hfalse := todoCall
      rw [ite_eq_right hm] at hfalse
      have hfalseEq := (Result.ok_injective hfalse).symm
      rw [ite_eq_right hm]
      rw [hfalseEq]
      rfl
  obtain ⟨seen, seenCall, hcall⟩ := bind_eq_ok hcall
  obtain ⟨s0, hs0, hemp0⟩ := Leap.Refinement.Models.hashSet_default_spec
    (T := U32) rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault (by rfl)
  have hsame : s0 = seen := Result.ok_injective (hs0.symm.trans seenCall)
  subst s0
  have hempty : ∀ x, ¬ SetMem seen x := fun x hx =>
    hemp0 x ((setMem_iff_hashSetMem).1 hx)
  have htodoBound : ∀ x ∈ todo.val, x.val < termLen t.scope := by
    intro x hx
    rw [htodoValEq] at hx
    by_cases hm : matched = true
    · rw [ite_eq_left hm, List.mem_append] at hx
      rcases hx with h1 | h2
      · have h1' : x ∈ extra := by rwa [hvExtra] at h1
        exact bExtraBound x h1'
      · exact bArgsBound x h2
    · rw [ite_eq_right hm, List.mem_singleton] at hx
      rw [hx]
      exact hbi
  have hwalk : WalkOK (termCell t.scope) (fun _ => True) seen todo.val :=
    fun x hx => absurd hx (hempty x)
  have hseenConst : ∀ x n ls, SetMem seen x →
      termCell t.scope x.val = some (.Const n ls) →
      ∀ g', group_of.contents.lookup n = some g' →
        g' ≠ g ∧ SetMem edges (g', g) :=
    fun x n ls hx _ _ _ => absurd hx (hempty x)
  have hloop := scanFieldLoop2Terms group_of t g todo edges seen
    (core.result.Result.Ok (), edges') hcall ht htodoBound hwalk hseenConst rfl
  dsimp only at hloop
  obtain ⟨hloopMono, hloopNew, hloopRoots⟩ := hloop
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    have hem : SetMem edges e := (setMem_iff_hashSetMem).mpr he
    exact (setMem_iff_hashSetMem).mp (hloopMono e hem)
  · intro e he
    have hem : SetMem edges' e := (setMem_iff_hashSetMem).mpr he
    rcases hloopNew e hem with hOld | hGood
    · exact Or.inl ((setMem_iff_hashSetMem).mp hOld)
    · exact Or.inr (by simpa [ScanEdgeGood] using hGood)
  · intro roots hroots n g' hmention hgroup
    rw [ZeroRankFieldScanRoots] at hroots
    obtain ⟨tPisW, tTailW, thW, tArgsW, bDomsW, bTailW, bhW, bArgsW,
      hpeelTW, hspineTW, hpeelBW, hspineBW, hrootsEq⟩ := hroots
    obtain ⟨_, hTailW⟩ := peelAllPis_unique peelT hpeelTW
    rw [← hTailW] at hspineTW
    obtain ⟨hthW, _⟩ := spineOf_unique spineTSpec hspineTW
    have hpeelV : PeelAllPis t.scope bi v.val bTail := by
      rw [hvExtra]
      exact peelB
    obtain ⟨hBdoms, hBtail⟩ := peelAllPis_unique hpeelV hpeelBW
    rw [← hBtail] at hspineBW
    obtain ⟨hbhW, hArgsBW⟩ := spineOf_unique spineBSpec hspineBW
    dsimp only at hrootsEq
    rw [← hthW, ← hbhW, ← hBdoms, ← hArgsBW] at hrootsEq
    have hmatchedEq : matched =
        (match (match termCell t.scope th.val with
          | some (.Const tau _) => target_map.contents.lookup tau
          | _ => none), termCell t.scope bh.val with
          | some exp, some (.Const h _) => h == exp
          | _, _ => false) := by
      rw [matchedCell, hExpCell]
      rfl
    rw [← hmatchedEq] at hrootsEq
    have hrootsEq' : roots = todo.val := hrootsEq.trans htodoValEq.symm
    have hrootsPre : ∀ r ∈ roots, SetMem seen r ∨ r ∈ todo.val := by
      intro r hr
      exact Or.inr (by rwa [hrootsEq'] at hr)
    obtain ⟨r, hr, e0, ls0, hreach, hcell0⟩ := hmention
    have hres := hloopRoots roots hrootsPre r hr e0 n ls0 hreach hcell0 g' hgroup
    exact ⟨hres.1, (setMem_iff_hashSetMem).mp hres.2⟩

private theorem scanCtorLoopTerms
    (target_map : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (group_of : std.collections.hash.map.HashMap U32 Usize rustc_hash.FxBuildHasher alloc.alloc.Global)
    (t : term.Terms) (g : Usize) (val val1 : alloc.vec.Vec U32) :
    ∀ (iter : core.ops.range.Range Usize)
      (edges : std.collections.hash.set.HashSet (Usize × Usize)
        rustc_hash.FxBuildHasher alloc.alloc.Global)
      (out : Sum
        (std.collections.hash.set.HashSet (Usize × Usize)
          rustc_hash.FxBuildHasher alloc.alloc.Global)
        ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
          std.collections.hash.set.HashSet (Usize × Usize)
            rustc_hash.FxBuildHasher alloc.alloc.Global)),
      inductive.zero_rank_scan_ctor_loop target_map group_of iter t g edges val val1 = .ok out →
      TermsPhysOK t →
      (∀ x ∈ val.val, x.val < termLen t.scope) →
      (∀ x ∈ val1.val, x.val < termLen t.scope) →
      match out with
      | Sum.inl outEdges =>
          (∀ e, (edges.map.contents.lookup e).isSome →
            (outEdges.map.contents.lookup e).isSome) ∧
          (∀ e, (outEdges.map.contents.lookup e).isSome →
            (edges.map.contents.lookup e).isSome ∨
              (e.2 = g ∧ e.1 ≠ g ∧ ∃ n, group_of.contents.lookup n = some e.1)) ∧
          (∀ (fidx : Nat), iter.start.val ≤ fidx → fidx < iter.«end».val →
            ∀ ti bi, val.val[fidx]? = some ti → val1.val[fidx]? = some bi →
              ∀ roots, ZeroRankFieldScanRoots t.scope target_map.contents.lookup ti bi roots →
                ∀ n g', ZeroRankMentionsConst t.scope roots n →
                  group_of.contents.lookup n = some g' →
                    g' ≠ g ∧ (outEdges.map.contents.lookup (g', g)).isSome)
      | Sum.inr p => ∃ e, p.1 = .Err e := by
  partial_induct inductive.zero_rank_scan_ctor_loop
  intro loop ih iter edges out run ht hval hval1
  dsimp only at run
  obtain ⟨⟨step, iter1⟩, nextCall, run⟩ := bind_eq_ok run
  rcases range_next_cases nextCall with ⟨endReached, rfl, _⟩ | ⟨valid, rfl, bumped, endEq⟩
  · cases Result.ok_injective run
    refine ⟨?_, ?_, ?_⟩
    · intro e he; exact he
    · intro e he; exact Or.inl he
    · intro fidx hle hlt
      omega
  · obtain ⟨ti, idxTi, run⟩ := bind_eq_ok run
    obtain ⟨bi, idxBi, run⟩ := bind_eq_ok run
    obtain ⟨⟨r, edges1⟩, scanCall, run⟩ := bind_eq_ok run
    have tiEq : val.val[iter.start.val]? = some ti := Layered.Nbe.vec_index idxTi
    have biEq : val1.val[iter.start.val]? = some bi := Layered.Nbe.vec_index idxBi
    have tiBound : ti.val < termLen t.scope :=
      hval ti (List.mem_of_getElem? tiEq)
    have biBound : bi.val < termLen t.scope :=
      hval1 bi (List.mem_of_getElem? biEq)
    cases r with
    | Err e =>
      cases Result.ok_injective run
      exact ⟨e, rfl⟩
    | Ok u =>
      cases u
      have hscan := zero_rank_scan_field_spec ht tiBound biBound scanCall
      have hrec := ih iter1 edges1 out run ht hval hval1
      cases out with
      | inr p => exact hrec
      | inl outEdges =>
        obtain ⟨hrecMono, hrecNew, hrecField⟩ := hrec
        refine ⟨?_, ?_, ?_⟩
        · intro e he
          exact hrecMono e (hscan.1 e he)
        · intro e he
          rcases hrecNew e he with hOld | hQ
          · rcases hscan.2.1 e hOld with hOrig | hQ2
            · exact Or.inl hOrig
            · exact Or.inr hQ2
          · exact Or.inr hQ
        · intro fidx hle hlt ti' bi' eqTi' eqBi' roots hroots n g' hmention hgroup
          by_cases hEq : fidx = iter.start.val
          · subst fidx
            have htiEq : ti' = ti := by
              rw [tiEq] at eqTi'
              exact (Option.some.inj eqTi').symm
            have hbiEq : bi' = bi := by
              rw [biEq] at eqBi'
              exact (Option.some.inj eqBi').symm
            subst ti'
            subst bi'
            obtain ⟨hne, hedge1⟩ := hscan.2.2 roots hroots n g' hmention hgroup
            exact ⟨hne, hrecMono (g', g) hedge1⟩
          · have hle1 : iter1.start.val ≤ fidx := by
              rw [bumped]
              omega
            have hlt1 : fidx < iter1.«end».val := by
              rw [endEq]
              exact hlt
            exact hrecField fidx hle1 hlt1 ti' bi' eqTi' eqBi' roots hroots n g' hmention hgroup

/-- `zero_rank_scan_ctor`: peels template and block constructor parameter/field domains via
`zero_rank_peel_domains_spec` and runs `zero_rank_scan_field_spec` on every field index. -/
theorem zero_rank_scan_ctor_spec {t : term.Terms} {np_tmpl block_np g : Usize}
    {tmpl_ty : U32} {b_ctor : inductive.Ctor}
    {target_map : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {group_of : std.collections.hash.map.HashMap U32 Usize rustc_hash.FxBuildHasher alloc.alloc.Global}
    {edges edges' : std.collections.hash.set.HashSet (Usize × Usize)
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    (ht : TermsPhysOK t) (htmpl : tmpl_ty.val < termLen t.scope) (hb : CtorHandlesIn t b_ctor)
    (hcall : inductive.zero_rank_scan_ctor t np_tmpl block_np g tmpl_ty b_ctor
      target_map group_of edges = .ok (.Ok (), edges')) :
    (∀ e, (edges.map.contents.lookup e).isSome → (edges'.map.contents.lookup e).isSome) ∧
    (∀ e, (edges'.map.contents.lookup e).isSome →
      (edges.map.contents.lookup e).isSome ∨
        (e.2 = g ∧ e.1 ≠ g ∧ ∃ n, group_of.contents.lookup n = some e.1)) ∧
    ∃ tDoms bDoms tMid bMid,
      tDoms.length = b_ctor.fields.val ∧ bDoms.length = b_ctor.fields.val ∧
      PeelsPis t.scope np_tmpl.val tmpl_ty tMid ∧ PeelsPiDomains t.scope tDoms tMid ∧
      PeelsPis t.scope block_np.val b_ctor.d.ty bMid ∧ PeelsPiDomains t.scope bDoms bMid ∧
      ∀ (fidx : Nat) ti bi, tDoms[fidx]? = some ti → bDoms[fidx]? = some bi →
        ∀ roots, ZeroRankFieldScanRoots t.scope target_map.contents.lookup ti bi roots →
          ∀ n g', ZeroRankMentionsConst t.scope roots n → group_of.contents.lookup n = some g' →
            g' ≠ g ∧ (edges'.map.contents.lookup (g', g)).isSome := by
  unfold inductive.zero_rank_scan_ctor at hcall
  obtain ⟨r1, peelT, hcall⟩ := bind_eq_ok hcall
  cases r1 with
  | Err e =>
    dsimp only at hcall
    have hp := Result.ok_injective hcall
    have hErr := congrArg Prod.fst hp
    cases hErr
  | Ok tVec =>
    dsimp only at hcall
    obtain ⟨r2, peelB, hcall⟩ := bind_eq_ok hcall
    cases r2 with
    | Err e =>
      dsimp only at hcall
      have hp := Result.ok_injective hcall
      have hErr := congrArg Prod.fst hp
      cases hErr
    | Ok bVec =>
      dsimp only at hcall
      obtain ⟨s, loopCall, hcall⟩ := bind_eq_ok hcall
      obtain ⟨tDomsLen, tDomsBound, tMid, tMidBound, peelsTmpl, peelsTDoms⟩ :=
        zero_rank_peel_domains_spec ht htmpl peelT
      obtain ⟨bDomsLen, bDomsBound, bMid, bMidBound, peelsBlock, peelsBDoms⟩ :=
        zero_rank_peel_domains_spec ht hb.1 peelB
      have hout := scanCtorLoopTerms target_map group_of t g tVec bVec
        { start := 0#usize, «end» := alloc.vec.Vec.len tVec } edges s loopCall ht
        tDomsBound bDomsBound
      cases s with
      | inl edgesLoop =>
        dsimp only at hcall hout
        have hEq : edgesLoop = edges' :=
          (Prod.mk.inj (Result.ok_injective hcall)).2
        subst edgesLoop
        obtain ⟨mono, newEdge, field⟩ := hout
        refine ⟨mono, newEdge, tVec.val, bVec.val, tMid, bMid,
          tDomsLen, bDomsLen, peelsTmpl, peelsTDoms, peelsBlock, peelsBDoms, ?_⟩
        intro fidx ti bi hti hbi roots hroots n g' hmention hgroup
        have hfidx : fidx < (alloc.vec.Vec.len tVec).val := by
          rw [alloc.vec.Vec.len_val]
          exact (List.getElem?_eq_some_iff.mp hti).1
        exact field fidx (by change 0 ≤ fidx; omega) hfidx ti bi hti hbi
          roots hroots n g' hmention hgroup
      | inr p =>
        dsimp only at hcall hout
        obtain ⟨e, he⟩ := hout
        obtain ⟨rloop, edgesLoop⟩ := p
        dsimp only at he
        have hp := Result.ok_injective hcall
        have hloopOk : rloop = core.result.Result.Ok () := (Prod.mk.inj hp).1
        rw [he] at hloopOk
        cases hloopOk

private theorem scanFamilyInnerLoop
    (target_map : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (group_of : std.collections.hash.map.HashMap U32 Usize rustc_hash.FxBuildHasher alloc.alloc.Global)
    (t : term.Terms) (block_np g np_tmpl : Usize)
    (tmpl_tys : alloc.vec.Vec U32) (block_ctors : alloc.vec.Vec inductive.Ctor) :
    ∀ (iter : core.ops.range.Range Usize)
      (edges : std.collections.hash.set.HashSet (Usize × Usize) rustc_hash.FxBuildHasher alloc.alloc.Global)
      (out : Sum
        (std.collections.hash.set.HashSet (Usize × Usize) rustc_hash.FxBuildHasher alloc.alloc.Global)
        ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
          std.collections.hash.set.HashSet (Usize × Usize) rustc_hash.FxBuildHasher alloc.alloc.Global)),
      inductive.zero_rank_scan_family_loop0_loop0 target_map group_of iter t block_np g edges
        np_tmpl tmpl_tys block_ctors = .ok out →
      TermsPhysOK t →
      (∀ ty ∈ tmpl_tys.val, ty.val < termLen t.scope) →
      (∀ c ∈ block_ctors.val, CtorHandlesIn t c) →
      match out with
      | Sum.inl outEdges =>
          (∀ e, SetMem edges e → SetMem outEdges e) ∧
          (∀ e, SetMem outEdges e → SetMem edges e ∨ ScanEdgeGood group_of g e) ∧
          (∀ (cidx : Nat), iter.start.val ≤ cidx → cidx < iter.«end».val →
            ∀ tmpl_ty b_ctor, tmpl_tys.val[cidx]? = some tmpl_ty →
              block_ctors.val[cidx]? = some b_ctor →
              ∃ tDoms bDoms tMid bMid,
                tDoms.length = b_ctor.fields.val ∧ bDoms.length = b_ctor.fields.val ∧
                PeelsPis t.scope np_tmpl.val tmpl_ty tMid ∧ PeelsPiDomains t.scope tDoms tMid ∧
                PeelsPis t.scope block_np.val b_ctor.d.ty bMid ∧ PeelsPiDomains t.scope bDoms bMid ∧
                ∀ (fidx : Nat) ti bi, tDoms[fidx]? = some ti → bDoms[fidx]? = some bi →
                  ∀ roots, ZeroRankFieldScanRoots t.scope target_map.contents.lookup ti bi roots →
                    ∀ n g', ZeroRankMentionsConst t.scope roots n →
                      group_of.contents.lookup n = some g' →
                      g' ≠ g ∧ (outEdges.map.contents.lookup (g', g)).isSome)
      | Sum.inr p => ∃ err, p.1 = .Err err := by
  partial_induct inductive.zero_rank_scan_family_loop0_loop0
  intro loop ih iter edges out run ht hty hctor
  dsimp only at run
  obtain ⟨⟨step, iter1⟩, nextCall, run⟩ := bind_eq_ok run
  rcases range_next_cases nextCall with ⟨endReached, rfl, _⟩ | ⟨valid, rfl, bumped, endEq⟩
  · cases Result.ok_injective run
    refine ⟨?_, ?_, ?_⟩
    · intro e he; exact he
    · intro e he; exact Or.inl he
    · intro cidx hle hlt; omega
  · obtain ⟨ti, idxTi, run⟩ := bind_eq_ok run
    obtain ⟨bi, idxBi, run⟩ := bind_eq_ok run
    obtain ⟨⟨r, edges1⟩, scanCall, run⟩ := bind_eq_ok run
    have tiEq : tmpl_tys.val[iter.start.val]? = some ti := Layered.Nbe.vec_index idxTi
    have biEq : block_ctors.val[iter.start.val]? = some bi := Layered.Nbe.vec_index idxBi
    have tiBound : ti.val < termLen t.scope := hty ti (List.mem_of_getElem? tiEq)
    have biHandle : CtorHandlesIn t bi := hctor bi (List.mem_of_getElem? biEq)
    cases r with
    | Err e =>
      cases Result.ok_injective run
      exact ⟨e, rfl⟩
    | Ok u =>
      cases u
      have hscan := zero_rank_scan_ctor_spec ht tiBound biHandle scanCall
      obtain ⟨cmono, cnew, cprop⟩ := hscan
      have hrec := ih iter1 edges1 out run ht hty hctor
      cases out with
      | inr p => exact hrec
      | inl outEdges =>
        obtain ⟨hrecMono, hrecNew, hrecField⟩ := hrec
        refine ⟨?_, ?_, ?_⟩
        · intro q hq
          have hq1 : SetMem edges1 q :=
            (setMem_iff_hashSetMem).mpr (cmono q ((setMem_iff_hashSetMem).mp hq))
          exact hrecMono q hq1
        · intro q hq
          rcases hrecNew q hq with hOld | hGood
          · rcases cnew q ((setMem_iff_hashSetMem).mp hOld) with hOrig | hGood2
            · exact Or.inl ((setMem_iff_hashSetMem).mpr hOrig)
            · exact Or.inr hGood2
          · exact Or.inr hGood
        · intro cidx hle hlt tmpl_ty b_ctor hti hbi
          by_cases hEq : cidx = iter.start.val
          · subst cidx
            have htyEq : tmpl_ty = ti := by
              rw [tiEq] at hti
              exact (Option.some.inj hti).symm
            have hctorEq : b_ctor = bi := by
              rw [biEq] at hbi
              exact (Option.some.inj hbi).symm
            subst tmpl_ty
            subst b_ctor
            obtain ⟨tDoms, bDoms, tMid, bMid, lenT, lenB, peelT, peelTD, peelB, peelBD, field1⟩ :=
              cprop
            refine ⟨tDoms, bDoms, tMid, bMid, lenT, lenB, peelT, peelTD, peelB, peelBD, ?_⟩
            intro fidx ti' bi' hti' hbi' roots hroots n g' hmention hgroup
            obtain ⟨hne, hedge1⟩ :=
              field1 fidx ti' bi' hti' hbi' roots hroots n g' hmention hgroup
            have hMemOut : SetMem outEdges (g', g) :=
              hrecMono (g', g) ((setMem_iff_hashSetMem).mpr hedge1)
            exact ⟨hne, (setMem_iff_hashSetMem).mp hMemOut⟩
          · have hle1 : iter1.start.val ≤ cidx := by
              rw [bumped]
              omega
            have hlt1 : cidx < iter1.«end».val := by
              rw [endEq]
              exact hlt
            exact hrecField cidx hle1 hlt1 tmpl_ty b_ctor hti hbi

private theorem scanFamilyOuterLoop
    (target_map : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (group_of : std.collections.hash.map.HashMap U32 Usize rustc_hash.FxBuildHasher alloc.alloc.Global)
    (t : term.Terms) (block_np g : Usize) :
    ∀ (it : core.slice.iter.Iter
        (Usize × alloc.vec.Vec U32 × alloc.vec.Vec inductive.Ctor))
      (edges : std.collections.hash.set.HashSet (Usize × Usize) rustc_hash.FxBuildHasher alloc.alloc.Global)
      (out : (core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
        std.collections.hash.set.HashSet (Usize × Usize) rustc_hash.FxBuildHasher alloc.alloc.Global),
      inductive.zero_rank_scan_family_loop0 target_map group_of it t block_np g edges
        = .ok out →
      TermsPhysOK t →
      (∀ entry ∈ sliceRest it,
        (∀ ty ∈ entry.2.1.val, ty.val < termLen t.scope) ∧
        (∀ c ∈ entry.2.2.val, CtorHandlesIn t c)) →
      out.1 = .Ok () →
      (∀ e, SetMem edges e → SetMem out.2 e) ∧
      (∀ e, SetMem out.2 e → SetMem edges e ∨ ScanEdgeGood group_of g e) ∧
      ∀ entry ∈ sliceRest it,
        entry.2.1.val.length = entry.2.2.val.length ∧
        ∀ (cidx : Nat) tmpl_ty b_ctor,
          entry.2.1.val[cidx]? = some tmpl_ty → entry.2.2.val[cidx]? = some b_ctor →
          ∃ tDoms bDoms tMid bMid,
            tDoms.length = b_ctor.fields.val ∧ bDoms.length = b_ctor.fields.val ∧
            PeelsPis t.scope entry.1.val tmpl_ty tMid ∧ PeelsPiDomains t.scope tDoms tMid ∧
            PeelsPis t.scope block_np.val b_ctor.d.ty bMid ∧ PeelsPiDomains t.scope bDoms bMid ∧
            ∀ (fidx : Nat) ti bi, tDoms[fidx]? = some ti → bDoms[fidx]? = some bi →
              ∀ roots, ZeroRankFieldScanRoots t.scope target_map.contents.lookup ti bi roots →
                ∀ n g', ZeroRankMentionsConst t.scope roots n →
                  group_of.contents.lookup n = some g' →
                  g' ≠ g ∧ (out.2.map.contents.lookup (g', g)).isSome := by
  partial_induct inductive.zero_rank_scan_family_loop0
  intro loop ih it edges out run ht hfam hOk
  obtain ⟨res, outEdges⟩ := out
  dsimp only at run hOk ⊢
  subst res
  obtain ⟨⟨step, it1⟩, nextCall, run⟩ := bind_eq_ok run
  obtain ⟨head, tail⟩ := slice_next_rest nextCall
  cases src : sliceRest it with
  | nil =>
    simp only [src, List.head?_nil] at head
    subst step
    simp only [Aeneas.Std.uncurry_apply_pair] at run
    obtain ⟨_, houtEq⟩ := Prod.mk.inj (Result.ok_injective run)
    rw [← houtEq]
    refine ⟨?_, ?_, ?_⟩
    · intro e he; exact he
    · intro e he; exact Or.inl he
    · intro entry hentry
      simp at hentry
  | cons entry rest =>
    rcases entry with ⟨np_tmpl, tmpl_tys, block_ctors⟩
    simp only [src, List.head?_cons, List.tail_cons] at head tail
    subst step
    simp only [Aeneas.Std.uncurry_apply_pair] at run
    have hentryMem : (np_tmpl, tmpl_tys, block_ctors) ∈ sliceRest it := by
      rw [src]
      simp
    obtain ⟨hty, hctor⟩ := hfam (np_tmpl, tmpl_tys, block_ctors) hentryMem
    have hfamTail : ∀ entry ∈ sliceRest it1,
        (∀ ty ∈ entry.2.1.val, ty.val < termLen t.scope) ∧
        (∀ c ∈ entry.2.2.val, CtorHandlesIn t c) := by
      intro entry he
      rw [tail] at he
      apply hfam entry
      rw [src, List.mem_cons]
      exact Or.inr he
    by_cases hlen : (alloc.vec.Vec.len tmpl_tys != alloc.vec.Vec.len block_ctors) = true
    · rw [ite_eq_left hlen] at run
      obtain ⟨e, convCall, run⟩ := bind_eq_ok run
      obtain ⟨hfirst, _⟩ := Prod.mk.inj (Result.ok_injective run)
      cases hfirst
    · rw [ite_eq_right hlen] at run
      have hlenEq : alloc.vec.Vec.len tmpl_tys = alloc.vec.Vec.len block_ctors := by
        by_contra hne
        exact hlen (bne_iff_ne.mpr hne)
      have hlenVal : tmpl_tys.val.length = block_ctors.val.length := by
        have h := congrArg (fun u : Usize => u.val) hlenEq
        simpa only [alloc.vec.Vec.len_val] using h
      peel run as ⟨s, innerCall⟩
      have hinner := scanFamilyInnerLoop target_map group_of t block_np g np_tmpl
        tmpl_tys block_ctors { start := 0#usize, «end» := alloc.vec.Vec.len block_ctors }
        edges s innerCall ht hty hctor
      cases s with
      | inl edges1 =>
        dsimp only at hinner run
        have hrec := ih it1 edges1 (core.result.Result.Ok (), outEdges) run ht hfamTail rfl
        dsimp only at hrec
        obtain ⟨hrecMono, hrecNew, hrecAll⟩ := hrec
        obtain ⟨hinnerMono, hinnerNew, hinnerField⟩ := hinner
        refine ⟨?_, ?_, ?_⟩
        · intro e he
          exact hrecMono e (hinnerMono e he)
        · intro e he
          rcases hrecNew e he with hOld | hGood
          · rcases hinnerNew e hOld with hOrig | hGood2
            · exact Or.inl hOrig
            · exact Or.inr hGood2
          · exact Or.inr hGood
        · intro entry' hentry'
          simp only [List.mem_cons] at hentry'
          rcases hentry' with rfl | hmemRest
          · refine ⟨hlenVal, ?_⟩
            intro cidx tmpl_ty b_ctor hti hbi
            have hcidxBound : cidx < (alloc.vec.Vec.len block_ctors).val := by
              rw [alloc.vec.Vec.len_val]
              exact (List.getElem?_eq_some_iff.mp hbi).1
            have hres := hinnerField cidx (by change 0 ≤ cidx; omega) hcidxBound
              tmpl_ty b_ctor hti hbi
            obtain ⟨tDoms, bDoms, tMid, bMid, lenT, lenB, peelT, peelTD, peelB, peelBD, field1⟩ :=
              hres
            refine ⟨tDoms, bDoms, tMid, bMid, lenT, lenB, peelT, peelTD, peelB, peelBD, ?_⟩
            intro fidx ti bi hti' hbi' roots hroots n g' hmention hgroup
            obtain ⟨hne, hedge1⟩ :=
              field1 fidx ti bi hti' hbi' roots hroots n g' hmention hgroup
            have hMemOut : SetMem outEdges (g', g) :=
              hrecMono (g', g) ((setMem_iff_hashSetMem).mpr hedge1)
            exact ⟨hne, (setMem_iff_hashSetMem).mp hMemOut⟩
          · have hmemTail : entry' ∈ sliceRest it1 := by
              rw [tail]
              exact hmemRest
            exact hrecAll entry' hmemTail
      | inr p =>
        dsimp only at hinner run
        obtain ⟨err, herr⟩ := hinner
        have hpEq := Result.ok_injective run
        have hfirst := congrArg Prod.fst hpEq
        rw [herr] at hfirst
        cases hfirst

/-- `zero_rank_scan_family`: iterates `zero_rank_scan_ctor_spec` across every family member
`(np_tmpl, tmpl_tys, block_ctors)` in `family`. -/
theorem zero_rank_scan_family_spec {t : term.Terms} {block_np g : Usize}
    {family : Slice (Usize × alloc.vec.Vec U32 × alloc.vec.Vec inductive.Ctor)}
    {target_map : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {group_of : std.collections.hash.map.HashMap U32 Usize rustc_hash.FxBuildHasher alloc.alloc.Global}
    {edges edges' : std.collections.hash.set.HashSet (Usize × Usize)
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    (ht : TermsPhysOK t) (hfam : ZeroRankFamilyHandlesIn t family.val)
    (hcall : inductive.zero_rank_scan_family t block_np g family target_map group_of edges =
      .ok (.Ok (), edges')) :
    (∀ e, (edges.map.contents.lookup e).isSome → (edges'.map.contents.lookup e).isSome) ∧
    (∀ e, (edges'.map.contents.lookup e).isSome →
      (edges.map.contents.lookup e).isSome ∨
        (e.2 = g ∧ e.1 ≠ g ∧ ∃ n, group_of.contents.lookup n = some e.1)) ∧
    ∀ entry ∈ family.val,
      entry.2.1.val.length = entry.2.2.val.length ∧
      ∀ (cidx : Nat) tmpl_ty b_ctor,
        entry.2.1.val[cidx]? = some tmpl_ty → entry.2.2.val[cidx]? = some b_ctor →
        ∃ tDoms bDoms tMid bMid,
          tDoms.length = b_ctor.fields.val ∧ bDoms.length = b_ctor.fields.val ∧
          PeelsPis t.scope entry.1.val tmpl_ty tMid ∧ PeelsPiDomains t.scope tDoms tMid ∧
          PeelsPis t.scope block_np.val b_ctor.d.ty bMid ∧ PeelsPiDomains t.scope bDoms bMid ∧
          ∀ (fidx : Nat) ti bi, tDoms[fidx]? = some ti → bDoms[fidx]? = some bi →
            ∀ roots, ZeroRankFieldScanRoots t.scope target_map.contents.lookup ti bi roots →
              ∀ n g', ZeroRankMentionsConst t.scope roots n →
                group_of.contents.lookup n = some g' →
                g' ≠ g ∧ (edges'.map.contents.lookup (g', g)).isSome := by
  unfold inductive.zero_rank_scan_family at hcall
  obtain ⟨it, iterCall, hcall⟩ := bind_eq_ok hcall
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at iterCall
  have hit : ({ slice := family, i := 0 } : core.slice.iter.Iter _) = it :=
    Result.ok_injective iterCall
  have hrestEq : sliceRest it = family.val := by
    rw [← hit]
    simp [sliceRest]
  have hfamRest : ∀ entry ∈ sliceRest it,
      (∀ ty ∈ entry.2.1.val, ty.val < termLen t.scope) ∧
      (∀ c ∈ entry.2.2.val, CtorHandlesIn t c) := by
    intro entry he
    apply hfam entry
    rwa [hrestEq] at he
  have hloop := scanFamilyOuterLoop target_map group_of t block_np g
    it edges (core.result.Result.Ok (), edges') hcall ht hfamRest rfl
  dsimp only at hloop
  obtain ⟨hloopMono, hloopNew, hloopEntries⟩ := hloop
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    have hem : SetMem edges e := (setMem_iff_hashSetMem).mpr he
    exact (setMem_iff_hashSetMem).mp (hloopMono e hem)
  · intro e he
    have hem : SetMem edges' e := (setMem_iff_hashSetMem).mpr he
    rcases hloopNew e hem with hOld | hGood
    · exact Or.inl ((setMem_iff_hashSetMem).mp hOld)
    · exact Or.inr (by simpa [ScanEdgeGood] using hGood)
  · intro entry hentry
    have hentryRest : entry ∈ sliceRest it := by
      rw [hrestEq]
      exact hentry
    exact hloopEntries entry hentryRest

private theorem length_le_filter_ne_succ {l : List Nat} {n : Nat} (hnd : l.Nodup) :
    l.length ≤ (l.filter (· != n)).length + 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    by_cases ha : a = n
    · subst ha
      have hfilt : t.filter (· != a) = t :=
        List.filter_eq_self.mpr (fun y hy => bne_iff_ne.mpr (fun h => hnd.1 (h ▸ hy)))
      simp [hfilt]
    · have hih := ih hnd.2
      simp only [List.filter_cons, bne_iff_ne.mpr ha, ↓reduceIte, List.length_cons]
      omega

private theorem nodup_length_le_of_lt : ∀ (n : Nat) (l : List Nat),
    l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, hlt => absurd (hlt x (List.mem_cons_self ..)) (Nat.not_lt_zero _)
  | n + 1, l, hnd, hlt => by
    have hnd' : (l.filter (· != n)).Nodup := hnd.filter _
    have hlt' : ∀ y ∈ l.filter (· != n), y < n := fun y hy => by
      obtain ⟨hym, hne⟩ := List.mem_filter.mp hy
      have := hlt y hym
      have := bne_iff_ne.mp hne
      omega
    have h1 := length_le_filter_ne_succ (n := n) hnd
    have h2 := nodup_length_le_of_lt n _ hnd' hlt'
    omega

/-- `zero_rank_kahn_order_sound`: if `order` is a permutation of `0..<ngroups` and every edge
`(e.1, e.2)` appears in `order` with `e.1` strictly before `e.2` (`htopo` applied at the `idxOf`
positions of both endpoints), then `v ↦ order.idxOf v.val` is a strict topological rank along every
edge. -/
theorem zero_rank_kahn_order_sound {ngroups : Nat} {edges : List (Nat × Nat)}
    {order : List Nat}
    (hperm : order.Nodup ∧ order.length = ngroups ∧ ∀ x ∈ order, x < ngroups)
    (htopo : ∀ e ∈ edges, ∀ (i j : Nat), order[i]? = some e.1 → order[j]? = some e.2 → i < j) :
    ∃ pos : Fin ngroups → Nat,
      ∀ e ∈ edges, ∀ (h1 : e.1 < ngroups) (h2 : e.2 < ngroups),
        pos ⟨e.1, h1⟩ < pos ⟨e.2, h2⟩ := by
  have hmem : ∀ x < ngroups, x ∈ order := fun x hx => by
    by_contra hnot
    have hle := nodup_length_le_of_lt ngroups (x :: order)
      (List.nodup_cons.mpr ⟨hnot, hperm.1⟩)
      (fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact hperm.2.2 y hy)
    simp only [List.length_cons, hperm.2.1] at hle
    omega
  refine ⟨fun v => order.idxOf v.val, fun e he h1 h2 => ?_⟩
  have hm1 := hmem e.1 h1
  have hm2 := hmem e.2 h2
  have hi1 : order[order.idxOf e.1]? = some e.1 := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hm1), List.getElem_idxOf]
  have hi2 : order[order.idxOf e.2]? = some e.2 := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hm2), List.getElem_idxOf]
  exact htopo e he _ _ hi1 hi2

/-- `zero_rank_check_acyclic`: Kahn's algorithm on `0..ngroups` produces a strict topological
rank `pos : Fin ngroups → Nat` whenever `zero_rank_check_acyclic` returns `.Ok ()`. -/
theorem zero_rank_check_acyclic_spec {ngroups : Usize}
    {edges : std.collections.hash.set.HashSet (Usize × Usize)
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hbounds : ∀ e, (edges.map.contents.lookup e).isSome →
      e.1.val < ngroups.val ∧ e.2.val < ngroups.val ∧ e.1 ≠ e.2)
    (hcall : inductive.zero_rank_check_acyclic ngroups edges = .ok (.Ok ())) :
    ∃ pos : Fin ngroups.val → Nat,
      ∀ u v (hu : u.val < ngroups.val) (hv : v.val < ngroups.val),
        (edges.map.contents.lookup (u, v)).isSome →
        pos ⟨u.val, hu⟩ < pos ⟨v.val, hv⟩ := by
  sorry

/-! ### Name-blind template run (`inductive.rs:2376-2461, 2567-2663`, Flag 2a-7) -/

/-- `Nested.fresh_local_name`: when `nst.local_names = some next`, returns a fresh synthetic id
`next ≠ 0` with `env_names_len ≤ next` and decrements `local_names`; when `none`, returns `none`. -/
theorem nested_fresh_local_name_spec {nst nst' : inductive.Nested} {env_names_len : Usize}
    {res : Option U32}
    (hcall : inductive.Nested.fresh_local_name nst env_names_len = .ok (.Ok res, nst')) :
    nst' = { nst with local_names := nst'.local_names } ∧
    (nst.local_names = none → res = none ∧ nst'.local_names = none) ∧
    (∀ next, nst.local_names = some next →
      res = some next ∧ next ≠ 0#u32 ∧ env_names_len.val ≤ next.val ∧
      ∃ next', nst'.local_names = some next' ∧ next'.val = next.val - 1) := by
  unfold inductive.Nested.fresh_local_name core.option.Option.as_mut at hcall
  cases mode : nst.local_names with
  | none =>
    simp only [mode, bind_ok] at hcall
    change Result.ok (core.result.Result.Ok none, { nst with local_names := none }) = .ok (.Ok res, nst') at hcall
    obtain ⟨answer, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    cases answer
    simp
  | some next =>
    simp only [mode, bind_ok] at hcall
    let refuse : Result (core.result.Result (Option U32) (error_ast.Error error.Diagnostic) × inductive.Nested) :=
      core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
        (toStr "local template name exhausted") >>= fun e =>
      .ok (.Err e, { nst with local_names := some next })
    let step (i : Usize) : Result
        (core.result.Result (Option U32) (error_ast.Error error.Diagnostic) × inductive.Nested) :=
      if i < env_names_len then refuse
      else lift (Std.U32.wrapping_sub next 1#u32) >>= fun next' =>
        .ok (.Ok (some next), { nst with local_names := some next' })
    let nonzeroRun : Result
        (core.result.Result (Option U32) (error_ast.Error error.Diagnostic) × inductive.Nested) :=
      lift (UScalar.cast .Usize next) >>= step
    change (if next = 0#u32 then refuse else nonzeroRun) = .ok (.Ok res, nst') at hcall
    split at hcall
    · dsimp only [refuse] at hcall
      obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
      cases Result.ok_injective hcall
    · rename_i nonzero
      dsimp only [nonzeroRun] at hcall
      obtain ⟨i, cast, hcall⟩ := bind_eq_ok hcall
      change (if i < env_names_len then refuse else
        lift (Std.U32.wrapping_sub next 1#u32) >>= fun next' =>
          Result.ok (.Ok (some next), { nst with local_names := some next' })) = .ok (.Ok res, nst') at hcall
      split at hcall
      · dsimp only [refuse] at hcall
        obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
        cases Result.ok_injective hcall
      · rename_i inRange
        obtain ⟨next', dec, hcall⟩ := bind_eq_ok hcall
        obtain ⟨answer, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        cases answer
        have val : i.val = next.val := by
          rw [← Result.ok_injective cast]
          exact Layered.Nbe.cast_u32_usize_val _
        have bound : env_names_len.val ≤ next.val := by
          rw [← val]
          exact Nat.le_of_not_gt inRange
        have positive : (1#u32 : U32).val ≤ next.val := by
          by_contra tooSmall
          apply nonzero
          apply UScalar.eq_of_val_eq
          change ¬ 1 ≤ next.val at tooSmall
          change next.val = 0
          omega
        have decVal : next'.val = next.val - 1 := by
          rw [← Result.ok_injective dec]
          exact Leap.Refinement.Models.uscalar_wrapping_sub_val _ _ positive
        refine ⟨rfl, by simp, ?_⟩
        intro n eq
        cases Option.some.inj eq
        exact ⟨rfl, nonzero, bound, next', rfl, decVal⟩

/-- Non-value metadata of `term.Terms` preserved across term-building operations and required
to transport `InputUnpacked`, `freshBase`, `Unleased`, and unpacked hint bases across `Terms.rewind` (Z1). -/
structure TermsMetaKept (t t' : term.Terms) : Prop where
  packedFlat : t'.scope.packed.base.flat = t.scope.packed.base.flat
  extraFlat : t'.scope.extra.base.flat = t.scope.extra.base.flat
  levelArgsFlat : t'.scope.level_args.base.flat = t.scope.level_args.base.flat
  wideMasksFlat : t'.scope.wide_masks.base.flat = t.scope.wide_masks.base.flat
  natsFlat : t'.scope.nats.base.flat = t.scope.nats.base.flat
  strsFlat : t'.scope.strs.base.flat = t.scope.strs.base.flat
  freeBoundsFlat : t'.scope.free_bounds.base.flat = t.scope.free_bounds.base.flat
  levelsFlat : t'.u.levels.base.flat = t.u.levels.base.flat
  mapFlat : t'.u.map.base.flat = t.u.map.base.flat
  hintsPacked : t'.scope.hints.packed = t.scope.hints.packed
  baseLen : t'.scope.base_len = t.scope.base_len
  packedLeases : t'.scope.packed.leases = t.scope.packed.leases
  extraLeases : t'.scope.extra.leases = t.scope.extra.leases
  levelArgsLeases : t'.scope.level_args.leases = t.scope.level_args.leases
  wideMasksLeases : t'.scope.wide_masks.leases = t.scope.wide_masks.leases
  natsLeases : t'.scope.nats.leases = t.scope.nats.leases
  strsLeases : t'.scope.strs.leases = t.scope.strs.leases
  freeBoundsLeases : t'.scope.free_bounds.leases = t.scope.free_bounds.leases
  hintHeadsLeases : t'.scope.hints.heads.leases = t.scope.hints.heads.leases
  hintPrevLeases : t'.scope.hints.previous.leases = t.scope.hints.previous.leases
  levelsLeases : t'.u.levels.leases = t.u.levels.leases
  mapLeases : t'.u.map.leases = t.u.map.leases
  hintBasesUnpacked : HintBasesUnpacked t.scope.hints → HintBasesUnpacked t'.scope.hints

theorem TermsMetaKept.refl (t : term.Terms) : TermsMetaKept t t :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩

theorem TermsMetaKept.trans {a b c : term.Terms}
    (h1 : TermsMetaKept a b) (h2 : TermsMetaKept b c) : TermsMetaKept a c :=
  ⟨h2.packedFlat.trans h1.packedFlat, h2.extraFlat.trans h1.extraFlat,
   h2.levelArgsFlat.trans h1.levelArgsFlat, h2.wideMasksFlat.trans h1.wideMasksFlat,
   h2.natsFlat.trans h1.natsFlat, h2.strsFlat.trans h1.strsFlat,
   h2.freeBoundsFlat.trans h1.freeBoundsFlat, h2.levelsFlat.trans h1.levelsFlat,
   h2.mapFlat.trans h1.mapFlat, h2.hintsPacked.trans h1.hintsPacked,
   h2.baseLen.trans h1.baseLen, h2.packedLeases.trans h1.packedLeases,
   h2.extraLeases.trans h1.extraLeases, h2.levelArgsLeases.trans h1.levelArgsLeases,
   h2.wideMasksLeases.trans h1.wideMasksLeases, h2.natsLeases.trans h1.natsLeases,
   h2.strsLeases.trans h1.strsLeases, h2.freeBoundsLeases.trans h1.freeBoundsLeases,
   h2.hintHeadsLeases.trans h1.hintHeadsLeases, h2.hintPrevLeases.trans h1.hintPrevLeases,
   h2.levelsLeases.trans h1.levelsLeases, h2.mapLeases.trans h1.mapLeases,
   fun h => h2.hintBasesUnpacked (h1.hintBasesUnpacked h)⟩

/-- Name-blind `param_locals` frame inside `Nested::new_template` (`check_zero_rank_inner`).
Runs `Checker::pi`, `Checker::checked_local`, and `Terms::subst` under `EngineTermsPhysOK` with
zero global `TermNamesIn` premise, preserving `EngineTermsPhysOK`, `TermsPrefix`, and `TermsMetaKept`. -/
theorem zero_rank_param_locals_terms_frame {ck ck' : check.Checker}
    {ty : U32} {np : Usize}
    {r : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK ck.en) (hty : ty.val < termLen ck.en.t.scope)
    (hcall : inductive.param_locals ck ty np = .ok (r, ck')) :
    EngineTermsPhysOK ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
    TermsMetaKept ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    (∀ ps, r = .Ok ps → ∀ p ∈ ps.val, p.val < termLen ck'.en.t.scope) := by
  sorry

/-- `Nested.new_template`: opens container parameter locals under name-blind `TermsPhysOK` +
`StoreTermsIn` with `local_names = some U32.MAX`, mutating only `s.t` and `checks`. -/
theorem nested_new_template_terms_frame {s s' : parse.Input} {checks checks' : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {skip : alloc.vec.Vec U32}
    {r : core.result.Result inductive.Nested (error_ast.Error error.Diagnostic)}
    (ht : TermsPhysOK s.t) (hstr : StoreTermsIn checks s.t.scope)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn s.t ind)
    (hctors : ∀ c ∈ ctors.val, CtorHandlesIn s.t c)
    (hcall : inductive.Nested.new_template s checks inds ctors skip = .ok (r, s', checks')) :
    s' = { s with t := s'.t } ∧
    TermsPhysOK s'.t ∧ TermsPrefix s.t s'.t ∧ TermsMetaKept s.t s'.t ∧
    StoreTermsIn checks' s'.t.scope ∧
    ∀ tmpl, r = .Ok tmpl →
      NestedTermsWF tmpl s'.t ∧
      tmpl.local_names = some core.num.U32.MAX ∧
      tmpl.skip_containers = skip := by
  sorry

private theorem termsMeta_of_backings {t t' : term.Terms}
    (kept : Layered.Stateful.TermsBackingKept t t') (bases : Layered.Session.TermsFlatBasesKept t t') :
    TermsMetaKept t t' := by
  obtain ⟨packed, extra, args, masks, nats, strs, bounds, levels, levelMap⟩ := bases
  obtain ⟨pL, eL, aL, wL, nL, sL, fL, _, _, _, _, _, _, _, heads, prev, hints, base, vL, _, mL, _, hintKeep⟩ :=
    kept
  exact ⟨packed, extra, args, masks, nats, strs, bounds, levels, levelMap, hints, base,
    pL, eL, aL, wL, nL, sL, fL, heads, prev, vL, mL, hintKeep⟩

/-- `Nested.bind` physical frame (name-blind half, `checker_bind_terms_phys_frame`): requires
`NestedTermsWF nst s.t`, mutates only `s.t`, and preserves `TermsPhysOK`, `TermsPrefix`, and
`TermsMetaKept` without global `TermNamesIn`. -/
theorem nested_bind_terms_frame {nst : inductive.Nested} {s s' : parse.Input}
    {e e' : U32} {lambda : Bool}
    (ht : TermsPhysOK s.t) (hnst : NestedTermsWF nst s.t) (he : e.val < termLen s.t.scope)
    (hcall : inductive.Nested.bind nst s e lambda = .ok (e', s')) :
    s' = { s with t := s'.t } ∧
    TermsPhysOK s'.t ∧ TermsPrefix s.t s'.t ∧ TermsMetaKept s.t s'.t ∧
    e'.val < termLen s'.t.scope := by
  obtain ⟨shape, terms, pre, kept, bases, _, _, bounded⟩ :=
    nested_bind_storage_frame ht hnst he hcall
  exact ⟨shape, terms, pre, termsMeta_of_backings kept bases, bounded⟩

private theorem terms_subst_name_blind {t t' : term.Terms} {body arg out : U32}
    (ht : TermsPhysOK t) (bodyIn : body.val < termLen t.scope) (argIn : arg.val < termLen t.scope)
    (call : term.Terms.subst t body arg = .ok (out, t')) :
    TermsPhysOK t' ∧ TermsPrefix t t' ∧ TermsMetaKept t t' ∧ out.val < termLen t'.scope := by
  let singleton : Slice U32 := { leng := 1, list := .cons arg .nil, bound := by scalar_tac }
  have many : term.Terms.subst_many t body singleton = .ok (out, t') := by
    have len : Slice.len singleton = 1#usize := by apply UScalar.eq_of_val_eq; rfl
    have index : Slice.index_usize singleton 0#usize = .ok arg := rfl
    unfold term.Terms.subst_many term.scope_adapter.many
    rw [len, ite_eq_left rfl, index, bind_ok]
    exact call
  obtain ⟨bodyTree, bodyRead⟩ := ht.store.terms.decodes body bodyIn
  obtain ⟨argTree, argRead⟩ := ht.store.terms.decodes arg argIn
  obtain ⟨shape, store, grow, value⟩ := terms_subst_ok ht.store bodyRead argRead call
  have sameU : t'.u = t.u := by rw [shape]
  have levels : LevelArenaWF t'.u.levels := sameU.symm ▸ ht.levels
  have termPhys : TermsPhysOK t' := ⟨store, levels, ht.inst.scope_grow shape grow⟩
  have a := ht.store.terms.store
  have b := store.terms.store
  have pre : TermsPrefix t t' :=
    ⟨arenaVals_prefix_of_extends a.packed b.packed grow.packed,
     arenaVals_prefix_of_extends a.extra b.extra grow.extra,
     arenaVals_prefix_of_extends a.level_args b.level_args grow.level_args,
     arenaVals_prefix_of_extends a.wide_masks b.wide_masks grow.wide_masks,
     arenaVals_prefix_of_extends a.nats b.nats grow.nats,
     arenaVals_prefix_of_extends a.strs b.strs grow.strs,
     by rw [sameU]⟩
  obtain ⟨p, e, a, w, n, s, f, u⟩ := terms_subst_many_bases many
  have exactBases : Layered.Session.TermsFlatBasesKept t t' :=
    ⟨congrArg (·.flat) p, congrArg (·.flat) e, congrArg (·.flat) a, congrArg (·.flat) w,
     congrArg (·.flat) n, congrArg (·.flat) s, congrArg (·.flat) f,
     congrArg (fun u : term.Universes => u.levels.base.flat) u,
     congrArg (fun u : term.Universes => u.map.base.flat) u⟩
  obtain ⟨_, read⟩ := rawTermDenotes_cell value
  exact ⟨termPhys, pre, termsMeta_of_backings (terms_subst_many_backing many) exactBases,
    termCell_some_lt store.terms.store.packed read⟩

private theorem instantiateParamsLoopTerms :
    ∀ (it : core.slice.iter.Iter U32) (s : parse.Input) (e : U32)
      (out : core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.Input),
      inductive.Nested.instantiate_params_loop it s e = .ok out →
      TermsPhysOK s.t → e.val < termLen s.t.scope →
      (∀ arg ∈ sliceRest it, arg.val < termLen s.t.scope) →
      out.2 = { s with t := out.2.t } ∧ TermsPhysOK out.2.t ∧
        TermsPrefix s.t out.2.t ∧ TermsMetaKept s.t out.2.t ∧
        ∀ value, out.1 = .Ok value → value.val < termLen out.2.t.scope := by
  partial_induct inductive.Nested.instantiate_params_loop
  intro loop ih it s e out call phys eIn argsIn
  obtain ⟨⟨step, it'⟩, iter, call⟩ := bind_eq_ok call
  obtain ⟨head, tail⟩ := slice_next_rest iter
  cases step with
  | none =>
    cases Result.ok_injective call
    exact ⟨rfl, phys, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _, fun _ accepted => by cases accepted; exact eIn⟩
  | some arg =>
    obtain ⟨_, deref, call⟩ := bind_eq_ok call
    cases Result.ok_injective deref
    obtain ⟨view, read, call⟩ := bind_eq_ok call
    cases view with
    | Pi _ body =>
      obtain ⟨⟨value, next⟩, subst, call⟩ := bind_eq_ok call
      have bodyIn : body.val < termLen s.t.scope :=
        (children_lt_of_storeOK phys.store (view_node_spec read)).2
      have argMem : arg ∈ sliceRest it := List.mem_of_mem_head? head.symm
      obtain ⟨phys', pre, kept, valueIn⟩ := terms_subst_name_blind phys bodyIn (argsIn arg argMem) subst
      have termsLe := termLen_le_of_prefix phys.store.terms.store phys'.store.terms.store pre
      obtain ⟨shape, post, pre', kept', good⟩ := ih _ _ _ _ call phys' valueIn
        (fun p member => (argsIn p (sliceRest_tail_mem tail member)).trans_le termsLe)
      exact ⟨shape, post, pre.trans pre', kept.trans kept', good⟩
    | _ =>
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact ⟨rfl, phys, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _, fun _ impossible => by cases impossible⟩

/-- `Nested.instantiate_params`: substitutes `params` into leading `Pi`s of `e`, mutating only
`s.t` and preserving `TermsPhysOK`, `TermsPrefix`, and `TermsMetaKept` without global `TermNamesIn`. -/
theorem nested_instantiate_params_frame {nst : inductive.Nested} {s s' : parse.Input}
    {e : U32} {params : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (ht : TermsPhysOK s.t) (he : e.val < termLen s.t.scope)
    (hp : ∀ p ∈ params.val, p.val < termLen s.t.scope)
    (hcall : inductive.Nested.instantiate_params nst s e params = .ok (r, s')) :
    s' = { s with t := s'.t } ∧
    TermsPhysOK s'.t ∧ TermsPrefix s.t s'.t ∧ TermsMetaKept s.t s'.t ∧
    ∀ e', r = .Ok e' → e'.val < termLen s'.t.scope := by
  unfold inductive.Nested.instantiate_params at hcall
  obtain ⟨it, iter, hcall⟩ := bind_eq_ok hcall
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at iter
  cases Result.ok_injective iter
  exact instantiateParamsLoopTerms _ _ _ _ hcall ht he (by simpa [sliceRest] using hp)

private theorem termLen_le_of_termsPrefix {t t' : term.Terms}
    (ht : TermsPhysOK t) (ht' : TermsPhysOK t') (hpre : TermsPrefix t t') :
    termLen t.scope ≤ termLen t'.scope :=
  termLen_le_of_prefix ht.store.terms.store ht'.store.terms.store hpre

private theorem levelLen_le_of_termsPrefix {t t' : term.Terms}
    (ht : TermsPhysOK t) (ht' : TermsPhysOK t') (hpre : TermsPrefix t t') :
    arenaLen t.u.levels ≤ arenaLen t'.u.levels := by
  have h := hpre.levels.length_le
  rwa [arenaVals_length ht.levels.mem, arenaVals_length ht'.levels.mem] at h

private theorem declHandlesIn_of_termsPrefix {t t' : term.Terms} {d : env.Decl}
    (h : DeclHandlesIn t d) (ht : TermsPhysOK t) (ht' : TermsPhysOK t')
    (hpre : TermsPrefix t t') : DeclHandlesIn t' d :=
  envHandlesIn_mono_terms (rows := fun _ => some d) ht.store.terms.store ht'.store.terms.store
    ht.levels.mem ht'.levels.mem (fun _ _ hd => by cases hd; exact h) hpre 0#u32 d rfl

private theorem nestedTermsWF_grow {nst : inductive.Nested} {t t' : term.Terms}
    (h : NestedTermsWF nst t) (ht : TermsPhysOK t) (ht' : TermsPhysOK t')
    (hpre : TermsPrefix t t') : NestedTermsWF nst t' := by
  have termsLe := termLen_le_of_termsPrefix ht ht' hpre
  have levelsLe := levelLen_le_of_termsPrefix ht ht' hpre
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h.groups, ?_⟩
  · intro l hl
    obtain ⟨ty, val⟩ := h.locals l hl
    exact ⟨ty.trans_le termsLe, fun v hv => (val v hv).trans_le termsLe⟩
  · intro p hp
    exact (h.params p hp).trans_le termsLe
  · intro l hl
    exact (h.levels l hl).trans_le levelsLe
  · intro ind hind
    exact declHandlesIn_of_termsPrefix (h.inds ind hind) ht ht' hpre
  · intro c hc
    exact declHandlesIn_of_termsPrefix (h.ctors c hc) ht ht' hpre
  · intro p hp
    exact (h.mapping p hp).trans_le termsLe
  · intro p hp
    obtain ⟨first, second⟩ := h.replaced p hp
    exact ⟨first.trans_le termsLe, second.trans_le termsLe⟩

private theorem terms_node_terms_meta_frame {t t' : term.Terms} {nd : expr_ast.Node} {e : U32}
    (ht : TermsPhysOK t) (hcall : term.Terms.node t nd = .ok (e, t')) :
    TermsPhysOK t' ∧ TermsPrefix t t' ∧ TermsMetaKept t t' ∧ e.val < termLen t'.scope := by
  obtain ⟨phys, pre, backing, bases, _, _, bound⟩ := terms_node_storage_frame ht hcall
  exact ⟨phys, pre, termsMeta_of_backings backing bases, bound⟩

private theorem terms_level_meta_frame {t t' : term.Terms} {u : level_ast.Univ} {l : U32}
    (ht : TermsPhysOK t) (hcall : term.Terms.level t u = .ok (l, t')) :
    TermsPhysOK t' ∧ TermsPrefix t t' ∧ TermsMetaKept t t' ∧ l.val < arenaLen t'.u.levels := by
  obtain ⟨phys, pre, bound, _⟩ := terms_level_terms_frame ht hcall
  obtain ⟨scopeEq, backing⟩ := terms_level_backing hcall
  have grow : TermArenaGrowth t t' := term_level_arena_growth hcall
  have mapKeep : Layered.Session.MapKeep t t' := terms_level_mapKeep hcall
  have bases : Layered.Session.TermsFlatBasesKept t t' :=
    ⟨congrArg (fun sc : scope_backend.Storage => sc.packed.base.flat) scopeEq,
     congrArg (fun sc : scope_backend.Storage => sc.extra.base.flat) scopeEq,
     congrArg (fun sc : scope_backend.Storage => sc.level_args.base.flat) scopeEq,
     congrArg (fun sc : scope_backend.Storage => sc.wide_masks.base.flat) scopeEq,
     congrArg (fun sc : scope_backend.Storage => sc.nats.base.flat) scopeEq,
     congrArg (fun sc : scope_backend.Storage => sc.strs.base.flat) scopeEq,
     congrArg (fun sc : scope_backend.Storage => sc.free_bounds.base.flat) scopeEq,
     congrArg (fun b => b.flat) grow.levels.base,
     mapKeep⟩
  exact ⟨phys, pre, termsMeta_of_backings backing bases, bound⟩

private theorem terms_constant_terms_frame {t t' : term.Terms} {n : U32} {args : Slice U32}
    {out : U32} (ht : TermsPhysOK t) (hcall : term.Terms.constant t n args = .ok (out, t')) :
    TermsPhysOK t' ∧ TermsPrefix t t' ∧ TermsMetaKept t t' ∧ out.val < termLen t'.scope := by
  unfold term.Terms.constant at hcall
  obtain ⟨ua, _, hcall⟩ := bind_eq_ok hcall
  exact terms_node_terms_meta_frame ht (nd := .Const n ua) hcall

private theorem terms_app_terms_frame {t t' : term.Terms} {f a out : U32}
    (ht : TermsPhysOK t) (hcall : term.Terms.app t f a = .ok (out, t')) :
    TermsPhysOK t' ∧ TermsPrefix t t' ∧ TermsMetaKept t t' ∧ out.val < termLen t'.scope := by
  unfold term.Terms.app at hcall
  exact terms_node_terms_meta_frame ht (nd := .App f a) hcall

private theorem terms_apps_loop_terms_frame :
    ∀ (iter : core.slice.iter.Iter U32) (t : term.Terms) (f : U32) (out : U32 × term.Terms),
      term.Terms.apps_loop iter t f = .ok out → TermsPhysOK t →
      TermsPhysOK out.2 ∧ TermsPrefix t out.2 ∧ TermsMetaKept t out.2 ∧
        (f.val < termLen t.scope → out.1.val < termLen out.2.scope) := by
  partial_induct term.Terms.apps_loop
  intro loop ih iter t f out hcall ht
  obtain ⟨⟨o, iter1⟩, _, hcall⟩ := bind_eq_ok hcall
  cases o with
  | none =>
    cases Result.ok_injective hcall
    exact ⟨ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _, id⟩
  | some a =>
    obtain ⟨⟨f1, t1⟩, app, hcall⟩ := bind_eq_ok hcall
    obtain ⟨ht1, pre1, meta1, bound1⟩ := terms_app_terms_frame ht app
    obtain ⟨ht2, pre2, meta2, bound2⟩ := ih _ _ _ _ hcall ht1
    exact ⟨ht2, pre1.trans pre2, meta1.trans meta2, fun _ => bound2 bound1⟩

private theorem terms_apps_terms_frame {t t' : term.Terms} {f e : U32} {args : Slice U32}
    (ht : TermsPhysOK t) (hcall : term.Terms.apps t f args = .ok (e, t')) :
    TermsPhysOK t' ∧ TermsPrefix t t' ∧ TermsMetaKept t t' ∧
      (f.val < termLen t.scope → e.val < termLen t'.scope) := by
  unfold term.Terms.apps at hcall
  obtain ⟨iter, _, hcall⟩ := bind_eq_ok hcall
  exact terms_apps_loop_terms_frame iter t f (e, t') hcall ht

private abbrev CopyGoMemo := std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global
private abbrev CopyGoOut := U32 × term.Terms × inductive.LevelCopy × CopyGoMemo

private def CopyGoMemoOK (t : term.Terms) (m : CopyGoMemo) : Prop :=
  ∀ k v, (k, v) ∈ m.contents.entries → v.val < termLen t.scope

private theorem levelCopyMaxTerms {self : inductive.LevelCopy} {t : term.Terms} {l1 l2 : U32}
    {out : U32 × inductive.LevelCopy × term.Terms}
    (run : inductive.LevelCopy.mk_max self t l1 l2 = .ok out) (ht : TermsPhysOK t) :
    TermsPhysOK out.2.2 ∧ TermsPrefix t out.2.2 ∧ TermsMetaKept t out.2.2 := by
  unfold inductive.LevelCopy.mk_max at run
  obtain ⟨⟨b1, k1⟩, _, run⟩ := bind_eq_ok run
  obtain ⟨⟨b2, k2⟩, _, run⟩ := bind_eq_ok run
  obtain ⟨b, _, run⟩ := bind_eq_ok run
  obtain ⟨s, sCall, run⟩ := bind_eq_ok run
  cases s with
  | inr r =>
    have hr : r.2.2 = t := by
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at sCall
        cases Result.ok_injective sCall
      | true =>
        simp only [↓reduceIte] at sCall
        obtain ⟨b3, _, sCall⟩ := bind_eq_ok sCall
        cases b3 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at sCall
          cases Result.ok_injective sCall
        | true =>
          simp only [↓reduceIte] at sCall
          split at sCall
          · cases Result.ok_injective sCall; rfl
          · cases Result.ok_injective sCall; rfl
    simp only at run
    have hout : out = r := (Result.ok_injective run).symm
    subst out
    rw [hr]
    exact ⟨ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _⟩
  | inl u =>
    simp only at run
    split at run
    · cases Result.ok_injective run
      exact ⟨ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _⟩
    · obtain ⟨b3, _, run⟩ := bind_eq_ok run
      split at run
      · cases Result.ok_injective run
        exact ⟨ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _⟩
      · obtain ⟨b4, _, run⟩ := bind_eq_ok run
        split at run
        · cases Result.ok_injective run
          exact ⟨ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _⟩
        · obtain ⟨i, _, run⟩ := bind_eq_ok run
          obtain ⟨u0, _, run⟩ := bind_eq_ok run
          obtain ⟨s1, s1Call, run⟩ := bind_eq_ok run
          cases s1 with
          | inr r1 =>
            have hr1 : r1.2.2 = t := by
              cases u0 with
              | Max x y =>
                simp only at s1Call
                split at s1Call
                · cases Result.ok_injective s1Call; rfl
                · split at s1Call
                  · cases Result.ok_injective s1Call; rfl
                  · cases Result.ok_injective s1Call
              | Zero => simp only at s1Call; cases Result.ok_injective s1Call
              | Param _ => simp only at s1Call; cases Result.ok_injective s1Call
              | Succ _ => simp only at s1Call; cases Result.ok_injective s1Call
              | IMax _ _ => simp only at s1Call; cases Result.ok_injective s1Call
            simp only at run
            have hout : out = r1 := (Result.ok_injective run).symm
            subst out
            rw [hr1]
            exact ⟨ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _⟩
          | inl u1 =>
            simp only at run
            obtain ⟨i1, _, run⟩ := bind_eq_ok run
            obtain ⟨u1, _, run⟩ := bind_eq_ok run
            obtain ⟨s2, s2Call, run⟩ := bind_eq_ok run
            cases s2 with
            | inr r2 =>
              have hr2 : r2.2.2 = t := by
                cases u1 with
                | Max x y =>
                  simp only at s2Call
                  split at s2Call
                  · cases Result.ok_injective s2Call; rfl
                  · split at s2Call
                    · cases Result.ok_injective s2Call; rfl
                    · cases Result.ok_injective s2Call
                | Zero => simp only at s2Call; cases Result.ok_injective s2Call
                | Param _ => simp only at s2Call; cases Result.ok_injective s2Call
                | Succ _ => simp only at s2Call; cases Result.ok_injective s2Call
                | IMax _ _ => simp only at s2Call; cases Result.ok_injective s2Call
              simp only at run
              have hout : out = r2 := (Result.ok_injective run).symm
              subst out
              rw [hr2]
              exact ⟨ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _⟩
            | inl u2 =>
              simp only at run
              split at run
              · split at run
                · cases Result.ok_injective run
                  exact ⟨ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _⟩
                · cases Result.ok_injective run
                  exact ⟨ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _⟩
              · obtain ⟨⟨lv, t1⟩, levelCall, run⟩ := bind_eq_ok run
                have hout : out = (lv, self, t1) := (Result.ok_injective run).symm
                subst out
                obtain ⟨phys, pre, mk, _⟩ := terms_level_meta_frame ht levelCall
                exact ⟨phys, pre, mk⟩

private theorem levelCopyIMaxTerms {self : inductive.LevelCopy} {t : term.Terms} {l1 l2 : U32}
    {out : U32 × inductive.LevelCopy × term.Terms}
    (run : inductive.LevelCopy.mk_imax self t l1 l2 = .ok out) (ht : TermsPhysOK t) :
    TermsPhysOK out.2.2 ∧ TermsPrefix t out.2.2 ∧ TermsMetaKept t out.2.2 := by
  unfold inductive.LevelCopy.mk_imax at run
  obtain ⟨⟨b, self1⟩, _, run⟩ := bind_eq_ok run
  cases b with
  | true =>
    exact levelCopyMaxTerms run ht
  | false =>
    obtain ⟨b1, _, run⟩ := bind_eq_ok run
    split at run
    · cases Result.ok_injective run
      exact ⟨ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _⟩
    · obtain ⟨⟨b11, k1⟩, _, run⟩ := bind_eq_ok run
      obtain ⟨b2, _, run⟩ := bind_eq_ok run
      obtain ⟨s, sCall, run⟩ := bind_eq_ok run
      cases s with
      | inr r =>
        have hr : r.2.2 = t := by
          cases b2 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at sCall
            cases Result.ok_injective sCall
          | true =>
            simp only [↓reduceIte] at sCall
            split at sCall
            · cases Result.ok_injective sCall; rfl
            · cases Result.ok_injective sCall
        simp only at run
        have hout : out = r := (Result.ok_injective run).symm
        subst out
        rw [hr]
        exact ⟨ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _⟩
      | inl self2 =>
        simp only at run
        split at run
        · cases Result.ok_injective run
          exact ⟨ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _⟩
        · obtain ⟨⟨lv, t1⟩, levelCall, run⟩ := bind_eq_ok run
          have hout : out = (lv, self2, t1) := (Result.ok_injective run).symm
          subst out
          obtain ⟨phys, pre, mk, _⟩ := terms_level_meta_frame ht levelCall
          exact ⟨phys, pre, mk⟩

private theorem levelCopyLevelTerms :
    ∀ (self : inductive.LevelCopy) (t : term.Terms) (l : U32)
      (out : (U32 × Bool) × inductive.LevelCopy × term.Terms),
      inductive.LevelCopy.level self t l = .ok out → TermsPhysOK t →
      TermsPhysOK out.2.2 ∧ TermsPrefix t out.2.2 ∧ TermsMetaKept t out.2.2 := by
  partial_induct inductive.LevelCopy.level
  intro loop ih self t l out run ht
  obtain ⟨o, getCall, run⟩ := bind_eq_ok run
  cases o with
  | some r =>
    cases Result.ok_injective run
    exact ⟨ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _⟩
  | none =>
    simp only [lift, bind_ok] at run
    obtain ⟨u, _, run⟩ := bind_eq_ok run
    cases u with
    | Zero =>
      obtain ⟨⟨_, _⟩, ins, run⟩ := bind_eq_ok run
      cases Result.ok_injective run
      exact ⟨ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _⟩
    | Param p =>
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨⟨idx, _⟩, _, run⟩ := bind_eq_ok run
      cases idx with
      | none =>
        obtain ⟨⟨_, _⟩, ins, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        exact ⟨ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _⟩
      | some i =>
        obtain ⟨value, _, run⟩ := bind_eq_ok run
        obtain ⟨⟨_, _⟩, ins, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        exact ⟨ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _⟩
    | Succ a =>
      obtain ⟨⟨⟨a1, replaced⟩, self1, t1⟩, recCall, run⟩ := bind_eq_ok run
      obtain ⟨phys1, pre1, meta1⟩ := ih _ _ _ _ recCall ht
      cases replaced with
      | true =>
        obtain ⟨⟨i1, t2⟩, levelCall, run⟩ := bind_eq_ok run
        obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        obtain ⟨phys2, pre2, meta2, _⟩ := terms_level_meta_frame phys1 levelCall
        exact ⟨phys2, pre1.trans pre2, meta1.trans meta2⟩
      | false =>
        obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        exact ⟨phys1, pre1, meta1⟩
    | Max a b =>
      obtain ⟨⟨⟨a1, ra⟩, self1, t1⟩, callA, run⟩ := bind_eq_ok run
      obtain ⟨phys1, pre1, meta1⟩ := ih _ _ _ _ callA ht
      obtain ⟨⟨⟨b1, rb⟩, self2, t2⟩, callB, run⟩ := bind_eq_ok run
      obtain ⟨phys2, pre2, meta2⟩ := ih _ _ _ _ callB phys1
      cases ra with
      | true =>
        simp only [↓reduceIte] at run
        obtain ⟨⟨i1, self3, t3⟩, maxCall, run⟩ := bind_eq_ok run
        obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        obtain ⟨phys3, pre3, meta3⟩ := levelCopyMaxTerms maxCall phys2
        exact ⟨phys3, pre1.trans (pre2.trans pre3), meta1.trans (meta2.trans meta3)⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        cases rb with
        | true =>
          obtain ⟨⟨i1, self3, t3⟩, maxCall, run⟩ := bind_eq_ok run
          obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
          cases Result.ok_injective run
          obtain ⟨phys3, pre3, meta3⟩ := levelCopyMaxTerms maxCall phys2
          exact ⟨phys3, pre1.trans (pre2.trans pre3), meta1.trans (meta2.trans meta3)⟩
        | false =>
          obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
          cases Result.ok_injective run
          exact ⟨phys2, pre1.trans pre2, meta1.trans meta2⟩
    | IMax a b =>
      obtain ⟨⟨⟨a1, ra⟩, self1, t1⟩, callA, run⟩ := bind_eq_ok run
      obtain ⟨phys1, pre1, meta1⟩ := ih _ _ _ _ callA ht
      obtain ⟨⟨⟨b1, rb⟩, self2, t2⟩, callB, run⟩ := bind_eq_ok run
      obtain ⟨phys2, pre2, meta2⟩ := ih _ _ _ _ callB phys1
      cases ra with
      | true =>
        simp only [↓reduceIte] at run
        obtain ⟨⟨i1, self3, t3⟩, imaxCall, run⟩ := bind_eq_ok run
        obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        obtain ⟨phys3, pre3, meta3⟩ := levelCopyIMaxTerms imaxCall phys2
        exact ⟨phys3, pre1.trans (pre2.trans pre3), meta1.trans (meta2.trans meta3)⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        cases rb with
        | true =>
          obtain ⟨⟨i1, self3, t3⟩, imaxCall, run⟩ := bind_eq_ok run
          obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
          cases Result.ok_injective run
          obtain ⟨phys3, pre3, meta3⟩ := levelCopyIMaxTerms imaxCall phys2
          exact ⟨phys3, pre1.trans (pre2.trans pre3), meta1.trans (meta2.trans meta3)⟩
        | false =>
          obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
          cases Result.ok_injective run
          exact ⟨phys2, pre1.trans pre2, meta1.trans meta2⟩

private theorem copyLevelsGoLoopTerms (e : U32) (cache : CopyGoMemo)
    (c : U32) (empty : Bool) (c1 : U32) (empty1 : Bool)
    (us : smallvec.SmallVec (Array U32 4#usize) U32) :
    ∀ (iter : core.slice.iter.Iter U32) (t : term.Terms) (copy : inductive.LevelCopy)
      (acc : alloc.vec.Vec U32) (out : term.Terms × inductive.LevelCopy × alloc.vec.Vec U32),
      inductive.copy_levels.go_loop iter t e copy cache c empty c1 empty1 us acc = .ok out →
      TermsPhysOK t →
      TermsPhysOK out.1 ∧ TermsPrefix t out.1 ∧ TermsMetaKept t out.1 := by
  partial_induct inductive.copy_levels.go_loop
  intro loop ih iter t copy acc out run ht
  obtain ⟨⟨step, it1⟩, _, run⟩ := bind_eq_ok run
  cases step with
  | none =>
    cases Result.ok_injective run
    exact ⟨ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _⟩
  | some l =>
    obtain ⟨⟨⟨value, changed⟩, copy1, t1⟩, levelCall, run⟩ := bind_eq_ok run
    obtain ⟨phys1, pre1, meta1⟩ := levelCopyLevelTerms _ _ _ _ levelCall ht
    obtain ⟨acc1, push, run⟩ := bind_eq_ok run
    obtain ⟨phys2, pre2, meta2⟩ := ih it1 t1 copy1 acc1 out run phys1
    exact ⟨phys2, pre1.trans pre2, meta1.trans meta2⟩

private theorem hashMapDefaultEntries {V : Type} {memo : std.collections.hash.map.HashMap U32 V
    rustc_hash.FxBuildHasher alloc.alloc.Global}
    (h : std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default U32 V
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = .ok memo) : memo.contents.entries = [] := by
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

private theorem copyLevelsFinishTerms {t' : term.Terms} {e : U32} {n : expr_ast.Node}
    {lc : inductive.LevelCopy} {memo : CopyGoMemo} {out : CopyGoOut}
    (ht' : TermsPhysOK t') (he : e.val < termLen t'.scope) (hmemo : CopyGoMemoOK t' memo)
    (run : (do
      let b ← scope_backend.Storage.same_node t'.scope e n
      if b then
        let (_, updated) ← std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
          rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher memo e e
        Result.ok (e, t', lc, updated)
      else
        let (r, t1) ← term.Terms.node t' n
        let (_, updated) ← std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
          rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher memo e r
        Result.ok (r, t1, lc, updated)) = .ok out) :
    TermsPhysOK out.2.1 ∧ TermsPrefix t' out.2.1 ∧ TermsMetaKept t' out.2.1 ∧
    out.1.val < termLen out.2.1.scope ∧ CopyGoMemoOK out.2.1 out.2.2.2 := by
  obtain ⟨b, _, run⟩ := bind_eq_ok run
  cases b with
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨_, updated⟩, ins, run⟩ := bind_eq_ok run
    have hout : out = (e, t', lc, updated) := (Result.ok_injective run).symm
    subst out
    refine ⟨ht', Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _, he, ?_⟩
    intro k v mem
    rcases Layered.Nbe.Physical.hashmap_insert_mem_u32 ins k v mem with ⟨hk, hv⟩ | old
    · subst hk; subst hv; exact he
    · exact hmemo k v old
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨⟨r, t1⟩, nodeCall, run⟩ := bind_eq_ok run
    obtain ⟨⟨_, updated⟩, ins, run⟩ := bind_eq_ok run
    have hout : out = (r, t1, lc, updated) := (Result.ok_injective run).symm
    subst out
    obtain ⟨phys, pre, mk, bound⟩ := terms_node_terms_meta_frame ht' nodeCall
    have termsLe := termLen_le_of_termsPrefix ht' phys pre
    refine ⟨phys, pre, mk, bound, ?_⟩
    intro k v mem
    rcases Layered.Nbe.Physical.hashmap_insert_mem_u32 ins k v mem with ⟨hk, hv⟩ | old
    · subst hk; subst hv; exact bound
    · exact (hmemo k v old).trans_le termsLe

private theorem copyLevelsGoTerms :
    ∀ (t : term.Terms) (e : U32) (copy : inductive.LevelCopy) (memo : CopyGoMemo) (out : CopyGoOut),
      inductive.copy_levels.go t e copy memo = .ok out → TermsPhysOK t →
      e.val < termLen t.scope → CopyGoMemoOK t memo →
      TermsPhysOK out.2.1 ∧ TermsPrefix t out.2.1 ∧ TermsMetaKept t out.2.1 ∧
      out.1.val < termLen out.2.1.scope ∧ CopyGoMemoOK out.2.1 out.2.2.2 := by
  partial_induct inductive.copy_levels.go
  intro loop ih t e copy memo out run ht he hmemo
  unfold inductive.copy_levels.go at run
  obtain ⟨o, getCall, run⟩ := bind_eq_ok run
  cases o with
  | some r =>
    have hget := Layered.Nbe.Physical.hashmap_get_mem_u32 getCall
    have hout : out = (r, t, copy, memo) := (Result.ok_injective run).symm
    subst out
    exact ⟨ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _, hmemo e r hget, hmemo⟩
  | none =>
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at run
    obtain ⟨view, read, run⟩ := bind_eq_ok run
    obtain ⟨stage, select, run⟩ := bind_eq_ok run
    have shape := view_node_spec read
    cases view with
    | «Sort» level =>
      obtain ⟨⟨⟨l1, changed⟩, copy1, t1⟩, levelCall, select⟩ := bind_eq_ok select
      have hstage : stage = Sum.inl (t1, copy1, memo, expr_ast.Node.Sort l1) :=
        (Result.ok_injective select).symm
      subst stage
      obtain ⟨phys1, pre1, meta1⟩ := levelCopyLevelTerms _ _ _ _ levelCall ht
      have termsLe1 := termLen_le_of_termsPrefix ht phys1 pre1
      have he1 : e.val < termLen t1.scope := he.trans_le termsLe1
      have memo1 : CopyGoMemoOK t1 memo := fun k v h => (hmemo k v h).trans_le termsLe1
      obtain ⟨physF, preF, metaF, boundF, memoF⟩ := copyLevelsFinishTerms (t' := t1) (e := e)
        (n := .Sort l1) (lc := copy1) (memo := memo) (out := out) phys1 he1 memo1 run
      exact ⟨physF, pre1.trans preF, meta1.trans metaF, boundF, memoF⟩
    | Const c empty =>
      obtain ⟨⟨t1, lc, ua⟩, bodyCall, select⟩ := bind_eq_ok select
      cases empty with
      | true =>
        simp only [↓reduceIte] at bodyCall
        obtain ⟨ua1, _, bodyCall⟩ := bind_eq_ok bodyCall
        have heq := Result.ok_injective bodyCall
        obtain ⟨he1, he2⟩ := Prod.mk.inj heq
        obtain ⟨he3, he4⟩ := Prod.mk.inj he2
        have ht1 : t1 = t := he1.symm
        have hlc : lc = copy := he3.symm
        have hua : ua = ua1 := he4.symm
        subst t1
        subst lc
        subst ua
        have hstage : stage = Sum.inl (t, copy, memo, expr_ast.Node.Const c ua1) :=
          (Result.ok_injective select).symm
        subst stage
        simp only at run
        obtain ⟨physF, preF, metaF, boundF, memoF⟩ := copyLevelsFinishTerms (t' := t) (e := e)
          (n := .Const c ua1) (lc := copy) (memo := memo) (out := out) ht he hmemo run
        exact ⟨physF, preF, metaF, boundF, memoF⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at bodyCall
        obtain ⟨us, _, bodyCall⟩ := bind_eq_ok bodyCall
        obtain ⟨i, _, bodyCall⟩ := bind_eq_ok bodyCall
        let acc := alloc.vec.Vec.with_capacity U32 i
        obtain ⟨it, _, bodyCall⟩ := bind_eq_ok bodyCall
        obtain ⟨⟨t2, lc1, args⟩, loopCall, bodyCall⟩ := bind_eq_ok bodyCall
        obtain ⟨ua1, _, bodyCall⟩ := bind_eq_ok bodyCall
        have heq := Result.ok_injective bodyCall
        obtain ⟨he1, he2⟩ := Prod.mk.inj heq
        obtain ⟨he3, he4⟩ := Prod.mk.inj he2
        have ht1 : t1 = t2 := he1.symm
        have hlc : lc = lc1 := he3.symm
        have hua : ua = ua1 := he4.symm
        subst t1
        subst lc
        subst ua
        have hstage : stage = Sum.inl (t2, lc1, memo, expr_ast.Node.Const c ua1) :=
          (Result.ok_injective select).symm
        subst stage
        obtain ⟨phys1, pre1, meta1⟩ := copyLevelsGoLoopTerms e memo c false c false
          us it t copy acc (t2, lc1, args) loopCall ht
        have termsLe := termLen_le_of_termsPrefix ht phys1 pre1
        have he1' : e.val < termLen t2.scope := he.trans_le termsLe
        have memo1 : CopyGoMemoOK t2 memo := fun k v h => (hmemo k v h).trans_le termsLe
        simp only at run
        obtain ⟨physF, preF, metaF, boundF, memoF⟩ := copyLevelsFinishTerms (t' := t2) (e := e)
          (n := .Const c ua1) (lc := lc1) (memo := memo) (out := out) phys1 he1' memo1 run
        exact ⟨physF, pre1.trans preF, meta1.trans metaF, boundF, memoF⟩
    | App a b =>
      obtain ⟨⟨i, t1, copy1, cache1⟩, callA, select⟩ := bind_eq_ok select
      obtain ⟨⟨i1, t2, copy2, cache2⟩, callB, select⟩ := bind_eq_ok select
      have hstage : stage = Sum.inl (t2, copy2, cache2, expr_ast.Node.App i i1) :=
        (Result.ok_injective select).symm
      subst stage
      obtain ⟨aIn, bIn⟩ := children_lt_of_storeOK ht.store shape
      obtain ⟨phys1, pre1, meta1, _, memo1⟩ := ih t a copy memo (i, t1, copy1, cache1) callA ht aIn hmemo
      have termsLe1 := termLen_le_of_termsPrefix ht phys1 pre1
      obtain ⟨phys2, pre2, meta2, _, memo2⟩ :=
        ih t1 b copy1 cache1 (i1, t2, copy2, cache2) callB phys1 (bIn.trans_le termsLe1) memo1
      have termsLe2 := termLen_le_of_termsPrefix phys1 phys2 pre2
      have he2 : e.val < termLen t2.scope := (he.trans_le termsLe1).trans_le termsLe2
      simp only at run
      obtain ⟨physF, preF, metaF, boundF, memoF⟩ := copyLevelsFinishTerms (t' := t2) (e := e)
        (n := .App i i1) (lc := copy2) (memo := cache2) (out := out) phys2 he2 memo2 run
      exact ⟨physF, pre1.trans (pre2.trans preF), meta1.trans (meta2.trans metaF), boundF, memoF⟩
    | Lam a b =>
      obtain ⟨⟨i, t1, copy1, cache1⟩, callA, select⟩ := bind_eq_ok select
      obtain ⟨⟨i1, t2, copy2, cache2⟩, callB, select⟩ := bind_eq_ok select
      have hstage : stage = Sum.inl (t2, copy2, cache2, expr_ast.Node.Lam i i1) :=
        (Result.ok_injective select).symm
      subst stage
      obtain ⟨aIn, bIn⟩ := children_lt_of_storeOK ht.store shape
      obtain ⟨phys1, pre1, meta1, _, memo1⟩ := ih t a copy memo (i, t1, copy1, cache1) callA ht aIn hmemo
      have termsLe1 := termLen_le_of_termsPrefix ht phys1 pre1
      obtain ⟨phys2, pre2, meta2, _, memo2⟩ :=
        ih t1 b copy1 cache1 (i1, t2, copy2, cache2) callB phys1 (bIn.trans_le termsLe1) memo1
      have termsLe2 := termLen_le_of_termsPrefix phys1 phys2 pre2
      have he2 : e.val < termLen t2.scope := (he.trans_le termsLe1).trans_le termsLe2
      simp only at run
      obtain ⟨physF, preF, metaF, boundF, memoF⟩ := copyLevelsFinishTerms (t' := t2) (e := e)
        (n := .Lam i i1) (lc := copy2) (memo := cache2) (out := out) phys2 he2 memo2 run
      exact ⟨physF, pre1.trans (pre2.trans preF), meta1.trans (meta2.trans metaF), boundF, memoF⟩
    | Pi a b =>
      obtain ⟨⟨i, t1, copy1, cache1⟩, callA, select⟩ := bind_eq_ok select
      obtain ⟨⟨i1, t2, copy2, cache2⟩, callB, select⟩ := bind_eq_ok select
      have hstage : stage = Sum.inl (t2, copy2, cache2, expr_ast.Node.Pi i i1) :=
        (Result.ok_injective select).symm
      subst stage
      obtain ⟨aIn, bIn⟩ := children_lt_of_storeOK ht.store shape
      obtain ⟨phys1, pre1, meta1, _, memo1⟩ := ih t a copy memo (i, t1, copy1, cache1) callA ht aIn hmemo
      have termsLe1 := termLen_le_of_termsPrefix ht phys1 pre1
      obtain ⟨phys2, pre2, meta2, _, memo2⟩ :=
        ih t1 b copy1 cache1 (i1, t2, copy2, cache2) callB phys1 (bIn.trans_le termsLe1) memo1
      have termsLe2 := termLen_le_of_termsPrefix phys1 phys2 pre2
      have he2 : e.val < termLen t2.scope := (he.trans_le termsLe1).trans_le termsLe2
      simp only at run
      obtain ⟨physF, preF, metaF, boundF, memoF⟩ := copyLevelsFinishTerms (t' := t2) (e := e)
        (n := .Pi i i1) (lc := copy2) (memo := cache2) (out := out) phys2 he2 memo2 run
      exact ⟨physF, pre1.trans (pre2.trans preF), meta1.trans (meta2.trans metaF), boundF, memoF⟩
    | Let a b c =>
      obtain ⟨⟨i, t1, copy1, cache1⟩, callA, select⟩ := bind_eq_ok select
      obtain ⟨⟨i1, t2, copy2, cache2⟩, callB, select⟩ := bind_eq_ok select
      obtain ⟨⟨i2, t3, copy3, cache3⟩, callC, select⟩ := bind_eq_ok select
      have hstage : stage = Sum.inl (t3, copy3, cache3, expr_ast.Node.Let i i1 i2) :=
        (Result.ok_injective select).symm
      subst stage
      obtain ⟨aIn, bIn, cIn⟩ := children_lt_of_storeOK ht.store shape
      obtain ⟨phys1, pre1, meta1, _, memo1⟩ := ih t a copy memo (i, t1, copy1, cache1) callA ht aIn hmemo
      have termsLe1 := termLen_le_of_termsPrefix ht phys1 pre1
      obtain ⟨phys2, pre2, meta2, _, memo2⟩ :=
        ih t1 b copy1 cache1 (i1, t2, copy2, cache2) callB phys1 (bIn.trans_le termsLe1) memo1
      have termsLe2 := termLen_le_of_termsPrefix phys1 phys2 pre2
      obtain ⟨phys3, pre3, meta3, _, memo3⟩ :=
        ih t2 c copy2 cache2 (i2, t3, copy3, cache3) callC phys2 (cIn.trans_le (termsLe1.trans termsLe2)) memo2
      have termsLe3 := termLen_le_of_termsPrefix phys2 phys3 pre3
      have he3 : e.val < termLen t3.scope := ((he.trans_le termsLe1).trans_le termsLe2).trans_le termsLe3
      simp only at run
      obtain ⟨physF, preF, metaF, boundF, memoF⟩ := copyLevelsFinishTerms (t' := t3) (e := e)
        (n := .Let i i1 i2) (lc := copy3) (memo := cache3) (out := out) phys3 he3 memo3 run
      exact ⟨physF, pre1.trans (pre2.trans (pre3.trans preF)),
        meta1.trans (meta2.trans (meta3.trans metaF)), boundF, memoF⟩
    | Proj owner index a =>
      obtain ⟨⟨i1, t1, copy1, cache1⟩, callA, select⟩ := bind_eq_ok select
      have hstage : stage = Sum.inl (t1, copy1, cache1, expr_ast.Node.Proj owner index i1) :=
        (Result.ok_injective select).symm
      subst stage
      have argIn := children_lt_of_storeOK ht.store shape
      obtain ⟨phys1, pre1, meta1, _, memo1⟩ := ih t a copy memo (i1, t1, copy1, cache1) callA ht argIn hmemo
      have termsLe := termLen_le_of_termsPrefix ht phys1 pre1
      have he1 : e.val < termLen t1.scope := he.trans_le termsLe
      simp only at run
      obtain ⟨physF, preF, metaF, boundF, memoF⟩ := copyLevelsFinishTerms (t' := t1) (e := e)
        (n := .Proj owner index i1) (lc := copy1) (memo := cache1) (out := out) phys1 he1 memo1 run
      exact ⟨physF, pre1.trans preF, meta1.trans metaF, boundF, memoF⟩
    | _ =>
      have hstage : stage = Sum.inr (e, t, copy, memo) := (Result.ok_injective select).symm
      subst stage
      simp only at run
      have hout : out = (e, t, copy, memo) := (Result.ok_injective run).symm
      subst out
      exact ⟨ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _, he, hmemo⟩

private theorem copy_levels_terms_frame {t t' : term.Terms} {e : U32} {ps ls : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (ht : TermsPhysOK t) (he : e.val < termLen t.scope)
    (hcall : inductive.copy_levels t e ps ls = .ok (r, t')) :
    TermsPhysOK t' ∧ TermsPrefix t t' ∧ TermsMetaKept t t' ∧
    ∀ e', r = .Ok e' → e'.val < termLen t'.scope := by
  unfold inductive.copy_levels at hcall
  simp only at hcall
  split at hcall
  · obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    cases Result.ok_injective hcall
    exact ⟨ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _, fun _ impossible => by cases impossible⟩
  · obtain ⟨empty, _, hcall⟩ := bind_eq_ok hcall
    split at hcall
    · cases Result.ok_injective hcall
      exact ⟨ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _, fun e' same => by
        cases same
        exact he⟩
    · obtain ⟨copy, _, hcall⟩ := bind_eq_ok hcall
      obtain ⟨memo, memoCall, hcall⟩ := bind_eq_ok hcall
      obtain ⟨⟨i2, t1, copy1, memo1⟩, goCall, hcall⟩ := bind_eq_ok hcall
      have hmemo0 : CopyGoMemoOK t memo := by
        intro k v mem
        rw [hashMapDefaultEntries memoCall] at mem
        cases mem
      obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective hcall)
      have hr : r = core.result.Result.Ok i2 := h1.symm
      have ht'eq : t' = t1 := h2.symm
      subst r
      subst t'
      obtain ⟨physGo, preGo, metaGo, boundGo, _⟩ := copyLevelsGoTerms t e copy memo
        (i2, t1, copy1, memo1) goCall ht he hmemo0
      exact ⟨physGo, preGo, metaGo, fun v' same => by
        cases same
        exact boundGo⟩

private theorem nestedTermsWF_of_eq_update {nst mid : inductive.Nested} {t : term.Terms}
    (h : NestedTermsWF nst t)
    (eq : mid = { nst with local_names := mid.local_names }) : NestedTermsWF mid t := by
  rw [eq]
  exact ⟨h.locals, h.params, h.levels, h.inds, h.ctors, h.mapping, h.groups, h.replaced⟩

private theorem freshLocalNameSomeErr {nst nst' : inductive.Nested} {len : Usize}
    {e : error_ast.Error error.Diagnostic}
    (hcall : inductive.Nested.fresh_local_name nst len = .ok (.Err e, nst'))
    (hloc : nst.local_names.isSome) :
    nst' = { nst with local_names := nst'.local_names } ∧ nst'.local_names.isSome := by
  unfold inductive.Nested.fresh_local_name core.option.Option.as_mut at hcall
  cases mode : nst.local_names with
  | none => simp [mode] at hloc
  | some next =>
    simp only [mode, bind_ok] at hcall
    let refuse : Result (core.result.Result (Option U32) (error_ast.Error error.Diagnostic) × inductive.Nested) :=
      core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
        (toStr "local template name exhausted") >>= fun e =>
      .ok (.Err e, { nst with local_names := some next })
    let step (i : Usize) : Result
        (core.result.Result (Option U32) (error_ast.Error error.Diagnostic) × inductive.Nested) :=
      if i < len then refuse
      else lift (Std.U32.wrapping_sub next 1#u32) >>= fun next' =>
        .ok (.Ok (some next), { nst with local_names := some next' })
    let nonzeroRun : Result
        (core.result.Result (Option U32) (error_ast.Error error.Diagnostic) × inductive.Nested) :=
      lift (UScalar.cast .Usize next) >>= fun i => step i
    change (if next = 0#u32 then refuse else nonzeroRun) = .ok (.Err e, nst') at hcall
    split at hcall
    · dsimp only [refuse] at hcall
      obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
      cases Result.ok_injective hcall
      exact ⟨rfl, by simp⟩
    · rename_i nonzero
      dsimp only [nonzeroRun] at hcall
      obtain ⟨i, cast, hcall⟩ := bind_eq_ok hcall
      change (if i < len then refuse else
        lift (Std.U32.wrapping_sub next 1#u32) >>= fun next' =>
          Result.ok (.Ok (some next), { nst with local_names := some next' })) = .ok (.Err e, nst') at hcall
      split at hcall
      · dsimp only [refuse] at hcall
        obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
        cases Result.ok_injective hcall
        exact ⟨rfl, by simp⟩
      · obtain ⟨next', dec, hcall⟩ := bind_eq_ok hcall
        cases Result.ok_injective hcall

/-- Name-blind `Nested.add_auxiliary_ctor` frame when `nst.local_names.isSome` (template run):
mints synthetic constructor names via `fresh_local_name`, never touching `s.env`. -/
theorem nested_add_auxiliary_ctor_terms_frame {nst nst' : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {j aux cn : U32} {idx : Usize} {us params : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (ht : TermsPhysOK s.t) (her : EnvRows s.env rows) (heh : EnvHandlesIn s.t rows)
    (hnst : NestedTermsWF nst s.t) (hloc : nst.local_names.isSome)
    (hps : ∀ p ∈ params.val, p.val < termLen s.t.scope)
    (hcall : inductive.Nested.add_auxiliary_ctor nst s j aux idx cn us params = .ok (r, nst', s')) :
    s' = { s with t := s'.t } ∧
    TermsPhysOK s'.t ∧ TermsPrefix s.t s'.t ∧ TermsMetaKept s.t s'.t ∧
    NestedTermsWF nst' s'.t ∧ nst'.local_names.isSome := by
  unfold inductive.Nested.add_auxiliary_ctor at hcall
  obtain ⟨entry, fetched, hcall⟩ := bind_eq_ok hcall
  cases entry with
  | Err err =>
    cases Result.ok_injective hcall
    exact ⟨rfl, ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _, hnst, hloc⟩
  | Ok raw =>
    have hit := (env_get_rows her cn raw).mp fetched
    have rawTyIn : raw.ty.val < termLen s.t.scope := (heh cn raw hit).1
    obtain ⟨cd, cloned, hcall⟩ := bind_eq_ok hcall
    have cdEq := decl_clone_eq cloned
    subst cd
    iterate 2 obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨⟨answer, mid⟩, fresh, hcall⟩ := bind_eq_ok hcall
    cases mode : nst.local_names with
    | none => simp [mode] at hloc
    | some next =>
      cases answer with
      | Err err =>
        obtain ⟨midShape, midLoc⟩ := freshLocalNameSomeErr fresh hloc
        simp only at hcall
        obtain ⟨hr0, hrest⟩ := Prod.mk.inj (Result.ok_injective hcall)
        obtain ⟨hn0, hs0⟩ := Prod.mk.inj hrest
        have hr : r = core.result.Result.Err err := hr0.symm
        have hnstEq : nst' = mid := hn0.symm
        have hsEq : s' = s := hs0.symm
        subst r
        subst nst'
        subst s'
        have wfMid : NestedTermsWF mid s.t := nestedTermsWF_of_eq_update hnst midShape
        exact ⟨rfl, ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _, wfMid, midLoc⟩
      | Ok res =>
        obtain ⟨midShape, _, hres⟩ := nested_fresh_local_name_spec fresh
        obtain ⟨resEq, nonzero, bound, next', midLoc, decVal⟩ := hres next mode
        subst res
        have midSome : mid.local_names.isSome := by rw [midLoc]; rfl
        have wfMid0 : NestedTermsWF mid s.t := nestedTermsWF_of_eq_update hnst midShape
        simp only at hcall
        obtain ⟨sval, sCall, hcall⟩ := bind_eq_ok hcall
        change Result.ok (Sum.inl (mid, s.env, next)) = Result.ok sval at sCall
        have hsval : sval = Sum.inl (mid, s.env, next) := (Result.ok_injective sCall).symm
        subst sval
        simp only at hcall
        obtain ⟨⟨r2, t1⟩, copyCall, hcall⟩ := bind_eq_ok hcall
        obtain ⟨phys1, pre1, meta1, r2Bound⟩ :=
          copy_levels_terms_frame ht rawTyIn copyCall
        have termsLe1 := termLen_le_of_termsPrefix ht phys1 pre1
        cases r2 with
        | Err err =>
          obtain ⟨_, hrest⟩ := Prod.mk.inj (Result.ok_injective hcall)
          obtain ⟨hn0, hs0⟩ := Prod.mk.inj hrest
          have hnstEq : nst' = mid := hn0.symm
          have hsEq : s' = { s with t := t1, env := s.env } := by
            simpa only using hs0.symm
          subst nst'
          have wfMid : NestedTermsWF mid ({ s with t := t1, env := s.env } : parse.Input).t := by
            have := nestedTermsWF_grow wfMid0 ht phys1 pre1
            simpa using this
          subst s'
          exact ⟨rfl, phys1, pre1, meta1, wfMid, midSome⟩
        | Ok val2 =>
          have val2In : val2.val < termLen t1.scope := r2Bound val2 rfl
          have paramsIn : ∀ p ∈ params.val, p.val < termLen t1.scope :=
            fun p hp => (hps p hp).trans_le termsLe1
          obtain ⟨⟨r3, input1⟩, instCall, hcall⟩ := bind_eq_ok hcall
          obtain ⟨instShape, phys2, pre2, meta2, r3Bound⟩ :=
            nested_instantiate_params_frame (s := { s with t := t1 }) phys1 val2In paramsIn instCall
          have wf1 : NestedTermsWF mid ({ s with t := t1 } : parse.Input).t :=
            nestedTermsWF_grow wfMid0 ht phys1 pre1
          have wfInst : NestedTermsWF mid input1.t := nestedTermsWF_grow wf1 phys1 phys2 pre2
          have shape1 : input1 = { s with t := input1.t } := by
            rw [instShape]
          cases r3 with
          | Err err =>
            obtain ⟨_, hrest⟩ := Prod.mk.inj (Result.ok_injective hcall)
            obtain ⟨hn0, hs0⟩ := Prod.mk.inj hrest
            have hnstEq : nst' = mid := hn0.symm
            have hsEq : s' = input1 := hs0.symm
            subst nst'
            subst s'
            exact ⟨shape1, phys2, pre1.trans pre2, meta1.trans meta2, wfInst, midSome⟩
          | Ok val3 =>
            have val3In : val3.val < termLen input1.t.scope := r3Bound val3 rfl
            obtain ⟨⟨cty, input2⟩, bindCall, hcall⟩ := bind_eq_ok hcall
            obtain ⟨bindShape, phys3, pre3, meta3, ctyBound⟩ :=
              nested_bind_terms_frame phys2 wfInst val3In bindCall
            obtain ⟨arity, _, hcall⟩ := bind_eq_ok hcall
            split at hcall
            · obtain ⟨e1, _, hcall⟩ := bind_eq_ok hcall
              obtain ⟨_, hrest⟩ := Prod.mk.inj (Result.ok_injective hcall)
              obtain ⟨hn0, hs0⟩ := Prod.mk.inj hrest
              have hnstEq : nst' = mid := hn0.symm
              have hsEq : s' = input2 := hs0.symm
              subst nst'
              subst s'
              have wf3 : NestedTermsWF mid input2.t :=
                nestedTermsWF_grow wfInst phys2 phys3 pre3
              have shape2 : input2 = { s with t := input2.t } := by
                rw [bindShape, shape1]
              exact ⟨shape2, phys3, pre1.trans (pre2.trans pre3),
                meta1.trans (meta2.trans meta3), wf3, midSome⟩
            · obtain ⟨psCloned, cloneCall, hcall⟩ := bind_eq_ok hcall
              rw [Layered.Check.vec_clone_ok (fun _ => rfl)] at cloneCall
              cases Result.ok_injective cloneCall
              obtain ⟨fields, _, hcall⟩ := bind_eq_ok hcall
              obtain ⟨ctorsPush, pushCtor, hcall⟩ := bind_eq_ok hcall
              obtain ⟨mapPush, pushMap, hcall⟩ := bind_eq_ok hcall
              obtain ⟨_, hrest⟩ := Prod.mk.inj (Result.ok_injective hcall)
              obtain ⟨hn0, hs0⟩ := Prod.mk.inj hrest
              have hnstEq : nst' = { mid with ctors := ctorsPush, ctor_mapping := mapPush } := hn0.symm
              have hsEq : s' = input2 := hs0.symm
              subst nst'
              subst s'
              have wf3 : NestedTermsWF mid input2.t := nestedTermsWF_grow wfInst phys2 phys3 pre3
              have shape2 : input2 = { s with t := input2.t } := by
                rw [bindShape, shape1]
              refine ⟨shape2, phys3, pre1.trans (pre2.trans pre3),
                meta1.trans (meta2.trans meta3), ?_, ?_⟩
              · refine { wf3 with ctors := ?_ }
                intro c hc
                rw [Layered.Nbe.vec_push pushCtor, List.mem_append, List.mem_singleton] at hc
                rcases hc with old | rfl
                · exact wf3.ctors c old
                · exact ⟨ctyBound, trivial⟩
              · simpa using midSome

private theorem input_shape_step {s a b : parse.Input}
    (ha : a = { s with t := a.t }) (hb : b = { a with t := b.t }) :
    b = { s with t := b.t } := by
  rw [hb, ha]

private theorem input_shape_update {s a : parse.Input} {t : term.Terms}
    (ha : a = { s with t := a.t }) :
    ({ a with t := t } : parse.Input) = { s with t := t } := by
  rw [ha]

private theorem auxiliaryNameTermsFrame {nst nst' : inductive.Nested} {s s' : parse.Input}
    {j : U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (ht : TermsPhysOK s.t) (hnst : NestedTermsWF nst s.t) (hloc : nst.local_names.isSome)
    (hcall : inductive.Nested.auxiliary_name nst s j = .ok (r, nst', s')) :
    s' = { s with t := s'.t } ∧ TermsPhysOK s'.t ∧ TermsPrefix s.t s'.t ∧
    TermsMetaKept s.t s'.t ∧ NestedTermsWF nst' s'.t ∧ nst'.local_names.isSome := by
  unfold inductive.Nested.auxiliary_name at hcall
  iterate 2 obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨answer, mid⟩, fresh, hcall⟩ := bind_eq_ok hcall
  cases mode : nst.local_names with
  | none => simp [mode] at hloc
  | some next =>
    cases answer with
    | Err err =>
      obtain ⟨midShape, midLoc⟩ := freshLocalNameSomeErr fresh hloc
      obtain ⟨_, hrest⟩ := Prod.mk.inj (Result.ok_injective hcall)
      obtain ⟨hn0, hs0⟩ := Prod.mk.inj hrest
      have hnstEq : nst' = mid := hn0.symm
      have hsEq : s' = s := hs0.symm
      subst nst'
      subst s'
      have wfMid := nestedTermsWF_of_eq_update hnst midShape
      exact ⟨rfl, ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _, wfMid, midLoc⟩
    | Ok res =>
      obtain ⟨midShape, _, hres⟩ := nested_fresh_local_name_spec fresh
      obtain ⟨resEq, nonzero, bound, next', midLoc, decVal⟩ := hres next mode
      subst res
      have midSome : mid.local_names.isSome := by rw [midLoc]; rfl
      have wfMid0 := nestedTermsWF_of_eq_update hnst midShape
      change Result.ok (core.result.Result.Ok next, mid, s) = Result.ok (r, nst', s') at hcall
      obtain ⟨_, hrest⟩ := Prod.mk.inj (Result.ok_injective hcall)
      obtain ⟨hn0, hs0⟩ := Prod.mk.inj hrest
      have hnstEq : nst' = mid := hn0.symm
      have hsEq : s' = s := hs0.symm
      subst nst'
      subst s'
      exact ⟨rfl, ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _, wfMid0, midSome⟩

private theorem addAuxiliaryLoopTermsFrame
    (us params : Slice U32) (j aux : U32) (rows : U32 → Option env.Decl) :
    ∀ (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32))
      (self : inductive.Nested) (input : parse.Input) (auxctors : alloc.vec.Vec U32)
      (out : Sum (inductive.Nested × parse.Input × alloc.vec.Vec U32)
        (core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input)),
      inductive.Nested.add_auxiliary_loop us params it self input j aux auxctors = .ok out →
      TermsPhysOK input.t → EnvRows input.env rows → EnvHandlesIn input.t rows →
      NestedTermsWF self input.t → self.local_names.isSome →
      (∀ p ∈ params.val, p.val < termLen input.t.scope) →
      match out with
      | Sum.inl success =>
        success.2.1 = { input with t := success.2.1.t } ∧ TermsPhysOK success.2.1.t ∧
        TermsPrefix input.t success.2.1.t ∧ TermsMetaKept input.t success.2.1.t ∧
        NestedTermsWF success.1 success.2.1.t ∧ success.1.local_names.isSome
      | Sum.inr failure =>
        failure.2.2 = { input with t := failure.2.2.t } ∧ TermsPhysOK failure.2.2.t ∧
        TermsPrefix input.t failure.2.2.t ∧ TermsMetaKept input.t failure.2.2.t ∧
        NestedTermsWF failure.2.1 failure.2.2.t ∧ failure.2.1.local_names.isSome := by
  partial_induct inductive.Nested.add_auxiliary_loop
  intro loop ih it self input auxctors out run ht her heh wf hloc hps
  obtain ⟨⟨step, it1⟩, _, run⟩ := bind_eq_ok run
  cases step with
  | none =>
    cases Result.ok_injective run
    exact ⟨rfl, ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _, wf, hloc⟩
  | some p =>
    obtain ⟨idx, cn⟩ := p
    obtain ⟨⟨verdict, mid, sin⟩, ctorRun, run⟩ := bind_eq_ok run
    obtain ⟨shapeC, physC, preC, metaC, wfC, locC⟩ :=
      nested_add_auxiliary_ctor_terms_frame ht her heh wf hloc hps ctorRun
    cases verdict with
    | Err err =>
      cases Result.ok_injective run
      exact ⟨shapeC, physC, preC, metaC, wfC, locC⟩
    | Ok slot =>
      obtain ⟨auxctors1, push, run⟩ := bind_eq_ok run
      have termsLe := termLen_le_of_termsPrefix ht physC preC
      have herC : EnvRows sin.env rows := by rw [shapeC]; exact her
      have hehC : EnvHandlesIn sin.t rows :=
        envHandlesIn_mono_terms ht.store.terms.store physC.store.terms.store
          ht.levels.mem physC.levels.mem heh preC
      cases out with
      | inl success =>
        obtain ⟨shR, pR, prR, mR, wfR, lR⟩ := ih it1 mid sin auxctors1 (Sum.inl success) run physC herC hehC
          wfC locC (fun p hp => (hps p hp).trans_le termsLe)
        exact ⟨by rw [shR, shapeC], pR, preC.trans prR, metaC.trans mR, wfR, lR⟩
      | inr failure =>
        obtain ⟨shR, pR, prR, mR, wfR, lR⟩ := ih it1 mid sin auxctors1 (Sum.inr failure) run physC herC hehC
          wfC locC (fun p hp => (hps p hp).trans_le termsLe)
        exact ⟨by rw [shR, shapeC], pR, preC.trans prR, metaC.trans mR, wfR, lR⟩

/-- Name-blind `Nested.add_auxiliary` frame when `nst.local_names.isSome` (template run):
never touches `s.env` and preserves `TermsPhysOK`, `TermsPrefix`, `TermsMetaKept`, and `NestedTermsWF`. -/
theorem nested_add_auxiliary_terms_frame {nst nst' : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {j : U32} {us params : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (ht : TermsPhysOK s.t) (her : EnvRows s.env rows) (heh : EnvHandlesIn s.t rows)
    (hnst : NestedTermsWF nst s.t) (hloc : nst.local_names.isSome)
    (hps : ∀ p ∈ params.val, p.val < termLen s.t.scope)
    (hcall : inductive.Nested.add_auxiliary nst s j us params = .ok (r, nst', s')) :
    s' = { s with t := s'.t } ∧
    TermsPhysOK s'.t ∧ TermsPrefix s.t s'.t ∧ TermsMetaKept s.t s'.t ∧
    NestedTermsWF nst' s'.t ∧ nst'.local_names.isSome := by
  unfold inductive.Nested.add_auxiliary at hcall
  obtain ⟨entry, fetched, hcall⟩ := bind_eq_ok hcall
  cases entry with
  | Err err =>
    cases Result.ok_injective hcall
    exact ⟨rfl, ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _, hnst, hloc⟩
  | Ok raw =>
    have hit := (env_get_rows her j raw).mp fetched
    have rawTyIn : raw.ty.val < termLen s.t.scope := (heh j raw hit).1
    obtain ⟨jd, cloned, hcall⟩ := bind_eq_ok hcall
    have jdEq := decl_clone_eq cloned
    subst jd
    cases kind : raw.kind <;> rw [kind] at hcall
    all_goals try
      (obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
       cases Result.ok_injective hcall
       exact ⟨rfl, ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _, hnst, hloc⟩)
    · obtain ⟨⟨r1, self1, input1⟩, nameCall, hcall⟩ := bind_eq_ok hcall
      obtain ⟨shapeName, physN, preN, metaN, wf1, loc1⟩ :=
        auxiliaryNameTermsFrame ht hnst hloc nameCall
      have termsLeN := termLen_le_of_termsPrefix ht physN preN
      cases r1 with
      | Err err =>
        obtain ⟨_, hrest⟩ := Prod.mk.inj (Result.ok_injective hcall)
        obtain ⟨hn0, hs0⟩ := Prod.mk.inj hrest
        have hnstEq : nst' = self1 := hn0.symm
        have hsEq : s' = input1 := hs0.symm
        subst nst'
        subst s'
        exact ⟨shapeName, physN, preN, metaN, wf1, loc1⟩
      | Ok val1 =>
        obtain ⟨⟨jf, tC⟩, constCall, hcall⟩ := bind_eq_ok hcall
        obtain ⟨physC, preC, metaC, jfBound⟩ := terms_constant_terms_frame physN constCall
        obtain ⟨⟨nested, t1⟩, appsCall, hcall⟩ := bind_eq_ok hcall
        obtain ⟨physA, preA, metaA, nestedBound⟩ := terms_apps_terms_frame physC appsCall
        have nestedIn : nested.val < termLen t1.scope := nestedBound jfBound
        obtain ⟨mappingPush, pushMap, hcall⟩ := bind_eq_ok hcall
        have preCA := preC.trans preA
        have preToT1 := preN.trans preCA
        have termsLeT1 := termLen_le_of_termsPrefix ht physA preToT1
        have wf1t1 : NestedTermsWF self1 t1 := nestedTermsWF_grow wf1 physN physA preCA
        let selfM : inductive.Nested := { self1 with mapping := mappingPush }
        have wfM : NestedTermsWF selfM t1 := by
          refine { wf1t1 with mapping := ?_, groups := ?_ }
          · intro p hp
            rw [Layered.Nbe.vec_push pushMap, List.mem_append, List.mem_singleton] at hp
            rcases hp with old | rfl
            · exact wf1t1.mapping p old
            · exact nestedIn
          · intro g hg
            have hLen : self1.mapping.val.length ≤ mappingPush.val.length := by
              rw [Layered.Nbe.vec_push pushMap, List.length_append, List.length_singleton]
              exact Nat.le_succ _
            exact (wf1t1.groups g hg).trans hLen
        obtain ⟨⟨r2, t2⟩, copyCall, hcall⟩ := bind_eq_ok hcall
        have tyIn1 : raw.ty.val < termLen t1.scope := rawTyIn.trans_le termsLeT1
        obtain ⟨phys2, pre2, meta2, r2Bound⟩ := copy_levels_terms_frame physA tyIn1 copyCall
        have preToT2 := preToT1.trans pre2
        have metaToT2 := metaN.trans (metaC.trans (metaA.trans meta2))
        have termsLeT2 := termLen_le_of_termsPrefix ht phys2 preToT2
        cases r2 with
        | Err err =>
          obtain ⟨_, hrest⟩ := Prod.mk.inj (Result.ok_injective hcall)
          obtain ⟨hn0, hs0⟩ := Prod.mk.inj hrest
          have hnstEq : nst' = selfM := hn0.symm
          have hsEq : s' = { input1 with t := t2 } := hs0.symm
          subst nst'
          have wfM2 : NestedTermsWF selfM ({ input1 with t := t2 } : parse.Input).t :=
            nestedTermsWF_grow wfM physA phys2 pre2
          have shape : ({ input1 with t := t2 } : parse.Input) = { s with t := t2 } :=
            input_shape_update (t := t2) shapeName
          subst s'
          exact ⟨shape, phys2, preToT2, metaToT2, wfM2, loc1⟩
        | Ok val2 =>
          have val2In : val2.val < termLen t2.scope := r2Bound val2 rfl
          have paramsIn : ∀ p ∈ params.val, p.val < termLen t2.scope :=
            fun p hp => (hps p hp).trans_le termsLeT2
          obtain ⟨⟨r3, input2⟩, instCall, hcall⟩ := bind_eq_ok hcall
          have shapeT2 : ({ input1 with t := t2 } : parse.Input) = { s with t := t2 } :=
            input_shape_update (t := t2) shapeName
          obtain ⟨instShape, phys3, pre3, meta3, r3Bound⟩ :=
            nested_instantiate_params_frame (s := { input1 with t := t2 }) phys2 val2In paramsIn instCall
          have shapeInput2 : input2 = { s with t := input2.t } :=
            input_shape_step shapeT2 instShape
          have preToInput2 := preToT2.trans pre3
          have metaToInput2 := metaToT2.trans meta3
          have wfM2 : NestedTermsWF selfM ({ input1 with t := t2 } : parse.Input).t :=
            nestedTermsWF_grow wfM physA phys2 pre2
          have wfInst : NestedTermsWF selfM input2.t := nestedTermsWF_grow wfM2 phys2 phys3 pre3
          cases r3 with
          | Err err =>
            obtain ⟨_, hrest⟩ := Prod.mk.inj (Result.ok_injective hcall)
            obtain ⟨hn0, hs0⟩ := Prod.mk.inj hrest
            have hnstEq : nst' = selfM := hn0.symm
            have hsEq : s' = input2 := hs0.symm
            subst nst'
            subst s'
            exact ⟨shapeInput2, phys3, preToInput2, metaToInput2, wfInst, loc1⟩
          | Ok val3 =>
            have val3In : val3.val < termLen input2.t.scope := r3Bound val3 rfl
            obtain ⟨⟨ty, input3⟩, bindCall, hcall⟩ := bind_eq_ok hcall
            obtain ⟨bindShape, phys4, pre4, meta4, tyBound⟩ :=
              nested_bind_terms_frame phys3 wfInst val3In bindCall
            have shapeInput3 : input3 = { s with t := input3.t } :=
              input_shape_step shapeInput2 bindShape
            have preToInput3 := preToInput2.trans pre4
            have metaToInput3 := metaToInput2.trans meta4
            have wf3 : NestedTermsWF selfM input3.t := nestedTermsWF_grow wfInst phys3 phys4 pre4
            have termsLeInput3 := termLen_le_of_termsPrefix ht phys4 preToInput3
            have her3 : EnvRows input3.env rows := by rw [shapeInput3]; exact her
            have heh3 : EnvHandlesIn input3.t rows :=
              envHandlesIn_mono_terms ht.store.terms.store phys4.store.terms.store
                ht.levels.mem phys4.levels.mem heh preToInput3
            have hps3 : ∀ p ∈ params.val, p.val < termLen input3.t.scope :=
              fun p hp => (hps p hp).trans_le termsLeInput3
            obtain ⟨iterSlice, _, hcall⟩ := bind_eq_ok hcall
            obtain ⟨iterEnum, _, hcall⟩ := bind_eq_ok hcall
            obtain ⟨s2, loopCall, hcall⟩ := bind_eq_ok hcall
            have loopFacts := addAuxiliaryLoopTermsFrame us params j val1 rows iterEnum selfM input3
              (alloc.vec.Vec.new U32) s2 loopCall phys4 her3 heh3 wf3 (by simpa using loc1) hps3
            cases s2 with
            | inr failure =>
              simp only at hcall
              obtain ⟨shL, physL, preL, metaL, wfL, locL⟩ := loopFacts
              obtain ⟨_, hrest⟩ := Prod.mk.inj (Result.ok_injective hcall)
              obtain ⟨hn0, hs0⟩ := Prod.mk.inj hrest
              have hnstEq : nst' = failure.2.1 := hn0.symm
              have hsEq : s' = failure.2.2 := hs0.symm
              subst nst'
              subst s'
              have shapeF := input_shape_step shapeInput3 shL
              exact ⟨shapeF, physL, preToInput3.trans preL, metaToInput3.trans metaL, wfL, locL⟩
            | inl success =>
              obtain ⟨shL, physL, preL, metaL, wfL, locL⟩ := loopFacts
              have termsLeL := termLen_le_of_termsPrefix phys4 physL preL
              have tyInL : ty.val < termLen success.2.1.t.scope := by
                have h := tyBound.trans_le termsLeL
                simpa using h
              obtain ⟨indNamesPush, pushNames, hcall⟩ := bind_eq_ok hcall
              obtain ⟨psCloned, cloneCall, hcall⟩ := bind_eq_ok hcall
              rw [Layered.Check.vec_clone_ok (fun _ => rfl)] at cloneCall
              cases Result.ok_injective cloneCall
              obtain ⟨indsPush, pushInd, hcall⟩ := bind_eq_ok hcall
              obtain ⟨_, hrest⟩ := Prod.mk.inj (Result.ok_injective hcall)
              obtain ⟨hn0, hs0⟩ := Prod.mk.inj hrest
              have hnstEq : nst' = { success.1 with inds := indsPush, ind_names := indNamesPush } := hn0.symm
              have hsEq : s' = success.2.1 := hs0.symm
              subst nst'
              subst s'
              have wfFinal : NestedTermsWF
                  { success.1 with inds := indsPush, ind_names := indNamesPush } success.2.1.t := by
                refine { wfL with inds := ?_ }
                intro ind hind
                rw [Layered.Nbe.vec_push pushInd, List.mem_append, List.mem_singleton] at hind
                rcases hind with old | rfl
                · exact wfL.inds ind old
                · exact ⟨tyInL, trivial⟩
              have shapeF := input_shape_step shapeInput3 shL
              refine ⟨shapeF, physL, preToInput3.trans preL, metaToInput3.trans metaL, wfFinal, ?_⟩
              simpa using locL

open Leap.Refinement.Models (hashMap_get_spec hashMap_insert_spec eqSpec_u32)

private theorem finiteLookupMem {V : Type} {m : KernelModel.FiniteMap U32 V} {k : U32} {v : V}
    (h : m.lookup k = some v) : (k, v) ∈ m.entries := by
  unfold KernelModel.FiniteMap.lookup at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have hk := List.find?_some hp
  have hm := List.mem_of_find?_eq_some hp
  simp only [decide_eq_true_eq] at hk
  obtain ⟨pk, pv⟩ := p
  simp only at hk
  subst hk
  exact hm

private theorem finiteLookupSome {V : Type} (m : KernelModel.FiniteMap U32 V) (k : U32) (v : V) :
    m.lookup k = some v ↔ (k, v) ∈ m.entries := by
  refine ⟨finiteLookupMem, fun h => ?_⟩
  cases hl : m.lookup k with
  | none =>
    unfold KernelModel.FiniteMap.lookup at hl
    rw [Option.map_eq_none_iff, List.find?_eq_none] at hl
    have := hl (k, v) h
    simp at this
  | some v' =>
    have hm := finiteLookupMem hl
    have := List.inj_on_of_nodup_map m.unique hm h rfl
    simp only [Prod.mk.injEq, true_and] at this
    rw [this]

private abbrev ReplaceResultTerms :=
  core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input

private abbrev ReplaceTermsPost (s : parse.Input) (out : ReplaceResultTerms) : Prop :=
  out.2.2 = { s with t := out.2.2.t } ∧
  TermsPhysOK out.2.2.t ∧ TermsPrefix s.t out.2.2.t ∧ TermsMetaKept s.t out.2.2.t ∧
  NestedTermsWF out.2.1 out.2.2.t ∧ out.2.1.local_names.isSome ∧
  ∀ value, out.1 = .Ok value → value.val < termLen out.2.2.t.scope

private abbrev NestedReplaceTermsNeutral
    (replace : inductive.Nested → parse.Input → U32 → Result ReplaceResultTerms) : Prop :=
  ∀ (nst : inductive.Nested) (s : parse.Input) (e : U32) (out : ReplaceResultTerms)
    (rows : U32 → Option env.Decl),
    replace nst s e = .ok out →
    EnvRows s.env rows → EnvHandlesIn s.t rows → TermsPhysOK s.t →
    NestedTermsWF nst s.t → nst.local_names.isSome →
    e.val < termLen s.t.scope → ReplaceTermsPost s out

private theorem nestedTermsWF_with_memo {nst : inductive.Nested} {t : term.Terms}
    {memo : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {e value : U32} {old : Option U32}
    (wf : NestedTermsWF nst t) (he : e.val < termLen t.scope)
    (hv : value.val < termLen t.scope)
    (insert : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher nst.replaced e value = .ok (old, memo)) :
    NestedTermsWF { nst with replaced := memo } t := by
  obtain ⟨_, same, different⟩ := hashMap_insert_spec _ _ _ eqSpec_u32 _ _ _ _ _ insert
  refine { wf with replaced := ?_ }
  intro p mem
  obtain ⟨key, result⟩ := p
  have lookup := (finiteLookupSome _ _ _).mpr mem
  by_cases eq : key = e
  · subst key
    cases Option.some.inj (same.symm.trans lookup)
    exact ⟨he, hv⟩
  · rw [different _ eq] at lookup
    exact wf.replaced _ (finiteLookupMem lookup)

private theorem replaceTermsCacheStep
    {uncached : inductive.Nested → parse.Input → U32 → Result ReplaceResultTerms}
    (postUncached : NestedReplaceTermsNeutral uncached)
    (nst : inductive.Nested) (s : parse.Input) (e : U32) (out : ReplaceResultTerms)
    (rows : U32 → Option env.Decl)
    (run : (do
      let hit ← std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
        (core.borrow.Borrow.Blanket Std.U32) U32.Insts.CoreHashHash core.cmp.EqU32 nst.replaced e
      match hit with
      | none =>
        let (r, updated, mid) ← uncached nst s e
        match r with
        | .Ok value =>
          let (_, memo) ← std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
            rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher updated.replaced e value
          Result.ok (r, { updated with replaced := memo }, mid)
        | .Err _ => Result.ok (r, updated, mid)
      | some value => Result.ok (.Ok value, nst, s)) = .ok out)
    (her : EnvRows s.env rows) (heh : EnvHandlesIn s.t rows)
    (ht : TermsPhysOK s.t) (hwf : NestedTermsWF nst s.t) (hloc : nst.local_names.isSome)
    (bound : e.val < termLen s.t.scope) :
    ReplaceTermsPost s out := by
  obtain ⟨hit, read, run⟩ := bind_eq_ok run
  erw [hashMap_get_spec _ _ _ eqSpec_u32] at read
  cases hit with
  | none =>
    obtain ⟨⟨answer, updated, mid⟩, replaced, run⟩ := bind_eq_ok run
    obtain ⟨shape, phys, pre, mkeep, wf, loc, valueBound⟩ :=
      postUncached nst s e (answer, updated, mid) rows replaced her heh ht hwf hloc bound
    cases answer with
    | Err _ =>
      cases Result.ok_injective run
      exact ⟨shape, phys, pre, mkeep, wf, loc, valueBound⟩
    | Ok value =>
      obtain ⟨⟨_, memo⟩, insert, run⟩ := bind_eq_ok run
      cases Result.ok_injective run
      have len := termLen_le_of_termsPrefix ht phys pre
      have wfMemo := nestedTermsWF_with_memo wf (bound.trans_le len) (valueBound value rfl) insert
      exact ⟨shape, phys, pre, mkeep, wfMemo, loc, valueBound⟩
  | some value =>
    cases Result.ok_injective run
    have readMem := finiteLookupMem (Result.ok_injective read)
    exact ⟨rfl, ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _, hwf, hloc,
      fun v same => by
        cases same
        exact (hwf.replaced _ readMem).2⟩

private theorem replaceTermsBinary
    {replace : inductive.Nested → parse.Input → U32 → Result ReplaceResultTerms}
    (neutral : NestedReplaceTermsNeutral replace)
    (mk : U32 → U32 → expr_ast.Node)
    (nst : inductive.Nested) (s : parse.Input) (a b : U32) (out : ReplaceResultTerms)
    (rows : U32 → Option env.Decl)
    (run : (do
      let (r, updated, mid) ← replace nst s a
      match r with
      | .Ok av =>
        let (r, updated, mid) ← replace updated mid b
        match r with
        | .Ok bv =>
          let (value, t) ← term.Terms.node mid.t (mk av bv)
          Result.ok (core.result.Result.Ok value, updated, { mid with t })
        | .Err _ => Result.ok (r, updated, mid)
      | .Err _ => Result.ok (r, updated, mid)) = .ok out)
    (her : EnvRows s.env rows) (heh : EnvHandlesIn s.t rows)
    (ht : TermsPhysOK s.t) (hwf : NestedTermsWF nst s.t) (hloc : nst.local_names.isSome)
    (aBound : a.val < termLen s.t.scope) (bBound : b.val < termLen s.t.scope) :
    ReplaceTermsPost s out := by
  obtain ⟨⟨answer, midState, mid⟩, left, run⟩ := bind_eq_ok run
  obtain ⟨shape1, phys1, pre1, meta1, wf1, loc1, val1Bound⟩ :=
    neutral nst s a (answer, midState, mid) rows left her heh ht hwf hloc aBound
  have shape1m : mid = { s with t := mid.t } := shape1
  cases answer with
  | Err _ =>
    have e1 := Result.ok_injective run
    subst out
    exact ⟨shape1m, phys1, pre1, meta1, wf1, loc1, val1Bound⟩
  | Ok av =>
    have lenMid := termLen_le_of_termsPrefix ht phys1 pre1
    have herMid : EnvRows mid.env rows := by rw [shape1m]; exact her
    have hehMid : EnvHandlesIn mid.t rows :=
      envHandlesIn_mono_terms ht.store.terms.store phys1.store.terms.store
        ht.levels.mem phys1.levels.mem heh pre1
    obtain ⟨⟨answer, state, before⟩, right, run⟩ := bind_eq_ok run
    obtain ⟨shape2, phys2, pre2, meta2, wf2, loc2, val2Bound⟩ :=
      neutral midState mid b (answer, state, before) rows right herMid hehMid phys1 wf1 loc1
        (bBound.trans_le lenMid)
    have shape2b : before = { mid with t := before.t } := shape2
    have shapeBefore := input_shape_step shape1m shape2b
    have preBefore := pre1.trans pre2
    have metaBefore := meta1.trans meta2
    cases answer with
    | Err _ =>
      have e1 := Result.ok_injective run
      subst out
      exact ⟨shapeBefore, phys2, preBefore, metaBefore, wf2, loc2, val2Bound⟩
    | Ok bv =>
      obtain ⟨⟨value, t⟩, build, run⟩ := bind_eq_ok run
      have e1 := Result.ok_injective run
      subst out
      obtain ⟨phys3, pre3, meta3, valueBound⟩ := terms_node_terms_meta_frame phys2 build
      have shapeNode := input_shape_update (t := t) shapeBefore
      have wf3 := nestedTermsWF_grow wf2 phys2 phys3 pre3
      exact ⟨shapeNode, phys3, preBefore.trans pre3, metaBefore.trans meta3, wf3, loc2,
        fun x same => by cases same; exact valueBound⟩

private theorem replaceTermsNoncontainer
    {replace : inductive.Nested → parse.Input → U32 → Result ReplaceResultTerms}
    (neutral : NestedReplaceTermsNeutral replace)
    (nst : inductive.Nested) (input : parse.Input) (e : U32) (out : ReplaceResultTerms)
    (rows : U32 → Option env.Decl)
    (run : (do
    let s1 ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref input.t
    let nv ← scope_backend.Storage.view_node s1 e
    match nv with
    | scope_backend.NodeView.App a b =>
      let (r, self1, input1) ← replace nst input a
      match r with
      | core.result.Result.Ok val =>
        let (r1, self2, input2) ← replace self1 input1 b
        match r1 with
        | core.result.Result.Ok val1 =>
          let (i, t) ← term.Terms.node input2.t (expr_ast.Node.App val val1)
          Result.ok (core.result.Result.Ok i, self2, { input2 with t })
        | core.result.Result.Err _ => Result.ok (r1, self2, input2)
      | core.result.Result.Err _ => Result.ok (r, self1, input1)
    | scope_backend.NodeView.Lam a b =>
      let (r, self1, input1) ← replace nst input a
      match r with
      | core.result.Result.Ok val =>
        let (r1, self2, input2) ← replace self1 input1 b
        match r1 with
        | core.result.Result.Ok val1 =>
          let (i, t) ← term.Terms.node input2.t (expr_ast.Node.Lam val val1)
          Result.ok (core.result.Result.Ok i, self2, { input2 with t })
        | core.result.Result.Err _ => Result.ok (r1, self2, input2)
      | core.result.Result.Err _ => Result.ok (r, self1, input1)
    | scope_backend.NodeView.Pi a b =>
      let (r, self1, input1) ← replace nst input a
      match r with
      | core.result.Result.Ok val =>
        let (r1, self2, input2) ← replace self1 input1 b
        match r1 with
        | core.result.Result.Ok val1 =>
          let (i, t) ← term.Terms.node input2.t (expr_ast.Node.Pi val val1)
          Result.ok (core.result.Result.Ok i, self2, { input2 with t })
        | core.result.Result.Err _ => Result.ok (r1, self2, input2)
      | core.result.Result.Err _ => Result.ok (r, self1, input1)
    | scope_backend.NodeView.Let a b c =>
      let (r, self1, input1) ← replace nst input a
      match r with
      | core.result.Result.Ok val =>
        let (r1, self2, input2) ← replace self1 input1 b
        match r1 with
        | core.result.Result.Ok val1 =>
          let (r2, self3, input3) ← replace self2 input2 c
          match r2 with
          | core.result.Result.Ok val2 =>
            let (i, t) ←
              term.Terms.node input3.t (expr_ast.Node.Let val val1 val2)
            Result.ok (core.result.Result.Ok i, self3, { input3 with t })
          | core.result.Result.Err _ => Result.ok (r2, self3, input3)
        | core.result.Result.Err _ => Result.ok (r1, self2, input2)
      | core.result.Result.Err _ => Result.ok (r, self1, input1)
    | scope_backend.NodeView.Proj n i a =>
      let (r, self1, input1) ← replace nst input a
      match r with
      | core.result.Result.Ok val =>
        let (i1, t) ← term.Terms.node input1.t (expr_ast.Node.Proj n i val)
        Result.ok (core.result.Result.Ok i1, self1, { input1 with t })
      | core.result.Result.Err _ => Result.ok (r, self1, input1)
    | _ =>
      let s2 ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref input.t
      let node ← scope_backend.Storage.unpack s2 e
      let (i, t) ← term.Terms.node input.t node
      Result.ok (core.result.Result.Ok i, nst, { input with t })) = .ok out)
    (her : EnvRows input.env rows) (heh : EnvHandlesIn input.t rows)
    (ht : TermsPhysOK input.t) (hwf : NestedTermsWF nst input.t)
    (hloc : nst.local_names.isSome) :
    ReplaceTermsPost input out := by
  obtain ⟨scope, deref, run⟩ := bind_eq_ok run
  have scopeEq : scope = input.t.scope := (Result.ok_injective deref).symm
  subst scope
  obtain ⟨view, read, run⟩ := bind_eq_ok run
  have shape := view_node_spec read
  cases view with
  | App a b =>
    dsimp only at run
    obtain ⟨left, right⟩ := children_lt_of_storeOK ht.store shape
    exact replaceTermsBinary neutral .App nst input a b out rows run her heh ht hwf hloc left right
  | Lam a b =>
    dsimp only at run
    obtain ⟨left, right⟩ := children_lt_of_storeOK ht.store shape
    exact replaceTermsBinary neutral .Lam nst input a b out rows run her heh ht hwf hloc left right
  | Pi a b =>
    dsimp only at run
    obtain ⟨left, right⟩ := children_lt_of_storeOK ht.store shape
    exact replaceTermsBinary neutral .Pi nst input a b out rows run her heh ht hwf hloc left right
  | Proj owner index arg =>
    have argIn := children_lt_of_storeOK ht.store shape
    obtain ⟨⟨answer, midState, mid⟩, replaced, run⟩ := bind_eq_ok run
    obtain ⟨shape1, phys1, pre1, meta1, wf1, loc1, val1Bound⟩ :=
      neutral nst input arg (answer, midState, mid) rows replaced her heh ht hwf hloc argIn
    have shape1m : mid = { input with t := mid.t } := shape1
    cases answer with
    | Err _ =>
      have e1 := Result.ok_injective run
      subst out
      exact ⟨shape1m, phys1, pre1, meta1, wf1, loc1, val1Bound⟩
    | Ok value =>
      obtain ⟨⟨outValue, t⟩, build, run⟩ := bind_eq_ok run
      have e1 := Result.ok_injective run
      subst out
      obtain ⟨phys2, pre2, meta2, valueBound⟩ := terms_node_terms_meta_frame phys1 build
      have shapeNode := input_shape_update (t := t) shape1m
      have wf2 := nestedTermsWF_grow wf1 phys1 phys2 pre2
      exact ⟨shapeNode, phys2, pre1.trans pre2, meta1.trans meta2, wf2, loc1,
        fun x same => by cases same; exact valueBound⟩
  | Let a b c =>
    obtain ⟨aIn, bIn, cIn⟩ := children_lt_of_storeOK ht.store shape
    obtain ⟨⟨answer, first, mid⟩, left, run⟩ := bind_eq_ok run
    obtain ⟨shape1, phys1, pre1, meta1, wf1, loc1, val1Bound⟩ :=
      neutral nst input a (answer, first, mid) rows left her heh ht hwf hloc aIn
    have shape1m : mid = { input with t := mid.t } := shape1
    cases answer with
    | Err _ =>
      have e1 := Result.ok_injective run
      subst out
      exact ⟨shape1m, phys1, pre1, meta1, wf1, loc1, val1Bound⟩
    | Ok av =>
      have len1 := termLen_le_of_termsPrefix ht phys1 pre1
      have her1 : EnvRows mid.env rows := by rw [shape1m]; exact her
      have heh1 : EnvHandlesIn mid.t rows :=
        envHandlesIn_mono_terms ht.store.terms.store phys1.store.terms.store
          ht.levels.mem phys1.levels.mem heh pre1
      obtain ⟨⟨answer, second, before⟩, right, run⟩ := bind_eq_ok run
      obtain ⟨shape2, phys2, pre2, meta2, wf2, loc2, val2Bound⟩ :=
        neutral first mid b (answer, second, before) rows right her1 heh1 phys1 wf1 loc1
          (bIn.trans_le len1)
      have shape2m : before = { mid with t := before.t } := shape2
      have shape12 := input_shape_step shape1m shape2m
      have pre12 := pre1.trans pre2
      have meta12 := meta1.trans meta2
      cases answer with
      | Err _ =>
        have e1 := Result.ok_injective run
        subst out
        exact ⟨shape12, phys2, pre12, meta12, wf2, loc2, val2Bound⟩
      | Ok bv =>
        have len12 := termLen_le_of_termsPrefix ht phys2 pre12
        have her12 : EnvRows before.env rows := by rw [shape12]; exact her
        have heh12 : EnvHandlesIn before.t rows :=
          envHandlesIn_mono_terms ht.store.terms.store phys2.store.terms.store
            ht.levels.mem phys2.levels.mem heh pre12
        obtain ⟨⟨answer, third, beforeNode⟩, body, run⟩ := bind_eq_ok run
        obtain ⟨shape3, phys3, pre3, meta3, wf3, loc3, val3Bound⟩ :=
          neutral second before c (answer, third, beforeNode) rows body her12 heh12 phys2 wf2 loc2
            (cIn.trans_le len12)
        have shape3m : beforeNode = { before with t := beforeNode.t } := shape3
        have shape123 := input_shape_step shape12 shape3m
        have pre123 := pre12.trans pre3
        have meta123 := meta12.trans meta3
        cases answer with
        | Err _ =>
          have e1 := Result.ok_injective run
          subst out
          exact ⟨shape123, phys3, pre123, meta123, wf3, loc3, val3Bound⟩
        | Ok cv =>
          obtain ⟨⟨value, t⟩, build, run⟩ := bind_eq_ok run
          have e1 := Result.ok_injective run
          subst out
          obtain ⟨phys4, pre4, meta4, valueBound⟩ := terms_node_terms_meta_frame phys3 build
          have shapeNode := input_shape_update (t := t) shape123
          have wf4 := nestedTermsWF_grow wf3 phys3 phys4 pre4
          exact ⟨shapeNode, phys4, pre123.trans pre4, meta123.trans meta4, wf4, loc3,
            fun x same => by cases same; exact valueBound⟩
  | _ =>
    obtain ⟨scope, deref, run⟩ := bind_eq_ok run
    have scopeEq : scope = input.t.scope := (Result.ok_injective deref).symm
    subst scope
    obtain ⟨node, rest, run⟩ := bind_eq_ok run
    obtain ⟨⟨value, t⟩, build, run⟩ := bind_eq_ok run
    have e1 := Result.ok_injective run
    subst out
    obtain ⟨phys, pre, mkpt, valueBound⟩ := terms_node_terms_meta_frame ht build
    have wf' := nestedTermsWF_grow hwf ht phys pre
    exact ⟨rfl, phys, pre, mkpt, wf', hloc, fun x same => by cases same; exact valueBound⟩

private theorem containerHitReadsTerms {T : Type} {fn : core.ops.function.FnOnce T (Slice U32) Bool}
    {s : parse.Input} {rows : U32 → Option env.Decl} {e head container : U32} {empty : Bool}
    {ref : alloc.sync.Arc env.Decl} {count : Usize} {args : small_args.Arguments}
    {skip : Slice U32} {mentions : T}
    (ht : TermsPhysOK s.t) (her : EnvRows s.env rows) (bound : e.val < termLen s.t.scope)
    (run : inductive.nested_container_hit fn s.t s.env e skip mentions =
      .ok (some (head, container, empty, ref, count, args))) :
    head.val < termLen s.t.scope ∧
    ArgsOK args ∧ ∀ arg ∈ argsVal args, arg.val < termLen s.t.scope := by
  unfold inductive.nested_container_hit at run
  obtain ⟨⟨f, a⟩, spine, run⟩ := bind_eq_ok run
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at run
  obtain ⟨view, read, run⟩ := bind_eq_ok run
  cases view <;> try (cases Result.ok_injective run)
  case Const n emp =>
    obtain ⟨skipName, _, run⟩ := bind_eq_ok run
    split at run
    · cases Result.ok_injective run
    · simp only [env.Environment.impl.decls, lift, alloc.sync.Arc.deref, bind_ok] at run
      obtain ⟨entry, loaded, run⟩ := bind_eq_ok run
      change lookupDeclInMap s.env.decls n = .ok entry at loaded
      rw [her.map n] at loaded
      cases Result.ok_injective loaded
      cases row : rows n with
      | none => rw [row] at run; cases Result.ok_injective run
      | some found =>
        simp only [row] at run
        cases kind : found.kind <;> simp only [kind] at run <;> try (cases Result.ok_injective run)
        split at run
        · obtain ⟨_, _, run⟩ := bind_eq_ok run
          split at run
          · iterate 3 obtain ⟨_, _, run⟩ := bind_eq_ok run
            split at run
            · cases Result.ok_injective run
              obtain ⟨raw, decoded⟩ := ht.store.terms.decodes e bound
              obtain ⟨argsOK, base, argRaw⟩ := terms_spine_spec decoded spine
              refine ⟨rawTermDenotes_lt ht.store.terms.store base, argsOK, ?_⟩
              intro arg mem
              obtain ⟨_, rawArg⟩ := forall₂_mem_left argRaw mem
              exact rawTermDenotes_lt ht.store.terms.store rawArg
            · cases Result.ok_injective run
          · cases Result.ok_injective run
        · cases Result.ok_injective run

private theorem replaceUncachedLoopTerms
    {rows : U32 → Option env.Decl}
    (e f n : U32) (empty : Bool) (np : Usize) (f1 n1 : U32) (empty1 : Bool) (np1 : Usize)
    (args : small_args.Arguments) (d : alloc.sync.Arc env.Decl) (all : alloc.vec.Vec U32)
    (i : U32) (v : alloc.vec.Vec U32) (i1 : U32) (i2 i3 : Usize) (v1 : alloc.vec.Vec U32)
    (b b1 : Bool) (i4 : Usize) (i5 i6 : U32) (b2 b3 : Bool)
    (o : Option (alloc.sync.Arc env.Identity))
    (us : smallvec.SmallVec (Array U32 4#usize) U32) (nested : U32) (argsOK : ArgsOK args) :
    ∀ (self : inductive.Nested) (s : parse.Input) (result : Option U32) (atIndex : Usize)
      (out : ReplaceResultTerms),
      inductive.Nested.replace_uncached_loop self s e f n empty np f1 n1 empty1 np1 args d all i v i1 i2 i3 v1
        b b1 i4 i5 i6 b2 b3 o us nested result atIndex = .ok out →
      EnvRows s.env rows → EnvHandlesIn s.t rows →
      TermsPhysOK s.t → NestedTermsWF self s.t → self.local_names.isSome →
      (∀ a ∈ argsVal args, a.val < termLen s.t.scope) →
      (∀ r, result = some r → r.val < termLen s.t.scope) →
      ReplaceTermsPost s out := by
  partial_induct inductive.Nested.replace_uncached_loop
  intro loop ih self s result atIndex out run her heh ht wf hloc argsIn resultIn
  dsimp only at run
  obtain ⟨step, branch, run⟩ := bind_eq_ok run
  split at branch
  · obtain ⟨j, _, branch⟩ := bind_eq_ok branch
    obtain ⟨_, _, branch⟩ := bind_eq_ok branch
    obtain ⟨view, readArgs, branch⟩ := bind_eq_ok branch
    obtain ⟨params, front, branch⟩ := bind_eq_ok branch
    have paramIn : ∀ p ∈ params.val, p.val < termLen s.t.scope :=
      fun p mem => argsIn p (by rw [← args_deref argsOK readArgs]; exact slice_index_to_mem front p mem)
    obtain ⟨⟨r, first, mid⟩, auxCall, branch⟩ := bind_eq_ok branch
    obtain ⟨shapeA, phys1, pre1, meta1, wf1, loc1⟩ :=
      nested_add_auxiliary_terms_frame ht her heh wf hloc paramIn auxCall
    have shapeAm : mid = { s with t := mid.t } := shapeA
    cases r with
    | Err code =>
      cases Result.ok_injective branch
      cases Result.ok_injective run
      exact ⟨shapeAm, phys1, pre1, meta1, wf1, loc1, fun _ impossible => by cases impossible⟩
    | Ok aux =>
      obtain ⟨⟨second, next, result2⟩, select, branch⟩ := bind_eq_ok branch
      have hNextFacts :
          next = { s with t := next.t } ∧ TermsPhysOK next.t ∧ TermsPrefix s.t next.t ∧
          TermsMetaKept s.t next.t ∧ NestedTermsWF second next.t ∧ second.local_names.isSome ∧
          ∀ value, result2 = some value → value.val < termLen next.t.scope := by
        split at select
        · obtain ⟨⟨head, tC⟩, constant, select⟩ := bind_eq_ok select
          obtain ⟨⟨applied, t2⟩, apps, select⟩ := bind_eq_ok select
          obtain ⟨_, _, select⟩ := bind_eq_ok select
          obtain ⟨_, _, select⟩ := bind_eq_ok select
          obtain ⟨⟨outValue, t3⟩, finalApps, select⟩ := bind_eq_ok select
          obtain ⟨physC, preC, metaC, headBound⟩ := terms_constant_terms_frame phys1 constant
          obtain ⟨physApp, preApp, metaApp, appBound⟩ := terms_apps_terms_frame physC apps
          have appliedIn : applied.val < termLen t2.scope := appBound headBound
          obtain ⟨physF, preF, metaF, finalBound⟩ := terms_apps_terms_frame physApp finalApps
          have outBound : outValue.val < termLen t3.scope := finalBound appliedIn
          obtain ⟨hfirst, hrest⟩ := Prod.mk.inj (Result.ok_injective select)
          obtain ⟨hMidNext, hRes⟩ := Prod.mk.inj hrest
          have hnext : next = { mid with t := t3 } := hMidNext.symm
          have htNext : next.t = t3 := by rw [hnext]
          have hsecond : second = first := hfirst.symm
          have shapeNext : next = { s with t := next.t } := by
            rw [hnext]
            exact input_shape_update (t := t3) shapeAm
          have physNext : TermsPhysOK next.t := by rw [htNext]; exact physF
          have preNext : TermsPrefix s.t next.t := by
            rw [htNext]
            exact pre1.trans (preC.trans (preApp.trans preF))
          have metaNext : TermsMetaKept s.t next.t := by
            rw [htNext]
            exact meta1.trans (metaC.trans (metaApp.trans metaF))
          have wfFirstT3 : NestedTermsWF first t3 :=
            nestedTermsWF_grow wf1 phys1 physF (preC.trans (preApp.trans preF))
          have wfNext : NestedTermsWF second next.t := by
            rw [htNext, ← hfirst]
            exact wfFirstT3
          have locNext : second.local_names.isSome := by
            rw [← hfirst]
            exact loc1
          have outBoundN : outValue.val < termLen next.t.scope := by
            rw [htNext]
            exact outBound
          refine ⟨shapeNext, physNext, preNext, metaNext, wfNext, locNext, ?_⟩
          intro value same
          rw [← hRes] at same
          cases same
          exact outBoundN
        · obtain ⟨hfirst, hrest⟩ := Prod.mk.inj (Result.ok_injective select)
          obtain ⟨hMidNext, hRes⟩ := Prod.mk.inj hrest
          have hnext : next = mid := hMidNext.symm
          have hsecond : second = first := hfirst.symm
          have hres : result2 = result := hRes.symm
          have shapeNext : next = { s with t := next.t } := by
            rw [hnext]
            exact shapeAm
          have physNext : TermsPhysOK next.t := by rw [hnext]; exact phys1
          have preNext : TermsPrefix s.t next.t := by rw [hnext]; exact pre1
          have metaNext : TermsMetaKept s.t next.t := by rw [hnext]; exact meta1
          have wfNext : NestedTermsWF second next.t := by
            rw [hnext, ← hfirst]
            exact wf1
          have locNext : second.local_names.isSome := by
            rw [← hfirst]
            exact loc1
          refine ⟨shapeNext, physNext, preNext, metaNext, wfNext, locNext, ?_⟩
          intro value same
          have sameR : result = some value := by rwa [hres] at same
          have hb := (resultIn value sameR).trans_le (termLen_le_of_termsPrefix ht phys1 pre1)
          simpa [hnext] using hb
      simp only [lift, bind_ok] at branch
      cases Result.ok_injective branch
      obtain ⟨shapeN, physN, preN, metaN, wfN, locN, resultInN⟩ := hNextFacts
      have herN : EnvRows next.env rows := by rw [shapeN]; exact her
      have hehN : EnvHandlesIn next.t rows :=
        envHandlesIn_mono_terms ht.store.terms.store physN.store.terms.store
          ht.levels.mem physN.levels.mem heh preN
      have termsLeN := termLen_le_of_termsPrefix ht physN preN
      obtain ⟨shapeF, physF, preF, metaF, wfF, locF, boundF⟩ :=
        ih second next result2 _ out run herN hehN physN wfN locN
          (fun a mem => (argsIn a mem).trans_le termsLeN)
          resultInN
      have shapeFinal := input_shape_step shapeN shapeF
      exact ⟨shapeFinal, physF, preN.trans preF, metaN.trans metaF, wfF, locF, boundF⟩
  · obtain ⟨answer, read, branch⟩ := bind_eq_ok branch
    cases Result.ok_injective branch
    cases Result.ok_injective run
    refine ⟨rfl, ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _, wf, hloc, ?_⟩
    intro value eq
    change answer = .Ok value at eq
    subst answer
    cases result with
    | none =>
      unfold _root_.core.option.Option.ok_or_else at read
      obtain ⟨_, _, read⟩ := bind_eq_ok read
      cases Result.ok_injective read
    | some seen =>
      have same := Result.ok_injective read
      cases same
      exact resultIn value rfl

private theorem failPanicNotOk {α : Type} {v : α} (h : Result.fail .panic = Result.ok v) : False :=
  vis_not_ok h

private theorem nestedReplaceUncachedTermsNeutral :
    NestedReplaceTermsNeutral inductive.Nested.replace_uncached := by
  refine inductive.Nested.replace_uncached.fixpoint_induct NestedReplaceTermsNeutral NestedReplaceTermsNeutral
    (by unfold NestedReplaceTermsNeutral; admissible_call_eq_ok)
    (by unfold NestedReplaceTermsNeutral; admissible_call_eq_ok) ?_ ?_
  · intro uncached ih nst s e out rows run her heh ht hwf hloc bound
    exact replaceTermsCacheStep ih nst s e out rows run her heh ht hwf hloc bound
  · intro replace ih st input e out rows run her heh ht hwf hloc bound
    obtain ⟨hit, found, run⟩ := bind_eq_ok run
    cases hit with
    | none => exact replaceTermsNoncontainer ih st input e out rows run her heh ht hwf hloc
    | some hit =>
      obtain ⟨head, container, empty, decl, count, args⟩ := hit
      obtain ⟨headIn, argsOK, argsIn⟩ := containerHitReadsTerms ht her bound found
      simp only [lift, alloc.sync.Arc.clone, alloc.sync.Arc.deref, bind_ok, Aeneas.Std.uncurry_apply_pair] at run
      split at run
      · obtain ⟨_, _, run⟩ := bind_eq_ok run
        obtain ⟨_, _, run⟩ := bind_eq_ok run
        obtain ⟨_, _, run⟩ := bind_eq_ok run
        obtain ⟨⟨test, _⟩, _, run⟩ := bind_eq_ok run
        by_cases short : test = true
        · simp only [short] at run
          unwind run
          all_goals first
            | contradiction
            | (cases Result.ok_injective run
               exact ⟨rfl, ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _, hwf, hloc,
                 fun _ impossible => by cases impossible⟩)
        · simp only [short] at run
          obtain ⟨us, _, run⟩ := bind_eq_ok run
          obtain ⟨_, _, run⟩ := bind_eq_ok run
          obtain ⟨_, _, run⟩ := bind_eq_ok run
          obtain ⟨⟨specialized, t1⟩, spineCall, run⟩ := bind_eq_ok run
          obtain ⟨phyS, preS, metaS, specBound⟩ := terms_apps_terms_frame ht spineCall
          have specIn : specialized.val < termLen t1.scope := specBound headIn
          have wf1 : NestedTermsWF st t1 := nestedTermsWF_grow hwf ht phyS preS
          have termsLeS := termLen_le_of_termsPrefix ht phyS preS
          obtain ⟨iter, iterRead, run⟩ := bind_eq_ok run
          obtain ⟨⟨cached, rest⟩, matched, run⟩ := bind_eq_ok run
          cases cached with
          | none =>
            obtain ⟨groups, pushed, run⟩ := bind_eq_ok run
            have groupsBound : ∀ g ∈ groups.val, g.val ≤ st.mapping.val.length := by
              intro g mem
              rw [Layered.Nbe.vec_push pushed, List.mem_append, List.mem_singleton] at mem
              rcases mem with mem | rfl
              · exact wf1.groups g mem
              · simp [alloc.vec.Vec.len, alloc.vec.Vec.val]
            have groupWF : NestedTermsWF { st with groups := groups } t1 :=
              { wf1 with groups := groupsBound }
            have her1 : EnvRows ({ input with t := t1 } : parse.Input).env rows := her
            have heh1 : EnvHandlesIn t1 rows :=
              envHandlesIn_mono_terms ht.store.terms.store phyS.store.terms.store
                ht.levels.mem phyS.levels.mem heh preS
            obtain ⟨shapeF, physF, preF, metaF, wfF, locF, boundF⟩ :=
              replaceUncachedLoopTerms (rows := rows)
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                argsOK _ _ _ _ _ run her1 heh1 phyS groupWF hloc
                (fun a mem => (argsIn a mem).trans_le termsLeS)
                (fun _ impossible => by cases impossible)
            have shapeState : ({ input with t := t1 } : parse.Input) =
                { input with t := ({ input with t := t1 } : parse.Input).t } := rfl
            have shapeFinal := input_shape_step shapeState shapeF
            exact ⟨shapeFinal, physF, preS.trans preF, metaS.trans metaF, wfF, locF, boundF⟩
          | some pair =>
            obtain ⟨aux, old⟩ := pair
            obtain ⟨⟨f, t2⟩, constant, run⟩ := bind_eq_ok run
            obtain ⟨⟨applied, t3⟩, firstApps, run⟩ := bind_eq_ok run
            obtain ⟨_, _, run⟩ := bind_eq_ok run
            obtain ⟨_, _, run⟩ := bind_eq_ok run
            obtain ⟨⟨value, t4⟩, lastApps, run⟩ := bind_eq_ok run
            have e1 := Result.ok_injective run
            subst out
            obtain ⟨physC, preC, metaC, headBound⟩ := terms_constant_terms_frame phyS constant
            obtain ⟨physA, preA, metaA, appliedBound⟩ := terms_apps_terms_frame physC firstApps
            have appliedIn : applied.val < termLen t3.scope := appliedBound headBound
            obtain ⟨physL, preL, metaL, valueBound⟩ := terms_apps_terms_frame physA lastApps
            have valueIn : value.val < termLen t4.scope := valueBound appliedIn
            have preAll := preS.trans (preC.trans (preA.trans preL))
            have metaAll := metaS.trans (metaC.trans (metaA.trans metaL))
            have wfAll := nestedTermsWF_grow wf1 phyS physL (preC.trans (preA.trans preL))
            exact ⟨rfl, physL, preAll, metaAll, wfAll, hloc, fun x same => by cases same; exact valueIn⟩
      · exact (failPanicNotOk run).elim

private theorem nestedReplaceTermsNeutral :
    NestedReplaceTermsNeutral inductive.Nested.replace := by
  intro nst s e out rows hcall her heh ht hwf hloc bound
  rw [inductive.Nested.replace.eq_def] at hcall
  exact replaceTermsCacheStep nestedReplaceUncachedTermsNeutral nst s e out rows hcall her heh ht hwf hloc bound

private theorem nested_replace_terms_frame {nst nst' : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {e : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (ht : TermsPhysOK s.t) (her : EnvRows s.env rows) (heh : EnvHandlesIn s.t rows)
    (hnst : NestedTermsWF nst s.t) (hloc : nst.local_names.isSome)
    (he : e.val < termLen s.t.scope)
    (hcall : inductive.Nested.replace nst s e = .ok (r, nst', s')) :
    s' = { s with t := s'.t } ∧
    TermsPhysOK s'.t ∧ TermsPrefix s.t s'.t ∧ TermsMetaKept s.t s'.t ∧
    NestedTermsWF nst' s'.t ∧ nst'.local_names.isSome ∧
    ∀ e', r = .Ok e' → e'.val < termLen s'.t.scope := by
  have h := nestedReplaceTermsNeutral nst s e (r, nst', s') rows hcall her heh ht hnst hloc he
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

private theorem replaceCtorLoopTerms (rows : U32 → Option env.Decl) :
    ∀ (st : inductive.Nested) (input : parse.Input) (idx : Usize)
      (out : core.result.Result Unit (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input),
      inductive.Nested.replace_ctors_loop st input idx = .ok out →
      EnvRows input.env rows → EnvHandlesIn input.t rows →
      TermsPhysOK input.t → NestedTermsWF st input.t → st.local_names.isSome →
      out.2.2 = { input with t := out.2.2.t } ∧
      TermsPhysOK out.2.2.t ∧ TermsPrefix input.t out.2.2.t ∧
      TermsMetaKept input.t out.2.2.t ∧ NestedTermsWF out.2.1 out.2.2.t ∧
      out.2.1.local_names.isSome := by
  partial_induct inductive.Nested.replace_ctors_loop
  intro loop ih st input idx out run her heh ht wf hloc
  dsimp only at run
  split at run
  · obtain ⟨ctor, index, run⟩ := bind_eq_ok run
    obtain ⟨copied, clone, run⟩ := bind_eq_ok run
    have ctorEq := ctorClone clone
    subst copied
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    split at run
    · obtain ⟨_, _, run⟩ := bind_eq_ok run
      cases Result.ok_injective run
      exact ⟨rfl, ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _, wf, hloc⟩
    · have member : ctor ∈ st.ctors.val :=
        List.mem_of_getElem? (Layered.Nbe.vec_index (by rwa [alloc.vec.Vec.index_slice_index] at index))
      obtain ⟨⟨applied, input1⟩, instCall, run⟩ := bind_eq_ok run
      obtain ⟨shape1, phys1, pre1, meta1, appliedBound⟩ :=
        nested_instantiate_params_frame ht (wf.ctors ctor member).1
          (by simpa only [vec_deref_val] using wf.params) instCall
      have shape1m : input1 = { input with t := input1.t } := shape1
      have wf1 : NestedTermsWF st input1.t := nestedTermsWF_grow wf ht phys1 pre1
      cases applied with
      | Err _ =>
        have e1 := Result.ok_injective run
        subst out
        exact ⟨shape1m, phys1, pre1, meta1, wf1, hloc⟩
      | Ok appliedVal =>
        have appliedIn : appliedVal.val < termLen input1.t.scope := appliedBound appliedVal rfl
        have her1 : EnvRows input1.env rows := by rw [shape1m]; exact her
        have heh1 : EnvHandlesIn input1.t rows :=
          envHandlesIn_mono_terms ht.store.terms.store phys1.store.terms.store
            ht.levels.mem phys1.levels.mem heh pre1
        obtain ⟨⟨replaced, self1, sin'⟩, replaceCall, run⟩ := bind_eq_ok run
        obtain ⟨shape2, phys2, pre2, meta2, wf2, loc2, bound2⟩ :=
          nested_replace_terms_frame phys1 her1 heh1 wf1 hloc appliedIn replaceCall
        have shape2m : sin' = { input1 with t := sin'.t } := shape2
        have shape12 := input_shape_step shape1m shape2m
        have pre12 := pre1.trans pre2
        have meta12 := meta1.trans meta2
        cases replaced with
        | Err _ =>
          have e1 := Result.ok_injective run
          subst out
          exact ⟨shape12, phys2, pre12, meta12, wf2, loc2⟩
        | Ok replacedVal =>
          have replacedIn : replacedVal.val < termLen sin'.t.scope := bound2 replacedVal rfl
          obtain ⟨⟨tyRes, sout⟩, bindCall, run⟩ := bind_eq_ok run
          obtain ⟨shape3, phys3, pre3, meta3, ctyBound⟩ :=
            nested_bind_terms_frame phys2 wf2 replacedIn bindCall
          have shape3m : sout = { sin' with t := sout.t } := shape3
          have shape123 := input_shape_step shape12 shape3m
          have pre123 := pre12.trans pre3
          have meta123 := meta12.trans meta3
          have wf3 : NestedTermsWF self1 sout.t := nestedTermsWF_grow wf2 phys2 phys3 pre3
          obtain ⟨⟨c, back⟩, write, run⟩ := bind_eq_ok run
          obtain ⟨_, _, run⟩ := bind_eq_ok run
          have cIn := List.mem_of_getElem? (Layered.Nbe.vec_index_mut_val write).1
          let updated := { c with d := { c.d with ty := tyRes } }
          have wfUpdated : NestedTermsWF { self1 with ctors := back updated } sout.t := by
            refine { wf3 with ctors := ?_ }
            intro c' mem
            rcases Layered.Nbe.vec_index_mut_mem write updated c' mem with rfl | old
            · exact ⟨ctyBound, (wf3.ctors c cIn).2⟩
            · exact wf3.ctors c' old
          have herSout : EnvRows sout.env rows := by rw [shape123]; exact her
          have hehSout : EnvHandlesIn sout.t rows :=
            envHandlesIn_mono_terms ht.store.terms.store phys3.store.terms.store
              ht.levels.mem phys3.levels.mem heh pre123
          have locNew : ({ self1 with ctors := back updated } : inductive.Nested).local_names.isSome := by
            simpa using loc2
          obtain ⟨shapeR, physR, preR, metaR, wfR, locR⟩ :=
            ih _ _ _ _ run herSout hehSout phys3 wfUpdated locNew
          have shapeFinal := input_shape_step shape123 shapeR
          exact ⟨shapeFinal, physR, pre123.trans preR, meta123.trans metaR, wfR, locR⟩
  · cases Result.ok_injective run
    exact ⟨rfl, ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _, wf, hloc⟩

/-- Name-blind `Nested.replace_ctors` frame when `nst.local_names.isSome` (template run in
`zero_rank_nested_family`): never mutates `s.env` and preserves `TermsPhysOK`, `TermsPrefix`,
`TermsMetaKept`, and `NestedTermsWF`. -/
theorem nested_replace_ctors_terms_frame {nst nst' : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (ht : TermsPhysOK s.t) (her : EnvRows s.env rows) (heh : EnvHandlesIn s.t rows)
    (hnst : NestedTermsWF nst s.t) (hloc : nst.local_names.isSome)
    (hcall : inductive.Nested.replace_ctors nst s = .ok (r, nst', s')) :
    s' = { s with t := s'.t } ∧
    TermsPhysOK s'.t ∧ TermsPrefix s.t s'.t ∧ TermsMetaKept s.t s'.t ∧
    NestedTermsWF nst' s'.t ∧ nst'.local_names.isSome := by
  unfold inductive.Nested.replace_ctors at hcall
  have h := replaceCtorLoopTerms rows nst s 0#usize (r, nst', s') hcall her heh ht hnst hloc
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

private abbrev FamilyEntry := Usize × alloc.vec.Vec U32 × alloc.vec.Vec inductive.Ctor

private def OrdinaryEntry (nst : inductive.Nested) (rows : U32 → Option env.Decl)
    (k_np : Usize) (j block_aux : U32) (entry : FamilyEntry) : Prop :=
  entry.1 = k_np ∧
  entry.2.2.val = nst.ctors.val.filter (fun c => c.induct == block_aux) ∧
  ∃ jd cs, rows j = some jd ∧
    (∃ p ix rec refl nstC all res lv,
      jd.kind = .Inductive p ix cs rec refl nstC all res lv) ∧
    entry.2.1.val.length = cs.val.length ∧
    ∀ (cidx : Nat) cn ty, cs.val[cidx]? = some cn → entry.2.1.val[cidx]? = some ty →
      ∃ cd, rows cn = some cd ∧ cd.ty = ty

private theorem ordinaryCtorTypes (rows : U32 → Option env.Decl) (inp : parse.Input)
    (envRows : EnvRows inp.env rows) :
    ∀ (it : alloc.vec.into_iter.IntoIter U32) (acc : alloc.vec.Vec U32) out,
      inductive.Nested.zero_rank_ordinary_family_loop0_loop0 it inp acc = .ok out →
      (∀ value, out = .inl value → value.1 = inp ∧ ∃ types : List U32, value.2.val = acc.val ++ types ∧
        List.Forall₂ (fun cn ty => ∃ cd, rows cn = some cd ∧ cd.ty = ty) it.val types) ∧
      (∀ family, out ≠ .inr (core.result.Result.Ok family)) := by
  partial_induct inductive.Nested.zero_rank_ordinary_family_loop0_loop0
  intro loop ih it acc out call
  obtain ⟨⟨step, it'⟩, iter, call⟩ := bind_eq_ok call
  rcases intoIter_next iter with ⟨rfl, empty⟩ | ⟨cn, rfl, next⟩
  · cases Result.ok_injective call
    refine ⟨?_, by simp⟩
    intro val eq
    cases eq
    exact ⟨rfl, [], by simp, by rw [empty]; exact .nil⟩
  · obtain ⟨row, get, call⟩ := bind_eq_ok call
    cases row with
    | Err _ =>
      cases Result.ok_injective call
      simp
    | Ok cd =>
      obtain ⟨acc', push, call⟩ := bind_eq_ok call
      obtain ⟨okValues, rejects⟩ := ih _ _ _ call
      refine ⟨?_, rejects⟩
      intro val eq
      obtain ⟨same, types, vals, reads⟩ := okValues val eq
      refine ⟨same, cd.ty :: types, ?_, ?_⟩
      · rw [vals, Layered.Check.vec_push_val push, List.append_assoc]
        rfl
      · rw [next]
        exact .cons ⟨cd, (env_get_rows envRows _ _).mp get, rfl⟩ reads

private theorem ordinaryCtorTypeBounds {s : parse.Input} {rows : U32 → Option env.Decl}
    {cs types : List U32} (envHandles : EnvHandlesIn s.t rows)
    (links : List.Forall₂ (fun cn ty => ∃ cd, rows cn = some cd ∧ cd.ty = ty) cs types) :
    ∀ ty ∈ types, ty.val < termLen s.t.scope := by
  induction links with
  | nil => simp
  | cons link _ ih =>
    intro ty ht
    rcases List.mem_cons.mp ht with rfl | later
    · obtain ⟨_, row, rfl⟩ := link
      exact (envHandles _ _ row).1
    · exact ih ty later

private theorem ordinaryFamilyLoop (nst : inductive.Nested) (s : parse.Input) (rows : U32 → Option env.Decl)
    (k_np : Usize) (k_all g_auxs : Slice U32)
    (her : EnvRows s.env rows) (heh : EnvHandlesIn s.t rows) (hnst : NestedTermsWF nst s.t) :
    ∀ (it : core.ops.range.Range Usize) (acc family : alloc.vec.Vec FamilyEntry),
      inductive.Nested.zero_rank_ordinary_family_loop0 k_all g_auxs it nst s k_np acc = .ok (.Ok family) →
      acc.val.length = it.start.val → it.start.val ≤ it.«end».val →
      ZeroRankFamilyHandlesIn s.t acc.val →
      (∀ (pos : Nat) j aux entry, k_all.val[pos]? = some j → g_auxs.val[pos]? = some aux →
        acc.val[pos]? = some entry → OrdinaryEntry nst rows k_np j aux entry) →
      family.val.length = it.«end».val ∧ ZeroRankFamilyHandlesIn s.t family.val ∧
      ∀ (pos : Nat) j aux entry, k_all.val[pos]? = some j → g_auxs.val[pos]? = some aux →
        family.val[pos]? = some entry → OrdinaryEntry nst rows k_np j aux entry := by
  intro it acc family
  generalize sizeEq : it.«end».val - it.start.val = size
  induction size using Nat.strong_induction_on generalizing it acc family
  rename_i size ih
  intro call len beforeEnd bounds entries
  rw [inductive.Nested.zero_rank_ordinary_family_loop0.eq_def] at call
  obtain ⟨⟨step, it'⟩, iter, call⟩ := bind_eq_ok call
  rcases range_next_cases iter with ⟨endReached, rfl, _⟩ | ⟨valid, rfl, bumped, endEq⟩
  · cases Result.ok_injective call
    exact ⟨by omega, bounds, entries⟩
  · obtain ⟨j, base, call⟩ := bind_eq_ok call
    obtain ⟨aux, auxiliary, call⟩ := bind_eq_ok call
    obtain ⟨d, row, call⟩ := bind_eq_ok call
    cases d with
    | Err _ => cases Result.ok_injective call
    | Ok decl =>
      obtain ⟨jd, cloned, afterClone⟩ := bind_eq_ok call
      have rowHit : rows j = some jd := by
        rw [decl_clone_eq cloned]
        exact (env_get_rows her _ _).mp row
      cases kind : jd.kind
      all_goals simp only [kind] at afterClone
      case Inductive p ix cs rec refl nest all res lv =>
        obtain ⟨itC, into, call⟩ := bind_eq_ok afterClone
        obtain ⟨types, read, afterRead⟩ := bind_eq_ok call
        obtain ⟨okValues, rejects⟩ := ordinaryCtorTypes rows s her _ _ _ read
        cases types with
        | inr err =>
          have accepted : err = .Ok family := Result.ok_injective afterRead
          exact (rejects family (congrArg Sum.inr accepted)).elim
        | inl vals =>
          obtain ⟨same, rest, valsEq, links⟩ := okValues vals rfl
          obtain ⟨mid, template⟩ := vals
          change mid = s at same
          change (inductive.collect_block_ctors (alloc.vec.Vec.deref nst.ctors) aux >>= fun ctors =>
            alloc.vec.Vec.push acc (k_np, template, ctors) >>= fun acc' =>
            inductive.Nested.zero_rank_ordinary_family_loop0 k_all g_auxs it' nst mid k_np acc') =
              .ok (.Ok family) at afterRead
          rw [same] at afterRead
          unfold alloc.vec.IntoIteratorVec.into_iter at into
          rw [← Result.ok_injective into] at links
          simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] at valsEq
          obtain ⟨ctors, collect, afterCollect⟩ := bind_eq_ok afterRead
          obtain ⟨acc', push, stepCall⟩ := bind_eq_ok afterCollect
          have collectEq : ctors.val = nst.ctors.val.filter (fun c => c.induct == aux) := by
            simpa only [vec_deref_val] using
              collect_block_ctors_spec (ctors := alloc.vec.Vec.deref nst.ctors) collect
          have valsBounds : ∀ ty ∈ template.val, ty.val < termLen s.t.scope := by
            rw [valsEq]
            exact ordinaryCtorTypeBounds heh links
          have newEntry : OrdinaryEntry nst rows k_np j aux (k_np, template, ctors) := by
            refine ⟨rfl, collectEq, jd, cs, rowHit,
              ⟨p, ix, rec, refl, nest, all, res, lv, kind⟩, ?_, ?_⟩
            · rw [valsEq]
              exact links.length_eq.symm
            · intro cidx cn ty cnAt tyAt
              rw [valsEq] at tyAt
              obtain ⟨hc, hcEq⟩ := List.getElem?_eq_some_iff.mp cnAt
              obtain ⟨ht, htEq⟩ := List.getElem?_eq_some_iff.mp tyAt
              have link := forall₂_getElem' links cidx hc ht
              rwa [hcEq, htEq] at link
          have accEq := Layered.Check.vec_push_val push
          have accLen : acc'.val.length = it'.start.val := by
            rw [accEq, List.length_append, List.length_singleton, len, bumped]
          have accBounds : ZeroRankFamilyHandlesIn s.t acc'.val := by
            intro entry member
            rw [accEq, List.mem_append, List.mem_singleton] at member
            rcases member with old | rfl
            · exact bounds _ old
            · exact ⟨valsBounds, fun c hc => hnst.ctors c (List.mem_filter.mp (collectEq ▸ hc)).1⟩
          have accEntries : ∀ (pos : Nat) j' aux' entry, k_all.val[pos]? = some j' → g_auxs.val[pos]? = some aux' →
              acc'.val[pos]? = some entry → OrdinaryEntry nst rows k_np j' aux' entry := by
            intro pos j' aux' entry jAt auxAt entryAt
            rw [accEq] at entryAt
            by_cases old : pos < acc.val.length
            · rw [List.getElem?_append_left old] at entryAt
              exact entries _ _ _ _ jAt auxAt entryAt
            · have inAcc := (List.getElem?_eq_some_iff.mp entryAt).1
              rw [List.length_append, List.length_singleton] at inAcc
              have pEq : pos = it.start.val := by omega
              subst pos
              have jEq := Option.some.inj ((Layered.Nbe.slice_index_usize_eq base).symm.trans jAt)
              have auxEq := Option.some.inj ((Layered.Nbe.slice_index_usize_eq auxiliary).symm.trans auxAt)
              subst j'
              subst aux'
              rw [List.getElem?_append_right (by omega), len, Nat.sub_self] at entryAt
              cases Option.some.inj entryAt
              exact newEntry
          have smaller : it'.«end».val - it'.start.val < size := by
            rw [endEq, bumped, ← sizeEq]
            omega
          have exit := ih _ smaller it' acc' family rfl stepCall accLen (by rw [endEq, bumped]; omega)
            accBounds accEntries
          simpa only [endEq] using exit
      all_goals
        obtain ⟨_, _, call⟩ := bind_eq_ok afterClone
        cases Result.ok_injective call

/-- `Nested.zero_rank_ordinary_family`: read-only assembly of `(k_np, tmpl_tys, block_ctors)` for
an ordinary container group `g` (`k_nested = 0`). -/
theorem zero_rank_ordinary_family_spec {nst : inductive.Nested} {s : parse.Input}
    {rows : U32 → Option env.Decl} {k_np : Usize} {k_all g_auxs : Slice U32}
    {family : alloc.vec.Vec (Usize × alloc.vec.Vec U32 × alloc.vec.Vec inductive.Ctor)}
    (her : EnvRows s.env rows) (heh : EnvHandlesIn s.t rows) (hnst : NestedTermsWF nst s.t)
    (hcall : inductive.Nested.zero_rank_ordinary_family nst s k_np k_all g_auxs = .ok (.Ok family)) :
    family.val.length = k_all.val.length ∧
    ZeroRankFamilyHandlesIn s.t family.val ∧
    ∀ (pos : Nat) j block_aux entry,
      k_all.val[pos]? = some j → g_auxs.val[pos]? = some block_aux →
      family.val[pos]? = some entry →
      entry.1 = k_np ∧
      entry.2.2.val = nst.ctors.val.filter (fun c => c.induct == block_aux) ∧
      ∃ jd cs, rows j = some jd ∧
        (∃ p ix rec refl nstC all res lv,
          jd.kind = .Inductive p ix cs rec refl nstC all res lv) ∧
        entry.2.1.val.length = cs.val.length ∧
        ∀ (cidx : Nat) cn ty, cs.val[cidx]? = some cn → entry.2.1.val[cidx]? = some ty →
          ∃ cd, rows cn = some cd ∧ cd.ty = ty := by
  unfold inductive.Nested.zero_rank_ordinary_family at hcall
  obtain ⟨len, bounds, entries⟩ := ordinaryFamilyLoop nst s rows k_np k_all g_auxs her heh hnst
    _ _ _ hcall (by rfl) (by scalar_tac)
    (by simp [ZeroRankFamilyHandlesIn, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
    (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
  exact ⟨by simpa [Slice.len] using len, bounds, entries⟩

/-- Group-membership map built by `check_zero_rank_inner_loop0` (`inductive.rs:2522-2527`):
auxiliary handle `aux` belongs to group `g < nst.groups.val.length` when it sits in the slice
`[nst.groups[g], end_g)` of `nst.mapping`. -/
def ZeroRankGroupOf (nst : inductive.Nested) (aux : U32) (g : Fin nst.groups.val.length) : Prop :=
  let start := (nst.groups.val[g.val]'g.isLt).val
  let stop :=
    if h : g.val + 1 < nst.groups.val.length then (nst.groups.val[g.val + 1]'h).val
    else nst.mapping.val.length
  ∃ k, start ≤ k ∧ k < stop ∧ ∃ occ, nst.mapping.val[k]? = some (aux, occ)

/-- R1 + R2 template witness produced by `zero_rank_nested_family` for a nested container group
`(k_all, g_auxs, us, p_args)` in term store `t'`. -/
structure ZeroRankTemplateWitness (nst : inductive.Nested) (s : parse.Input)
    (rows : U32 → Option env.Decl) (k_np : Usize) (k_all g_auxs us p_args : Slice U32)
    (t' : term.Terms) (tmap : U32 → Option U32)
    (family : List (Usize × alloc.vec.Vec U32 × alloc.vec.Vec inductive.Ctor)) : Type where
  kInds : alloc.vec.Vec inductive.Ind
  kCtors : alloc.vec.Vec inductive.Ctor
  kIndsLen : kInds.val.length = k_all.val.length
  kIndsMatch : ∀ (idx : Nat) j ind, k_all.val[idx]? = some j → kInds.val[idx]? = some ind →
    rows j = some ind.d ∧ ind.all.val = k_all.val ∧
    ind.nested = 0#usize ∧ ind.recursive = false ∧ ind.reflexive = false ∧
    ∃ rec refl nstC all res lv,
      ind.d.kind = .Inductive ind.params ind.indices ind.ctors rec refl nstC all res lv
  kCtorsExact :
    List.Forall₂ (fun (spec : inductive.Ind × Nat × U32) (c : inductive.Ctor) =>
      rows spec.2.2 = some c.d ∧
      c.induct = spec.1.d.«name» ∧
      c.index.val = spec.2.1 ∧
      c.params = spec.1.params ∧
      ∃ indNm p, c.d.kind = .Constructor indNm p c.fields)
      (kInds.val.flatMap fun ind =>
        ind.ctors.val.zipIdx.map fun (cn, cidx) => (ind, cidx, cn))
      kCtors.val
  tmpl0 : inductive.Nested
  tmpl : inductive.Nested
  r1Run : ∃ checks0 checks1 s1 s2 skipVec,
    nbe.Store.Insts.CoreDefaultDefault.default = .ok checks0 ∧
    skipVec.val = k_all.val ∧
    inductive.Nested.new_template s checks0 (alloc.vec.Vec.deref kInds)
      (alloc.vec.Vec.deref kCtors) skipVec = .ok (.Ok tmpl0, s1, checks1) ∧
    inductive.Nested.replace_ctors tmpl0 s1 = .ok (.Ok (), tmpl, s2) ∧
    TermsPrefix s2.t t'
  tmplWF : NestedTermsWF tmpl t'
  tmplLocal : tmpl.local_names.isSome
  tmplSkip : tmpl.skip_containers.val = k_all.val
  foundPairs : List (U32 × U32)
  pairsLen : foundPairs.length = tmpl.mapping.val.length
  r2Match : ∀ (i : Nat) t_aux t_occ b_aux,
    tmpl.mapping.val[i]? = some (t_aux, t_occ) →
    foundPairs[i]? = some (t_aux, b_aux) →
    tmap t_aux = some b_aux ∧
    ∃ inst closed inst_occ t0 t1 s1 s2, ∃ (pPrefix : Slice U32),
      pPrefix.val = p_args.val.take k_np.val ∧
      TermsPhysOK t0 ∧ TermsPrefix s.t t0 ∧ TermsPrefix t0 t' ∧ TermsPrefix s2.t t' ∧
      inductive.copy_levels t0 t_occ (alloc.vec.Vec.deref tmpl.ps) us = .ok (.Ok inst, t1) ∧
      inductive.Nested.bind tmpl { s with t := t1 } inst false = .ok (closed, s1) ∧
      inductive.Nested.instantiate_params nst s1 closed pPrefix = .ok (.Ok inst_occ, s2) ∧
      inductive.find_nested_key (alloc.vec.Vec.deref nst.mapping) s2.t inst_occ = .ok (some b_aux)
  familyLen : family.length = k_all.val.length + foundPairs.length
  primaryEntries : ∀ (pos : Nat) j b_aux entry,
    k_all.val[pos]? = some j → g_auxs.val[pos]? = some b_aux →
    family[pos]? = some entry →
    entry.1 = tmpl.np ∧
    entry.2.1.val = (tmpl.ctors.val.filter (fun c => c.induct == j)).map (fun c => c.d.ty) ∧
    entry.2.2.val = nst.ctors.val.filter (fun c => c.induct == b_aux)
  auxEntries : ∀ (i : Nat) t_aux b_aux entry,
    foundPairs[i]? = some (t_aux, b_aux) →
    family[k_all.val.length + i]? = some entry →
    entry.1 = tmpl.np ∧
    entry.2.1.val = (tmpl.ctors.val.filter (fun c => c.induct == t_aux)).map (fun c => c.d.ty) ∧
    entry.2.2.val = nst.ctors.val.filter (fun c => c.induct == b_aux)

/-- `Nested.zero_rank_nested_family` (R1 + R2): runs template discovery on `K`'s stored
constructors under name-blind `TermsPhysOK` (`new_template` + `replace_ctors`), instantiates every
template auxiliary `(t_aux, t_occ)` at `(us, p_args[..k_np])` via `copy_levels`/`bind`/
`instantiate_params`/`find_nested_key`, and records `(t_aux, b_aux)` (with `t_aux ≥ env.names.len()`)
into `target_map'`. Mutates only `s.t` and `target_map`. -/
theorem zero_rank_nested_family_spec {nst : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {k_np : Usize} {k_all g_auxs us p_args : Slice U32}
    {target_map target_map' : std.collections.hash.map.HashMap U32 U32
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    {r : core.result.Result
      (alloc.vec.Vec (Usize × alloc.vec.Vec U32 × alloc.vec.Vec inductive.Ctor))
      (error_ast.Error error.Diagnostic)}
    (ht : TermsPhysOK s.t) (her : EnvRows s.env rows) (heh : EnvHandlesIn s.t rows)
    (hnst : NestedTermsWF nst s.t)
    (hnp : k_np.val ≤ p_args.val.length)
    (hus : ∀ l ∈ us.val, l.val < arenaLen s.t.u.levels)
    (hpargs : ∀ p ∈ p_args.val, p.val < termLen s.t.scope)
    (hcall : inductive.Nested.zero_rank_nested_family nst s k_np k_all g_auxs us p_args
      target_map = .ok (r, s', target_map')) :
    s' = { s with t := s'.t } ∧
    TermsPhysOK s'.t ∧ TermsPrefix s.t s'.t ∧ TermsMetaKept s.t s'.t ∧
    ∀ family, r = .Ok family →
      ZeroRankFamilyHandlesIn s'.t family.val ∧
      ∃ w : ZeroRankTemplateWitness nst s rows k_np k_all g_auxs us p_args s'.t
        target_map'.contents.lookup family.val,
        (∀ p ∈ w.foundPairs, arenaLen s.env.names ≤ p.1.val) ∧
        (∀ k, target_map'.contents.lookup k =
          (w.foundPairs.foldl (fun m (p : U32 × U32) => Function.update m p.1 (some p.2))
            target_map.contents.lookup) k) := by
  sorry

/-! ### Top-level `check_zero_rank_inner`, rewind, and `check_zero_rank` (`inductive.rs:2488-2565`) -/

/-- Exact primary `target_map` built by `check_zero_rank_inner` (`inductive.rs:2553-2558`):
inserts `(k_all[pos], g_auxs[pos])` in order (later position wins on duplicate keys). -/
def zeroRankPrimaryMap (k_all g_auxs : List U32) : U32 → Option U32 :=
  (k_all.zip g_auxs).foldl (fun m p => Function.update m p.1 (some p.2)) (fun _ => none)

/-- R1–R4 per-group witness at rank assignment `pos : Fin nst.groups.val.length → Nat`, surviving
the post-check `Terms.rewind` via its existential term store `t_g` extending `s.t`. -/
def ZeroRankGroupOK (nst : inductive.Nested) (s : parse.Input) (rows : U32 → Option env.Decl)
    (pos : Fin nst.groups.val.length → Nat) (g : Fin nst.groups.val.length) : Prop :=
  ∃ aux₀ occ head p_args container us cd k_np k_ix k_cs k_rec k_refl k_nested k_all k_res k_lv
      g_auxs t_g0 t_g tmap family,
    nst.mapping.val[(nst.groups.val[g.val]'g.isLt).val]? = some (aux₀, occ) ∧
    SpineOf s.t.scope occ head p_args ∧
    termCell s.t.scope head.val = some (.Const container us) ∧
    rows container = some cd ∧
    cd.kind = .Inductive k_np k_ix k_cs k_rec k_refl k_nested k_all k_res k_lv ∧
    k_np.val ≤ p_args.length ∧
    g_auxs.val.length = k_all.val.length ∧
    (∀ (idx : Nat) j b_aux, k_all.val[idx]? = some j → g_auxs.val[idx]? = some b_aux →
      ∃ occ', nst.mapping.val[(nst.groups.val[g.val]'g.isLt).val + idx]? = some (b_aux, occ')) ∧
    (∀ j, j.val < arenaLen s.env.names →
      tmap j = zeroRankPrimaryMap k_all.val g_auxs.val j) ∧
    TermsPhysOK t_g0 ∧ TermsPrefix s.t t_g0 ∧
    TermsPhysOK t_g ∧ TermsPrefix t_g0 t_g ∧
    ZeroRankFamilyHandlesIn t_g family ∧
    (k_nested = 0#usize →
      ∃ famVec : alloc.vec.Vec _, famVec.val = family ∧
        inductive.Nested.zero_rank_ordinary_family nst s k_np
          (alloc.vec.Vec.deref k_all) (alloc.vec.Vec.deref g_auxs) = .ok (.Ok famVec)) ∧
    (k_nested ≠ 0#usize →
      ∃ (usS pArgsS : Slice U32), usS.val = UniverseArgs.toList us ∧ pArgsS.val = p_args ∧
        Nonempty (ZeroRankTemplateWitness nst { s with t := t_g0 } rows k_np
          (alloc.vec.Vec.deref k_all) (alloc.vec.Vec.deref g_auxs) usS pArgsS
          t_g tmap family)) ∧
    ∀ entry ∈ family,
      entry.2.1.val.length = entry.2.2.val.length ∧
      ∀ (cidx : Nat) tmpl_ty b_ctor,
        entry.2.1.val[cidx]? = some tmpl_ty → entry.2.2.val[cidx]? = some b_ctor →
        ∃ tDoms bDoms tMid bMid,
          tDoms.length = b_ctor.fields.val ∧ bDoms.length = b_ctor.fields.val ∧
          PeelsPis t_g.scope entry.1.val tmpl_ty tMid ∧ PeelsPiDomains t_g.scope tDoms tMid ∧
          PeelsPis t_g.scope nst.np.val b_ctor.d.ty bMid ∧ PeelsPiDomains t_g.scope bDoms bMid ∧
          ∀ (fidx : Nat) ti bi, tDoms[fidx]? = some ti → bDoms[fidx]? = some bi →
            ∀ roots, ZeroRankFieldScanRoots t_g.scope tmap ti bi roots →
              ∀ n (g' : Fin nst.groups.val.length),
                ZeroRankMentionsConst t_g.scope roots n → ZeroRankGroupOf nst n g' →
                pos g' < pos g

/-- `Nested.check_zero_rank_inner`: runs under name-blind `TermsPhysOK` (no `TermNamesIn`),
mutates only `s.t` (preserving `TermsMetaKept`), and on `.Ok ()` yields a strict group rank
`pos : Fin nst.groups.val.length → Nat` witnessing `ZeroRankGroupOK` for every group `g`. -/
theorem check_zero_rank_inner_terms_frame {nst : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (ht : TermsPhysOK s.t) (her : EnvRows s.env rows) (heh : EnvHandlesIn s.t rows)
    (hen : EnvNamesIn rows (arenaLen s.env.names))
    (hnst : NestedTermsWF nst s.t) (hnd : (nst.mapping.val.map Prod.fst).Nodup)
    (hcall : inductive.Nested.check_zero_rank_inner nst s = .ok (r, s')) :
    s' = { s with t := s'.t } ∧
    TermsPhysOK s'.t ∧ TermsPrefix s.t s'.t ∧ TermsMetaKept s.t s'.t ∧
    (r = .Ok () → ∃ pos : Fin nst.groups.val.length → Nat,
      ∀ g : Fin nst.groups.val.length, ZeroRankGroupOK nst s rows pos g) := by
  sorry

/-- Rewinding the name-blind scratch store to its checkpoint restores the entry term and level
cells and preserves the exact packed backing. -/
theorem zero_rank_rewind_restores_phys {s₀ s : parse.Input} {rows : U32 → Option env.Decl}
    {t_cp : term.TermsCheckpoint} {t₁ t' : term.Terms}
    (hp : RepStoreCore s rows) (hext : ArenasExtend s₀ s)
    (hcp : term.Terms.checkpoint s.t = .ok t_cp)
    (ht₁ : TermsPhysOK t₁) (hpre : TermsPrefix s.t t₁) (hmeta : TermsMetaKept s.t t₁)
    (hrew : term.Terms.rewind t₁ t_cp = .ok t') :
    let s' := { s with t := t' }
    TermsPhysOK t' ∧ TermNamesIn t' s.env.names ∧
    TermsPrefix s.t t' ∧ TermsPrefix t' s.t ∧
    ArenasExtend s₀ s' ∧ ArenasExtend s s' ∧ ArenasExtend s' s ∧
    RepStoreCore s' rows ∧ BlockPackedFrame s s' := by
  have within : t₁.scope.base_len.val ≤ termLen s.t.scope := by
    rw [hmeta.baseLen]
    exact hp.terms.store.terms.freeBounds.baseLen
  obtain ⟨terms, names, arenaEq, levelEq⟩ :=
    terms_rewind_phys_frame hp.terms hp.termNames ht₁ hpre within hcp hrew
  have grow := TermsPrefix.of_arenasEq (Layered.Check.TermsPrefix.refl s.t) arenaEq levelEq
  have back := TermsPrefix.of_arenasEq (Layered.Check.TermsPrefix.refl t') arenaEq.symm levelEq.symm
  have scratchKept : TermsBackingKept s.t t₁ :=
    ⟨hmeta.packedLeases, hmeta.extraLeases, hmeta.levelArgsLeases, hmeta.wideMasksLeases,
      hmeta.natsLeases, hmeta.strsLeases, hmeta.freeBoundsLeases,
      congrArg Option.isNone hmeta.packedFlat, congrArg Option.isNone hmeta.extraFlat,
      congrArg Option.isNone hmeta.levelArgsFlat, congrArg Option.isNone hmeta.wideMasksFlat,
      congrArg Option.isNone hmeta.natsFlat, congrArg Option.isNone hmeta.strsFlat,
      congrArg Option.isNone hmeta.freeBoundsFlat, hmeta.hintHeadsLeases, hmeta.hintPrevLeases,
      hmeta.hintsPacked, hmeta.baseLen, hmeta.levelsLeases, congrArg Option.isNone hmeta.levelsFlat,
      hmeta.mapLeases, congrArg Option.isNone hmeta.mapFlat, hmeta.hintBasesUnpacked⟩
  have kept := scratchKept.trans (terms_rewind_backing_kept hrew)
  have bases := terms_rewind_exact_bases hp.terms ht₁
    ⟨hmeta.packedFlat, hmeta.extraFlat, hmeta.levelArgsFlat, hmeta.wideMasksFlat, hmeta.natsFlat,
      hmeta.strsFlat, hmeta.freeBoundsFlat, hmeta.levelsFlat, hmeta.mapFlat⟩ hcp hrew
  have strs : StrsUtf8 s.t → StrsUtf8 t' := by
    intro valid i value read
    rw [arenaCell_eq_vals terms.store.terms.store.strs, arenaEq.strs,
      ← arenaCell_eq_vals hp.terms.store.terms.store.strs] at read
    exact valid i value read
  have forward := arenasExtend_terms_of_prefix hp.terms terms grow
  have reverse : ArenasExtend { s with t := t' } s :=
    arenasExtend_terms_of_prefix (s := { s with t := t' }) terms hp.terms back
  exact ⟨terms, names, grow, back, hext.trans forward, forward, reverse,
    hp.of_terms_growth terms names grow kept bases.2.2.2.2.2.2.2.2,
    BlockPackedFrame.of_terms_growth (s := s) hp.terms terms grow kept bases strs⟩

private theorem zero_rank_scan_fields (res : U32) :
    ∀ nst inp g out, inductive.Nested.check_zero_rank_loop nst inp res g = .ok out →
      out.1 = nst ∧ out.2.1 = inp := by
  partial_induct inductive.Nested.check_zero_rank_loop
  intro loop ih nst inp g out h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact ⟨rfl, rfl⟩)
    | exact ih _ _ _ _ h

/-- The zero-rank check restores the checkpointed term store and the common packed stage
on both verdicts. -/
theorem check_zero_rank_core_frame {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {nst : inductive.Nested} {res : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepStoreCore s rows) (hnst : NestedTermsWF nst s.t)
    (hnd : (nst.mapping.val.map Prod.fst).Nodup)
    (hcall : inductive.Nested.check_zero_rank nst s res = .ok (r, s')) :
    s' = { s with t := s'.t } ∧ ArenasExtend s s' ∧ ArenasExtend s' s ∧
    RepStoreCore s' rows ∧ BlockPackedFrame s s' := by
  unfold inductive.Nested.check_zero_rank at hcall
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  split at hcall
  · cases Result.ok_injective hcall
    exact ⟨rfl, ArenasExtend.refl _, ArenasExtend.refl _, hp, BlockPackedFrame.refl _⟩
  · obtain ⟨⟨found, base, nested⟩, scan, hcall⟩ := bind_eq_ok hcall
    obtain ⟨foundEq, baseEq⟩ := zero_rank_scan_fields _ _ _ _ _ scan
    dsimp only at foundEq baseEq
    subst found
    subst base
    let run : Result (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input) :=
      env.Environment.impl.names s.env >>= fun a =>
      verified_arena.Arena.len a >>= fun _ =>
      term.Terms.checkpoint s.t >>= fun cp =>
      inductive.Nested.check_zero_rank_inner nst s >>= fun (answer, scratch) =>
      term.Terms.rewind scratch.t cp >>= fun t =>
      .ok (answer, { scratch with t })
    change (if nested then run else Result.ok (.Ok (), s)) = .ok (r, s') at hcall
    split at hcall
    · change run = .ok (r, s') at hcall
      dsimp only [run] at hcall
      iterate 2 obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
      obtain ⟨cp, checkpoint, hcall⟩ := bind_eq_ok hcall
      obtain ⟨⟨answer, scratch⟩, inner, hcall⟩ := bind_eq_ok hcall
      obtain ⟨t, rewind, hcall⟩ := bind_eq_ok hcall
      obtain ⟨scratchEq, scratchTerms, pre, kept, _⟩ :=
        check_zero_rank_inner_terms_frame hp.terms hp.envRows hp.envHandles hp.envNames hnst hnd inner
      obtain ⟨_, _, _, _, _, grow, back, core, frame⟩ :=
        zero_rank_rewind_restores_phys hp (ArenasExtend.refl s) checkpoint scratchTerms pre kept rewind
      cases Result.ok_injective hcall
      rw [scratchEq]
      exact ⟨rfl, grow, back, core, frame⟩
    · cases Result.ok_injective hcall
      exact ⟨rfl, ArenasExtend.refl _, ArenasExtend.refl _, hp, BlockPackedFrame.refl _⟩

/-- Trigger condition for `check_zero_rank` (`inductive.rs:2489-2508`): `result` is not strictly
positive and at least one group's container row has `nested > 0`. -/
def ZeroRankTriggered (nst : inductive.Nested) (s : parse.Input) (rows : U32 → Option env.Decl)
    (result : U32) : Prop :=
  term.Terms.positive s.t result = .ok false ∧
  ∃ (g : Fin nst.groups.val.length), ∃ aux occ head args container ls cd
      p ix cs rec refl nstC all res lv,
    nst.mapping.val[(nst.groups.val[g.val]'g.isLt).val]? = some (aux, occ) ∧
    SpineOf s.t.scope occ head args ∧
    termCell s.t.scope head.val = some (.Const container ls) ∧
    rows container = some cd ∧
    cd.kind = .Inductive p ix cs rec refl nstC all res lv ∧
    0 < nstC.val

/-- Top-level Row N4 (`inductive.Nested.check_zero_rank`): short-circuits unless
`ZeroRankTriggered`; otherwise checkpoints `s.t`, runs `check_zero_rank_inner`, and rewinds `t`
back to `t_cp` on both `Ok` and `Err`. Always preserves `s' = { s with t := s'.t }`,
`ArenasExtend`, `RepPhysFailed`, and `IndFailCore`, and on `.Ok ()` yields `ZeroRankGroupOK`
whenever `ZeroRankTriggered` holds. -/
theorem check_zero_rank_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {rows : U32 → Option env.Decl} {nst : inductive.Nested} {result : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s) (hp : RepPhysFailed s rows)
    (hnst : NestedTermsWF nst s.t) (hnd : (nst.mapping.val.map Prod.fst).Nodup)
    (hres : result.val < arenaLen s.t.u.levels)
    (hcall : inductive.Nested.check_zero_rank nst s result = .ok (r, s')) :
    s' = { s with t := s'.t } ∧
    ArenasExtend s s' ∧ ArenasExtend s' s ∧
    RepPhysFailed s' rows ∧ IndFailCore s₀ k g ctr s' ∧
    (r = .Ok () → ZeroRankTriggered nst s rows result →
      ∃ pos : Fin nst.groups.val.length → Nat,
        ∀ grp : Fin nst.groups.val.length, ZeroRankGroupOK nst s rows pos grp) := by
  sorry

end Layered.Stateful
