import Layered.Stateful.Declare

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
  `nested_replace_uncached_terms_frame`, `nested_add_auxiliary_terms_frame`,
  `nested_replace_ctors_terms_frame`, `zero_rank_ordinary_family_spec`,
  `zero_rank_nested_family_spec`;
- Top-level `check_zero_rank_inner_terms_frame`, `zero_rank_rewind_restores_phys` (using
  `term.Terms.checkpoint` / `term.Terms.rewind`), and `check_zero_rank_frame`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Session Layered.Sim

namespace Layered.Stateful

/-! ### Shared handle/name well-formedness bundles for `inductive.{Ind,Ctor,Nested}` -/

/-- Expression and level handles of an `inductive.Ind` lie in range of `t`. -/
def IndHandlesIn (t : term.Terms) (ind : inductive.Ind) : Prop :=
  DeclHandlesIn t ind.d

/-- Name handles of an `inductive.Ind` (including `ctors` and `all`) lie below `nLen`. -/
def IndNamesIn (nLen : Nat) (ind : inductive.Ind) : Prop :=
  DeclNamesIn nLen ind.d ∧
  (∀ c ∈ ind.ctors.val, c.val < nLen) ∧
  (∀ a ∈ ind.all.val, a.val < nLen)

/-- Expression and level handles of an `inductive.Ctor` lie in range of `t`. -/
def CtorHandlesIn (t : term.Terms) (c : inductive.Ctor) : Prop :=
  DeclHandlesIn t c.d

/-- Name handles of an `inductive.Ctor` (including `induct`) lie below `nLen`. -/
def CtorNamesIn (nLen : Nat) (c : inductive.Ctor) : Prop :=
  DeclNamesIn nLen c.d ∧ c.induct.val < nLen

/-- Name-blind term/level well-formedness of an `inductive.Nested` state against `t`.
Holds for both ordinary nested discovery (`local_names = none`) and zero-rank template runs
(`local_names = some _`) where synthetic auxiliary names sit outside `env.names`. -/
structure NestedTermsWF (nst : inductive.Nested) (t : term.Terms) : Prop where
  locals : LocalsIn nst.locals t.scope
  params : ∀ p ∈ nst.params.val, p.val < termLen t.scope
  levels : ∀ l ∈ nst.levels.val, l.val < arenaLen t.u.levels
  inds : ∀ ind ∈ nst.inds.val, IndHandlesIn t ind
  ctors : ∀ c ∈ nst.ctors.val, CtorHandlesIn t c
  mapping : ∀ p ∈ nst.mapping.val, p.2.val < termLen t.scope
  groups : ∀ g ∈ nst.groups.val, g.val ≤ nst.mapping.val.length
  replaced : ∀ p ∈ nst.replaced.contents.entries,
    p.1.val < termLen t.scope ∧ p.2.val < termLen t.scope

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

/-- `collect_tmpl_ctor_tys`: filters `ctors` to those with `c.induct == induct` and projects `c.d.ty`. -/
theorem collect_tmpl_ctor_tys_spec {ctors : Slice inductive.Ctor} {induct : U32}
    {out : alloc.vec.Vec U32}
    (hcall : inductive.collect_tmpl_ctor_tys ctors induct = .ok out) :
    out.val = (ctors.val.filter (fun c => c.induct == induct)).map (fun c => c.d.ty) := by
  sorry

/-- `collect_block_ctors`: filters `ctors` to those with `c.induct == induct`. -/
theorem collect_block_ctors_spec {ctors : Slice inductive.Ctor} {induct : U32}
    {out : alloc.vec.Vec inductive.Ctor}
    (hcall : inductive.collect_block_ctors ctors induct = .ok out) :
    out.val = ctors.val.filter (fun c => c.induct == induct) := by
  sorry

/-- `find_nested_key`: linear search over `mapping` using `Terms.same_nested_key`. -/
theorem find_nested_key_spec {mapping : Slice (U32 × U32)} {t : term.Terms}
    {inst_occ : U32} {res : Option U32}
    (ht : TermsPhysOK t) (hinst : inst_occ.val < termLen t.scope)
    (hmap : ∀ p ∈ mapping.val, p.2.val < termLen t.scope)
    (hcall : inductive.find_nested_key mapping t inst_occ = .ok res) :
    (∀ aux, res = some aux →
      ∃ (i : Nat), ∃ cand_occ, mapping.val[i]? = some (aux, cand_occ) ∧
        term.Terms.same_nested_key t cand_occ inst_occ = .ok true) ∧
    (res = none →
      ∀ p ∈ mapping.val, term.Terms.same_nested_key t p.2 inst_occ = .ok false) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- N4.2: Kahn topological sort soundness for R4 (`check_zero_rank_inner` and `group_order`):
if `edges` over `0..ngroups` has no self-edge and Kahn's queue emits all `ngroups` vertices,
there exists a strict rank `pos : Fin ngroups → Nat` increasing along every edge `(g', g)`. -/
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

theorem zero_rank_kahn_order_sound {ngroups : Nat} {edges : List (Nat × Nat)}
    {order : List Nat}
    (_hnoSelf : ∀ e ∈ edges, e.1 ≠ e.2)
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
  sorry

/-- Non-value metadata of `term.Terms` preserved across term-building operations and required
to transport `InputUnpacked`, `freshBase`, and `Unleased` across `Terms.rewind` (Z1). -/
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

theorem TermsMetaKept.refl (t : term.Terms) : TermsMetaKept t t :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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
   h2.levelsLeases.trans h1.levelsLeases, h2.mapLeases.trans h1.mapLeases⟩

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
  sorry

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
  sorry

/-- Name-blind `Nested.add_auxiliary_ctor` frame when `nst.local_names.isSome` (template run):
mints synthetic constructor names via `fresh_local_name`, never touching `s.env`. -/
theorem nested_add_auxiliary_ctor_terms_frame {nst nst' : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {j aux cn : U32} {idx : Usize} {us params : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (ht : TermsPhysOK s.t) (her : EnvRows s.env rows) (heh : EnvHandlesIn s.t rows)
    (hnst : NestedTermsWF nst s.t) (hloc : nst.local_names.isSome)
    (hus : ∀ l ∈ us.val, l.val < arenaLen s.t.u.levels)
    (hps : ∀ p ∈ params.val, p.val < termLen s.t.scope)
    (hcall : inductive.Nested.add_auxiliary_ctor nst s j aux idx cn us params = .ok (r, nst', s')) :
    s' = { s with t := s'.t } ∧
    TermsPhysOK s'.t ∧ TermsPrefix s.t s'.t ∧ TermsMetaKept s.t s'.t ∧
    NestedTermsWF nst' s'.t ∧ nst'.local_names.isSome := by
  sorry

/-- Name-blind `Nested.add_auxiliary` frame when `nst.local_names.isSome` (template run):
never touches `s.env` and preserves `TermsPhysOK`, `TermsPrefix`, `TermsMetaKept`, and `NestedTermsWF`. -/
theorem nested_add_auxiliary_terms_frame {nst nst' : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {j : U32} {us params : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (ht : TermsPhysOK s.t) (her : EnvRows s.env rows) (heh : EnvHandlesIn s.t rows)
    (hnst : NestedTermsWF nst s.t) (hloc : nst.local_names.isSome)
    (hus : ∀ l ∈ us.val, l.val < arenaLen s.t.u.levels)
    (hps : ∀ p ∈ params.val, p.val < termLen s.t.scope)
    (hcall : inductive.Nested.add_auxiliary nst s j us params = .ok (r, nst', s')) :
    s' = { s with t := s'.t } ∧
    TermsPhysOK s'.t ∧ TermsPrefix s.t s'.t ∧ TermsMetaKept s.t s'.t ∧
    NestedTermsWF nst' s'.t ∧ nst'.local_names.isSome := by
  sorry

/-- Name-blind `Nested.replace_uncached` frame when `nst.local_names.isSome` (template run). -/
theorem nested_replace_uncached_terms_frame {nst nst' : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {e : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (ht : TermsPhysOK s.t) (her : EnvRows s.env rows) (heh : EnvHandlesIn s.t rows)
    (hnst : NestedTermsWF nst s.t) (hloc : nst.local_names.isSome)
    (he : e.val < termLen s.t.scope)
    (hcall : inductive.Nested.replace_uncached nst s e = .ok (r, nst', s')) :
    s' = { s with t := s'.t } ∧
    TermsPhysOK s'.t ∧ TermsPrefix s.t s'.t ∧ TermsMetaKept s.t s'.t ∧
    NestedTermsWF nst' s'.t ∧ nst'.local_names.isSome ∧
    ∀ e', r = .Ok e' → e'.val < termLen s'.t.scope := by
  sorry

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
  sorry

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
  sorry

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

/-- N4.3: Rewinding `t₁` to `t_cp` (taken at `s.t` via `term.Terms.checkpoint`, with
`TermsMetaKept s.t t₁`) discards every synthetic `local_names` scratch node allocated by
`check_zero_rank_inner` and restores full global `TermNamesIn`, `TermsPhysOK`, `RepPhysFailed`,
and `ArenasExtend` on both `Ok` and `Err`. -/
theorem zero_rank_rewind_restores_phys {s₀ s : parse.Input} {rows : U32 → Option env.Decl}
    {t_cp : term.TermsCheckpoint} {t₁ t' : term.Terms}
    (hp₀ : RepPhysFailed s₀ rows) (hp : RepPhysFailed s rows)
    (hext : ArenasExtend s₀ s)
    (hcp : term.Terms.checkpoint s.t = .ok t_cp)
    (ht₁ : TermsPhysOK t₁) (hpre : TermsPrefix s.t t₁) (hmeta : TermsMetaKept s.t t₁)
    (hrew : term.Terms.rewind t₁ t_cp = .ok t') :
    let s' := { s with t := t' }
    TermsPhysOK t' ∧ TermNamesIn t' s.env.names ∧
    TermsPrefix s.t t' ∧ TermsPrefix t' s.t ∧
    ArenasExtend s₀ s' ∧ ArenasExtend s s' ∧ ArenasExtend s' s ∧
    RepPhysFailed s' rows := by
  sorry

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
