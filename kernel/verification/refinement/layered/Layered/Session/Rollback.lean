import Layered.Session.Transactions
import Layered.Check.MapFlat

/-!
# The physical core across a rollback after its join

After the join, an owned rollback clears the queue and stores, freezes and rewinds the terms to the checkpoint's cells, forgets the fingerprint caches, restores the environment journal's snapshot and rolls back the module views. The restored input has the core of the saved checkpoint input, with one frame fewer.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-! ### Rolling back idle views -/

/-- A finite map whose lookups all fail has no entries. -/
theorem fm_entries_nil {K V : Type} [DecidableEq K] {c : KernelModel.FiniteMap K V} (h : ∀ k, fmLook c k = none) :
    c.entries = [] := by
  cases hc : c.entries with
  | nil => rfl
  | cons p ps =>
    have := h p.1
    simp [fmLook, hc] at this

theorem MapIdle.rollback {V : Type} {m m' : storage.Map U32 V} {k : Nat} (h : MapIdle m (k + 1))
    (hb : storage.Map.rollback U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      core.clone.CloneU32 m = Result.ok m') : MapIdle m' k := by
  have hj0 : Journaled m (List.replicate k (mapSnap m) ++ [mapSnap m]) := by
    rw [← List.replicate_succ']; exact h.2.2
  obtain ⟨hj, hs, hfl⟩ := journaled_rollback _ _ _ _ lawfulKey_u32 hj0 hb
  have ho : overlay m' = overlay m := congrArg Prod.fst hs
  have hl : m'.len = m.len := congrArg Prod.snd hs
  have hget : ∀ n, lookupU32Key m' n = lookupU32Key m n := fun n =>
    map_get_snap _ _ _ _ _ _ (B := core.borrow.Borrow.Blanket U32) (fun _ => rfl) lawfulEq_u32 ho hfl n
  refine ⟨?_, fun n => by rw [hget]; exact h.2.1 n, by rw [hs]; exact hj⟩
  have h0 := h.1
  unfold mapLen storage.Map.impl.len at h0 ⊢
  rw [hfl]
  cases hf : m.flat with
  | some _ =>
    simp only [hf, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
    rw [hl]; exact h0
  | none =>
    simp only [hf, core.option.Option.is_none, Option.isNone_none, ↓reduceIte,
      std.collections.hash.map.HashMap.len] at h0 ⊢
    have hlen0 : m.«local».contents.entries = [] := by
      have := congrArg UScalar.val (Result.ok_injective h0)
      simpa using this
    have hlk : fmLook m'.«local».contents = fmLook m.«local».contents := congrArg Prod.fst ho
    have hnil : m'.«local».contents.entries = [] := by
      apply fm_entries_nil
      intro q
      rw [hlk]
      simp [fmLook, hlen0]
    simp only [hnil, List.length_nil]
    rfl

theorem owner_rollback_idle {o o' : storage.packed.OwnerMap} {u : storage.packed.OwnerUndo} {k : Nat}
    (hu : o.undo = some u) (he : u.entries.val = []) (hc : u.checkpoints.val = List.replicate (k + 1) (0#usize, 0#usize))
    (h : storage.packed.OwnerMap.rollback o = Result.ok o') :
    o'.base = o.base ∧ o'.«local» = o.«local» ∧ o'.len = 0#usize ∧
      match o'.undo with
      | none => k = 0
      | some u' => 0 < k ∧ u'.entries.val = [] ∧ u'.checkpoints.val = List.replicate k (0#usize, 0#usize) := by
  unfold storage.packed.OwnerMap.rollback at h
  rw [hu] at h
  simp only at h
  obtain ⟨⟨o1, v⟩, hp, h⟩ := bind_eq_ok h
  obtain ⟨hv, ho1⟩ := vec_pop_last hp
  rw [hc, List.replicate_succ', List.getLast?_concat] at ho1
  rw [hc, List.replicate_succ', List.dropLast_concat] at hv
  subst ho1
  obtain ⟨⟨mk, oldLen⟩, hexp, h⟩ := bind_eq_ok h
  simp only [core.option.Option.expect, ofOption] at hexp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hexp).symm
  obtain ⟨⟨hm, ou⟩, hl, h⟩ := bind_eq_ok h
  rw [storage.packed.OwnerMap.rollback_loop.eq_def] at hl
  simp only [alloc.vec.Vec.len, he] at hl
  have hlt : ¬ (Usize.ofNatCore ([] : List (U32 × Option (U32 × U32))).length (by simp) > 0#usize) := by
    simp
  simp only [List.length_nil] at hl
  split at hl
  · rename_i hgt; exact absurd hgt (by simp)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hl)
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    simp only [alloc.vec.Vec.is_empty] at hb
    cases Result.ok_injective hb
    split at h
    · rename_i hemp
      cases Result.ok_injective h
      refine ⟨rfl, rfl, rfl, ?_⟩
      simp only [hv, List.isEmpty_iff, List.replicate_eq_nil_iff] at hemp
      exact hemp
    · rename_i hemp
      cases Result.ok_injective h
      refine ⟨rfl, rfl, rfl, ?_, he, hv⟩
      simp only [hv, List.isEmpty_iff, List.replicate_eq_nil_iff] at hemp
      omega

/-- Rolling back idle views to a mark outside any module drops one empty checkpoint. -/
theorem ViewsIdle.rollback {inp : parse.Input} {k : Nat} {t : term.Terms} {ev : env.Environment}
    {mark : parse.views.ViewsMark} {mv : parse.views.ModuleViews} (h : ViewsIdle inp (k + 1)) (hm : mark.current = none)
    (hb : parse.views.ModuleViews.rollback inp.views t ev mark = Result.ok mv) :
    ViewsIdle { inp with views := mv } k := by
  unfold parse.views.ModuleViews.rollback at hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨om, hom, hb⟩ := bind_eq_ok hb
  obtain ⟨m3, hm3, hb⟩ := bind_eq_ok hb
  obtain ⟨m4, hm4, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨⟨v1, v2⟩, hv12, hb⟩ := bind_eq_ok hb
  have hpd : v2.val = [] := by
    split at hv12
    · obtain ⟨_, _, hv12⟩ := bind_eq_ok hv12
      obtain ⟨v4, hv4, hv12⟩ := bind_eq_ok hv12
      cases Result.ok_injective hv12
      unfold alloc.vec.Vec.clear at hv4
      cases Result.ok_injective hv4
      rfl
    · cases Result.ok_injective hv12
      exact h.partialDefs
  obtain ⟨self1, hcv, hb⟩ := bind_eq_ok hb
  have hlocal : mapLen inp.views.«local» = Result.ok 0#usize := h.localMap.1
  have hminted : mapLen inp.views.minted = Result.ok 0#usize := h.minted.1
  unfold parse.views.ModuleViews.clear_view at hcv
  simp only [hlocal, hminted, bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hcv
  obtain ⟨md, hmd, hcv⟩ := bind_eq_ok hcv
  obtain ⟨_, mintedAt, hcv⟩ := bind_eq_ok hcv
  cases Result.ok_injective hcv
  simp only [hm, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hb
  cases Result.ok_injective hb
  obtain ⟨mintedEmpty, -⟩ := mapEmpty_default mintedAt
  obtain ⟨hmdE, -⟩ := mapEmpty_default hmd
  have hou := h.ownerUndo
  cases hu : inp.views.owners.undo with
  | none =>
    rw [hu] at hou
    omega
  | some u =>
    rw [hu] at hou
    obtain ⟨-, he, hc⟩ := hou
    obtain ⟨hob, hol, holen, hundo⟩ := owner_rollback_idle hu he hc hom
    exact ⟨h.root, rfl, ⟨hmdE.len, hmdE.get⟩, ⟨mintedEmpty.len, mintedEmpty.get⟩, h.copies.rollback hm3, h.copyOf.rollback hm4,
      by rw [hob]; exact h.ownerBase, by rw [hol]; exact h.ownerEntries, holen,
      owner_idle_len (by rw [hob]; exact h.ownerBase) (by rw [hol]; exact h.ownerEntries),
      owner_idle_get (by rw [hob]; exact h.ownerBase) (by rw [hol]; exact h.ownerEntries), hpd, hundo⟩

/-! ### The restored input -/

/-- The input a rollback restores has the core of the saved checkpoint input, with one frame fewer. -/
theorem InputCore.restore (hArc : ArcGetMutLaw) {self1 inpC inp' : parse.Input} {rows rowsC : U32 → Option env.Decl}
    {k : Nat} {cp : parse.transaction.Checkpoint} {snaps : List env.Environment} {e0 e : env.Environment}
    {t t1 : term.Terms} {f : declaration.identical.Fingerprints} {mv : parse.views.ModuleViews}
    (hc : InputCore self1 rows (k + 1)) (hj : EnvJournaled self1.env (snaps ++ [e0]))
    (hcC : InputCore inpC rowsC (k + 1)) (hagC : EnvAgrees inpC.env e0)
    (hcpT : term.Terms.checkpoint inpC.t = Result.ok cp.terms) (hnames : cp.names.val = arenaLen inpC.env.names)
    (hpN : arenaVals inpC.t.scope.nodes <+: arenaVals self1.t.scope.nodes)
    (hpM : arenaVals inpC.t.scope.«meta» <+: arenaVals self1.t.scope.«meta»)
    (hpL : arenaVals inpC.t.u.levels <+: arenaVals self1.t.u.levels)
    (hcur : cp.views.current = none)
    (hfr : term.Terms.freeze self1.t = Result.ok t) (hrw : term.Terms.rewind t cp.terms = Result.ok t1)
    (he : env.Environment.rollback_transaction self1.env cp.names = Result.ok e)
    (hf : declaration.identical.Fingerprints.Insts.CoreDefaultDefault.default = Result.ok f)
    (hmv : parse.views.ModuleViews.rollback self1.views t1 e cp.views = Result.ok mv)
    (ht : inp'.t = t1) (hev : inp'.env = e) (hvw : inp'.views = mv) (hrt : inp'.root = self1.root)
    (hfp : inp'.fingerprints = f) : InputCore inp' rowsC k := by
  obtain ⟨hokT, hlwT, -, hcNT, hcMT, hcLT, -, -, -, -, -⟩ :=
    terms_freeze_ok hc.store hc.levels hc.inst (fun x o back hx => hArc x o back hx) hfr
  have hvN : arenaVals t.scope.nodes = arenaVals self1.t.scope.nodes :=
    arenaVals_eq_of_cells hc.store.terms.nodesWF hokT.terms.nodesWF hcNT
  have hvM : arenaVals t.scope.«meta» = arenaVals self1.t.scope.«meta» :=
    arenaVals_eq_of_cells hc.store.terms.metasWF hokT.terms.metasWF hcMT
  have hvL : arenaVals t.u.levels = arenaVals self1.t.u.levels :=
    arenaVals_eq_of_cells hc.levels.mem hlwT.mem hcLT
  obtain ⟨hmN, hmL⟩ := terms_checkpoint_spec hcC.store.terms.nodesWF hcC.levels.mem hcpT
  obtain ⟨hok1, hlw1, hinst1, hrN, -, hrL⟩ :=
    terms_rewind_restores hArc.base hcC.store hcC.levels hokT hlwT (hvN ▸ hpN) (hvM ▸ hpM) (hvL ▸ hpL) hmN hmL hrw
  have hcN : ∀ i, arenaCell t1.scope.nodes i = arenaCell inpC.t.scope.nodes i := fun i => by
    rw [arenaCell_eq_vals hok1.terms.nodesWF, arenaCell_eq_vals hcC.store.terms.nodesWF, hrN]
  have hcL : ∀ i, arenaCell t1.u.levels i = arenaCell inpC.t.u.levels i := fun i => by
    rw [arenaCell_eq_vals hlw1.mem, arenaCell_eq_vals hcC.levels.mem, hrL]
  have hlL : arenaLen t1.u.levels = arenaLen inpC.t.u.levels := by
    rw [← arenaVals_length hlw1.mem, ← arenaVals_length hcC.levels.mem, hrL]
  have hmapF : t1.u.map.base.flat = none := by
    rw [terms_rewind_map_flat hArc hrw, terms_freeze_map_flat hArc hfr]
    exact hc.unpacked.2.2.2.1
  have hntC := hcC.keys.tables
  have hlenN : (arenaVals e0.names).length = arenaLen inpC.env.names := by
    rw [← hagC.2.2.2.2.2.2.1, arenaVals_length hntC.1]
  have hlenK : (arenaVals e0.name_keys).length = arenaLen inpC.env.names := by
    rw [← hagC.2.2.2.2.2.2.2, arenaVals_length hntC.2.1, hntC.2.2.1]
  have hn1 : cp.names.val = (arenaVals e0.names).length := by rw [hlenN]; exact hnames
  have hn2 : cp.names.val = (arenaVals e0.name_keys).length := by rw [hlenK]; exact hnames
  obtain ⟨-, hag, hwN, hwK, hcache⟩ := env_rollback_journaled hArc hj hc.keys.tables.1 hc.keys.tables.2.1 hn1 hn2 he
  have hE := hcC.envAgree (ev' := e) (hag.trans hagC.symm) (.inl hcache) hwN hwK
  have hv := ViewsIdle.rollback hc.views hcur hmv
  obtain ⟨-, -, -, -, u5, u6, u7, u8, u9⟩ := hE.unpacked
  subst ht hev hvw hfp
  exact
    { rows := hE.rows
      partialShape := hE.partialShape
      keys := hE.keys
      store := hok1
      levels := hlw1
      inst := hinst1
      unpacked := ⟨hok1.terms.nodesWF.unpacked, hok1.terms.metasWF.unpacked, hlw1.mem.unpacked, hmapF,
        u5, u6, u7, u8, u9⟩
      views := hv.congr rfl hrt
      fingerprints := FingerprintsValidFor.empty hf }

/-- After the join, an owned rollback restores the core of the saved checkpoint input with one frame fewer. -/
theorem InputCore.rollbackAfterJoin (hArc : ArcGetMutLaw)
    {inp self1 inp' inpC : parse.Input} {rows rowsC : U32 → Option env.Decl} {k : Nat}
    {cp : parse.transaction.Checkpoint} {snaps : List env.Environment} {e0 : env.Environment}
    {r r1 : core.result.Result Unit (error_ast.Error error.Diagnostic)} {x : Unit}
    (hown : parse.transaction.Input.owns_checkpoint inp cp = Result.ok (.Ok x))
    (hfin : parse.Input.finish inp = Result.ok (r1, self1))
    (hc : InputCore self1 rows (k + 1)) (hj : EnvJournaled self1.env (snaps ++ [e0]))
    (hcC : InputCore inpC rowsC (k + 1)) (hagC : EnvAgrees inpC.env e0)
    (hcpT : term.Terms.checkpoint inpC.t = Result.ok cp.terms) (hnames : cp.names.val = arenaLen inpC.env.names)
    (hpN : arenaVals inpC.t.scope.nodes <+: arenaVals self1.t.scope.nodes)
    (hpM : arenaVals inpC.t.scope.«meta» <+: arenaVals self1.t.scope.«meta»)
    (hpL : arenaVals inpC.t.u.levels <+: arenaVals self1.t.u.levels)
    (hcur : cp.views.current = none)
    (h : parse.transaction.Input.rollback inp cp = Result.ok (r, inp')) :
    InputCore inp' rowsC k := by
  unfold parse.transaction.Input.rollback at h
  rw [hown] at h
  simp only [bind_ok] at h
  obtain ⟨⟨_, self1'⟩, hfin', h⟩ := bind_eq_ok h
  obtain ⟨-, hs1⟩ := Prod.mk.inj (Result.ok_injective (hfin'.symm.trans hfin))
  subst self1'
  obtain ⟨v, _, h⟩ := bind_eq_ok h
  obtain ⟨self2, hcl, h⟩ := bind_eq_ok h
  obtain ⟨t, hfr, h⟩ := bind_eq_ok h
  obtain ⟨t1, hrw, h⟩ := bind_eq_ok h
  obtain ⟨self3, hff, h⟩ := bind_eq_ok h
  obtain ⟨e, he, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨mv, hmv, h⟩ := bind_eq_ok h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold parse.transaction.Input.clear_checking_stores at hcl
  obtain ⟨_, _, hcl⟩ := bind_eq_ok hcl
  obtain ⟨_, _, hcl⟩ := bind_eq_ok hcl
  cases Result.ok_injective hcl
  unfold declaration.identical.Input.forget_fingerprints at hff
  obtain ⟨f, hf, hff⟩ := bind_eq_ok hff
  cases Result.ok_injective hff
  exact InputCore.restore hArc hc hj hcC hagC hcpT hnames hpN hpM hpL hcur hfr hrw he hf hmv rfl rfl rfl rfl rfl

end Layered.Session
