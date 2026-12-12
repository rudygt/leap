import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.CoreBodiesA1

/-!
# Batch A1 Spine Application (`apply_many`, `apply_spine`)

Proves:
- Shared `Derives` spine helpers (`applySpine_append`, `applySpine_neutral_append`)
  and `LocalOrigin` join helpers (`origin_join_refines`, `origin_joinList_refines`),
- Standalone `apply_many_loop0_loop0_spec` for the lambda prefix (via `partial_induct`),
- `Proof.Core` step theorems: `apply_many_loop_step`, `apply_many_step`, `apply_spine_step`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

/-! ### 1. Shared `Derives` Spine and `LocalOrigin` Helpers -/

theorem Derives.applySpine_append {W : World} {Δ : Ctx} {f mid r : CVal} {xs ys : List CVal}
    (h1 : Derives W Δ (.applySpine f xs mid))
    (h2 : Derives W Δ (.applySpine mid ys r)) :
    Derives W Δ (.applySpine f (xs ++ ys) r) := by
  induction xs generalizing f with
  | nil =>
    cases h1
    exact h2
  | cons a xs ih =>
    cases h1 with
    | applySpineCons happ hrest =>
      exact .applySpineCons happ (ih hrest)

theorem NeutralApplication.of_nonempty {W : World} {ch : CHead} {args : List CVal} {a : CVal}
    (hne : args ≠ []) : NeutralApplication W ch args a :=
  ⟨fun ⟨_, _, _, _, _, hnil, _⟩ => hne hnil,
   fun _ _ _ _ hnil _ => absurd hnil hne⟩

theorem Derives.applySpine_neutral_append {W : World} {Δ : Ctx} {ch : CHead}
    {base xs : List CVal}
    (hna : ∀ a0 rest, xs = a0 :: rest → NeutralApplication W ch base a0) :
    Derives W Δ (.applySpine (.neutral ch base) xs (.neutral ch (base ++ xs))) := by
  cases xs with
  | nil =>
    simpa using (Derives.applySpineNil (W := W) (Δ := Δ) (f := .neutral ch base))
  | cons a0 rest =>
    have hstep : Derives W Δ (.apply (.neutral ch base) a0 (.neutral ch (base ++ [a0]))) :=
      .neutralApp (hna a0 rest rfl)
    have hrest : ∀ (b : List CVal), b ≠ [] →
        Derives W Δ (.applySpine (.neutral ch b) rest (.neutral ch (b ++ rest))) := by
      clear hna hstep
      induction rest with
      | nil =>
        intro b _
        simpa using (Derives.applySpineNil (W := W) (Δ := Δ) (f := .neutral ch b))
      | cons x xs ih =>
        intro b hb
        have h1 : Derives W Δ (.apply (.neutral ch b) x (.neutral ch (b ++ [x]))) :=
          .neutralApp (NeutralApplication.of_nonempty hb)
        have h2 := ih (b ++ [x]) (by simp)
        rw [List.append_assoc, List.singleton_append] at h2
        exact .applySpineCons h1 h2
    have htail := hrest (base ++ [a0]) (by simp)
    rw [List.append_assoc, List.singleton_append] at htail
    exact .applySpineCons hstep htail

private theorem slice_index_usize_eq' {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  have hlt : i.val < s.val.length := by
    unfold Slice.index_usize at h
    cases hg : s.val[i.val]? with
    | none => simp [hg] at h
    | some _ => exact (List.getElem?_eq_some_iff.mp hg).1
  have hsp := Slice.index_usize_spec s i hlt
  rw [h, WP.spec_ok] at hsp
  rw [List.getElem?_eq_getElem hlt, ← hsp]

private theorem usize_add_one_val {α : Type} {args : Slice α} {i i' : Usize} {v : α}
    (h : lift (Usize.wrapping_add i 1#usize) = ok i') (hentry : args.val[i.val]? = some v) :
    i'.val = i.val + 1 := by
  rw [← Result.ok_injective h]
  exact Leap.Refinement.Models.usize_wrapping_succ_val i
    (List.getElem?_eq_some_iff.mp hentry).1 args.property

private theorem forall₂_getElem_some' {α β : Type} {P : α → β → Prop} :
    ∀ {xs : List α} {ys : List β} {k : Nat} {x : α},
      List.Forall₂ P xs ys → xs[k]? = some x → ∃ y, ys[k]? = some y ∧ P x y
  | [], [], _, _, .nil, h => by simp at h
  | x0 :: xs, y0 :: ys, 0, x, .cons hp _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; exact ⟨y0, rfl, hp⟩
  | _ :: xs, _ :: ys, k + 1, x, .cons _ hrest, h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    exact forall₂_getElem_some' hrest h

private theorem drop_eq_cons_of_getElem? {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : xs.drop i = x :: xs.drop (i + 1) := by
  have hlt : i < xs.length := (List.getElem?_eq_some_iff.mp h).1
  have hx : xs[i] = x := by
    rw [List.getElem?_eq_getElem hlt] at h; exact Option.some.inj h
  rw [List.drop_eq_getElem_cons hlt, hx]

private theorem take_drop_succ_cons {α : Type} {xs : List α} {i next : Nat} {x : α}
    (hget : xs[i]? = some x) (hle : i + 1 ≤ next) :
    (xs.drop i).take (next - i) = x :: (xs.drop (i + 1)).take (next - (i + 1)) := by
  rw [drop_eq_cons_of_getElem? hget]
  have hsub : next - i = (next - (i + 1)) + 1 := by omega
  rw [hsub, List.take_succ_cons]

private theorem drop_split_take_drop {α : Type} (xs : List α) (i next : Nat) (hle : i ≤ next) :
    xs.drop i = (xs.drop i).take (next - i) ++ xs.drop next := by
  have h1 := (List.take_append_drop (next - i) (xs.drop i)).symm
  rw [List.drop_drop, Nat.add_sub_cancel' hle] at h1
  exact h1

private theorem forall₂_drop {α β : Type} {P : α → β → Prop} :
    ∀ {xs : List α} {ys : List β} (n : Nat),
      List.Forall₂ P xs ys → List.Forall₂ P (xs.drop n) (ys.drop n)
  | xs, ys, 0, h => by simpa using h
  | [], [], _ + 1, .nil => .nil
  | _ :: _, _ :: _, n + 1, .cons _ h => forall₂_drop n h

private theorem slice_index_range_from_val {α : Type} {s s1 : Slice α} {i : Usize}
    (h : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice α) s { start := i } = ok s1) :
    s1.val = s.val.drop i.val := by
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeFromUsizeSlice
    core.slice.index.SliceIndexRangeFromUsizeSlice.index at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    simp [Slice.drop]
  · simp at h

private theorem view_nat_value_none' {en : nbe.Engine} {vw : nbe.View} {v : nbe.V} {a : CVal}
    (hvw : nbe.Engine.view en = ok vw) (hread : ReadsVal (EngineRd en) v a)
    (hnat : nbe.View.nat_value vw v = ok none) :
    ∀ k, a ≠ .nat k := by
  unfold nbe.View.nat_value at hnat
  obtain ⟨v1, hv1, hnat⟩ := bind_eq_ok hnat
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  cases v1 with
  | Nat _ =>
    simp only [lift, bind_ok] at hnat
    obtain ⟨_, _, hnat⟩ := bind_eq_ok hnat
    cases Result.ok_injective hnat
  | «Sort» _ | Str _ | Neutral _ _ | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | Unused =>
    intro k hEq; subst hEq
    cases hread with
    | nat hv _ => rw [hsv] at hv; cases hv

private theorem option_u32_eq_iff' {x y : Option U32} {b : Bool}
    (h : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32 x y = ok b) :
    b = true ↔ x = y := by
  unfold core.option.Option.Insts.CoreCmpPartialEqOption.eq at h
  cases x <;> cases y <;> simp at h
  · subst h; simp
  · subst h; simp
  · subst h; simp
  · cases h; simp

/-! ### 2. `apply_many_loop0_loop0`: the lambda prefix entered by `apply_many` -/

private theorem slice_index_range_val {α : Type} {s s1 : Slice α} {i j : Usize}
    (h : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice α) s { start := i, «end» := j } = ok s1) :
    s1.val = (s.val.drop i.val).take (j.val - i.val) := by
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
    core.slice.index.SliceIndexRangeUsizeSlice.index at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    simp [Slice.from_val, List.slice]
  · simp at h

private theorem pushArgs_below {k : Nat} :
    ∀ {σ : CEnv} {as_ : List CVal}, σ.Below k → (∀ a ∈ as_, a.Below k) → (pushArgs σ as_).Below k
  | _, [], hσ, _ => hσ
  | _, a :: as_, hσ, has =>
    pushArgs_below (as_ := as_) (CEnv.Below.push hσ (has a (List.mem_cons_self ..)))
      (fun x hx => has x (List.mem_cons_of_mem _ hx))

private theorem packedKind_ne_false' {k k' : scope_backend.PackedKind}
    (h : core.cmp.PartialEq.ne.trait_default scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind
      k k' = ok false) : k = k' := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  cases c with
  | true =>
    change scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq k k' = ok true at hc
    unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at hc
    have := Result.ok_injective hc
    cases k <;> cases k' <;> first | rfl | exact absurd this (by decide)
  | false => simp at h

/-- The inner loop walks `Lam` cells from `body2` while arguments remain: evaluating the reached
body under the arguments it consumed is applying the evaluated `body2` to them. -/
theorem apply_many_loop0_loop0_spec {W : World} (args : Slice nbe.V) :
    ∀ (e : nbe.Engine) (f : nbe.V) (i : Usize) (i1 : U32) (env1 : nbe.EnvId) (body : U32)
      (env2 : nbe.EnvId) (body1 : U32) (i2 : Usize) (body2 : U32) (e1 : env.Environment)
      (c : synthetic.Context) (res : nbe.Engine × Usize × U32),
      nbe.Engine.apply_many_loop0_loop0 args e f i i1 env1 body env2 body1 i2 body2 e1 c = ok res →
      ∀ {G Δ}, Inv W G Δ e →
      res.1 = e ∧ i.val ≤ res.2.1.val ∧ (i.val ≤ args.val.length → res.2.1.val ≤ args.val.length) ∧
      (HasFree W res.2.2 → HasFree W body2) ∧
      ∀ Δ' (σ : CEnv) (as_ : List CVal) (r0 : CVal), as_.length = res.2.1.val - i.val →
        Derives W Δ' (.eval (pushArgs σ as_) res.2.2 r0) →
        ∃ v0, Derives W Δ' (.eval σ body2 v0) ∧ Derives W Δ' (.applySpine v0 as_ r0) := by
  partial_induct nbe.Engine.apply_many_loop0_loop0
  intro fn ih e f i i1 env1 body env2 body1 i2 body2 e1 c res h G Δ hinv
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inl _ =>
    cases Result.ok_injective h
    refine ⟨rfl, Nat.le_refl _, id, id, fun Δ' σ as_ r0 hlen hev => ?_⟩
    have has : as_ = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst has
    exact ⟨r0, hev, .applySpineNil⟩
  | inr t =>
    split at hs
    · rename_i hlt
      have hilt : i.val < args.val.length := hlt
      obtain ⟨vw, hvw, hs⟩ := bind_eq_ok hs
      obtain ⟨p, hp, hs⟩ := bind_eq_ok hs
      obtain ⟨pk, hpk, hs⟩ := bind_eq_ok hs
      have hpkEq : pk = p.kind := (Result.ok_injective hpk).symm
      obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
      cases b with
      | true => simp at hs
      | false =>
        have hkind : p.kind = .Lam := hpkEq ▸ packedKind_ne_false' hb
        simp only [Bool.false_eq_true, ↓reduceIte] at hs
        obtain ⟨⟨d0, cur⟩, hbin, hs⟩ := bind_eq_ok hs
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbin).symm
        obtain ⟨i4, hi4, hs⟩ := bind_eq_ok hs
        have hi4Val : i4.val = i.val + 1 := by
          rw [← Result.ok_injective hi4]
          exact Leap.Refinement.Models.usize_wrapping_succ_val i hilt args.property
        obtain rfl := Sum.inr.inj (Result.ok_injective hs)
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        obtain ⟨n, hWn, -, -, -, -, -, hL, -⟩ := hinv.world.packed vw body2 p hvw hp
        have hnode : W.node body2 = some (.Lam p.a p.b) := hL hkind ▸ hWn
        obtain ⟨hres1, hge, hle, hfree, hder⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h hinv
        refine ⟨hres1, by omega, fun _ => hle (by omega), fun hf => .lamB hnode (hfree hf), ?_⟩
        intro Δ' σ as_ r0 hlen hev
        cases as_ with
        | nil => simp at hlen; omega
        | cons a as' =>
          obtain ⟨v1, hev1, hsp1⟩ := hder Δ' (σ.push a) as' r0 (by simp at hlen; omega) hev
          exact ⟨.lam p.a σ p.b, .lam hnode ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl _),
            .applySpineCons (.beta hev1) hsp1⟩
    · cases Result.ok_injective hs

/-! ### 3. `apply_many_loop0`, `apply_many`, `apply_spine` -/

private def ApplyManyResult (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (args : Slice nbe.V) (f : nbe.V) (i : Usize) (vf : CVal) (argCodes : List CVal)
    (r : core.result.Result nbe.V nbe.Fail) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err f => FailureIn W G' Δ en' f
    | .Ok out =>
      ∃ vr, ReadsVal (EngineRd en') out vr ∧
        ScopedBy (fun k => vf.Below k ∧ ∀ a ∈ argCodes.drop i.val, a.Below k) vr ∧
        UsableBy ((G.handles.val f).join (LocalOrigin.joinList ((args.val.drop i.val).map G.handles.val)))
          (G'.handles.val out) ∧
        Evidence W G'.locals
          ((G.handles.val f).join (LocalOrigin.joinList ((args.val.drop i.val).map G.handles.val)))
          (.applySpine vf (argCodes.drop i.val) vr)

private theorem apply_many_neutral_ok {W G Δ} {en en' : nbe.Engine}
    {args : Slice nbe.V} {f : nbe.V} {i : Usize} {hd : nbe.Head} {sp : U32}
    {ch : CHead} {base argCodes : List CVal} {bvs : List nbe.V}
    {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en)
    (hsv : (EngineRd en).slotVal f = some (.Neutral hd sp))
    (hh : Reads (EngineRd en) .head hd ch)
    (hspR : Reads (EngineRd en) .spine sp base)
    (hbvs : SpineHandles (EngineRd en) sp bvs)
    (hargs : List.Forall₂ (ReadsVal (EngineRd en)) args.val argCodes)
    (hallowF : (G.handles.val f).Allows Δ)
    (hallowArgs : ∀ u ∈ args.val.drop i.val, (G.handles.val u).Allows Δ)
    (hna : ∀ a0 rest, argCodes.drop i.val = a0 :: rest → NeutralApplication W ch base a0)
    (h : (do
      let s1 ← core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice nbe.V) args { start := i }
      let (v2, self1) ← nbe.Engine.neutral_apply_slice en hd sp s1
      ok (core.result.Result.Ok v2, self1)) = ok (r, en')) :
    ApplyManyResult W G Δ en en' args f i (.neutral ch base) argCodes r := by
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  obtain ⟨⟨v2, self1⟩, hnas, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have hs1Val : s1.val = args.val.drop i.val := slice_index_range_from_val hs1
  have hextra : List.Forall₂ (ReadsVal (EngineRd en)) s1.val (argCodes.drop i.val) := by
    rw [hs1Val]; exact forall₂_drop i.val hargs
  have ⟨hGfEq, hargUs⟩ := hinv.neuOrigin f hd sp bvs hsv hbvs
  have hdropAllow : (LocalOrigin.joinList ((args.val.drop i.val).map G.handles.val)).Allows Δ :=
    origin_joinList_allows (fun x hx => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact hallowArgs u hu)
  have hfa := LocalOrigin.join_allows_refines hallowF hdropAllow
  have hjoinEq :
      ((headOrigin G (EngineRd en) hd).join (LocalOrigin.joinList (bvs.map G.handles.val))).join
        (LocalOrigin.joinList (s1.val.map G.handles.val)) =
      (G.handles.val f).join (LocalOrigin.joinList ((args.val.drop i.val).map G.handles.val)) := by
    rw [← hGfEq, hs1Val]
  have hcompat : ∀ u ∈ bvs ++ s1.val,
      UsableBy (((headOrigin G (EngineRd en) hd).join (LocalOrigin.joinList (bvs.map G.handles.val))).join
        (LocalOrigin.joinList (s1.val.map G.handles.val)))
        (G.handles.val u) := by
    rw [hjoinEq]
    intro u hu
    rcases List.mem_append.mp hu with hub | hus
    · exact (hargUs u hub).trans hfa.2.1
    · rw [hs1Val] at hus
      have hmem : G.handles.val u ∈ (args.val.drop i.val).map G.handles.val :=
        List.mem_map_of_mem hus
      have hall : ∀ y ∈ (args.val.drop i.val).map G.handles.val, y.Allows Δ := by
        intro y hy; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy; exact hallowArgs w hw
      exact (origin_mem_joinList_refines hmem hall).trans hfa.2.2
  obtain ⟨G', hp, hreadV2, hGv2⟩ := Inv.of_neutral_apply_slice hinv hh hspR hbvs hextra
    (fun n ls c hh' => hinv.valsClass f hd sp n ls c hsv hh') hcompat hnas
  rw [hjoinEq] at hGv2
  refine ⟨G', hp, .neutral ch (base ++ argCodes.drop i.val), hreadV2, ?_, ?_,
    fun _ _ _ => Derives.applySpine_neutral_append hna⟩
  · intro k ⟨hfB, haB⟩
    cases hfB with
    | neutral hhB hbaseB =>
      refine .neutral hhB (fun x hx => ?_)
      rcases List.mem_append.mp hx with hx | hx
      · exact hbaseB x hx
      · exact haB x hx
  · rw [hGv2]; exact LocalOrigin.Refines.refl _

theorem apply_many_loop_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ApplyManyLoopSpec W (Proof.Core.apply_many_loop0 (Proof.Core.body fs)) := by
  rw [Proof.Core.apply_many_loop0.eq_body]
  intro G Δ en en' args f i e1 c1 vf argCodes r hinv hreadF hargs hi hbelF hbelArgs hallowF hallowArgs h
  core_opaque dsimp only [Proof.Core.apply_many_loop0.body] at h
  have hlenEq : (Slice.len args).val = args.val.length := rfl
  have hargsLen : argCodes.length = args.val.length := (List.Forall₂.length_eq hargs).symm
  by_cases hlt : i < Slice.len args
  · simp only [hlt, ↓reduceIte] at h
    have hilt : i.val < args.val.length := hlt
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
    obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    let o := (G.handles.val f).join (LocalOrigin.joinList ((args.val.drop i.val).map G.handles.val))
    have hdropAllow : (LocalOrigin.joinList ((args.val.drop i.val).map G.handles.val)).Allows Δ :=
      origin_joinList_allows (fun y hy => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy; exact hallowArgs w hw)
    have hoSplit := LocalOrigin.join_allows_refines hallowF hdropAllow
    have hoAllow : o.Allows Δ := hoSplit.1
    have hargUsO : ∀ u ∈ args.val.drop i.val, UsableBy o (G.handles.val u) := by
      intro u hu
      have hall : ∀ y ∈ (args.val.drop i.val).map G.handles.val, y.Allows Δ := by
        intro y hy; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy; exact hallowArgs w hw
      exact (origin_mem_joinList_refines (List.mem_map_of_mem hu) hall).trans hoSplit.2.2
    cases v1 with
    | Neutral hd sp =>
      cases hreadF with
      | @neutral _ _ _ ch base hv hh hspR =>
        rw [hsv] at hv; cases hv
        obtain ⟨bvs, hbvs, _⟩ := SpineHandles.of_reads hspR
        have hneutHelper : ∀ (hna : ∀ a0 rest, argCodes.drop i.val = a0 :: rest → NeutralApplication W ch base a0),
            (do
              let s1 ← core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice nbe.V) args { start := i }
              let (v2, self1) ← nbe.Engine.neutral_apply_slice en hd sp s1
              ok (Sum.inr (Sum.inr (core.result.Result.Ok v2, self1)))) = ok s →
            ApplyManyResult W G Δ en en' args f i (.neutral ch base) argCodes r := by
          intro hna hsN
          obtain ⟨s1, hs1, hsN⟩ := bind_eq_ok hsN
          obtain ⟨⟨v2, self1⟩, hnas, hsN⟩ := bind_eq_ok hsN
          cases Result.ok_injective hsN
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact apply_many_neutral_ok hinv hsv hh hspR hbvs hargs hallowF hallowArgs hna
            (by simp only [hs1, bind_ok, hnas]; rfl)
        by_cases hsp0 : sp = 0#u32
        · subst hsp0
          simp only [↓reduceIte] at hs
          have hbaseNil : base = [] := by
            cases hspR with
            | @spine _ nd vs _ hnd hvs hlen _ _ =>
              change (EngineRd en).s.spines.val[0]? = some nd at hnd
              rw [hinv.cache.spines0] at hnd; cases hnd
              exact List.eq_nil_of_length_eq_zero (by rw [← hlen, hvs]; rfl)
          subst hbaseNil
          cases hd with
          | Const n lvls c1 =>
            cases hh with
            | @const _ _ _ us hlvls =>
              cases c1 with
              | Constructor =>
                obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
                have hbIff := option_u32_eq_iff' hb
                cases b with
                | true =>
                  have hns : W.known.nat_succ = some n := by
                    rw [← hinv.world.known]; exact (hbIff.mp rfl).symm
                  obtain ⟨v2, hv2, hs⟩ := bind_eq_ok hs
                  obtain ⟨v3, hv3, hs⟩ := bind_eq_ok hs
                  simp only [hv2, hv3, bind_ok] at hs
                  obtain ⟨opt, hopt, hs⟩ := bind_eq_ok hs
                  have hgetV3 : args.val[i.val]? = some v3 := slice_index_usize_eq' hv3
                  obtain ⟨a_i, hgetA, hv3R⟩ := forall₂_getElem_some' hargs hgetV3
                  cases opt with
                  | none =>
                    simp only [core.option.Option.is_some] at hs
                    have hnotNat : ∀ k, a_i ≠ .nat k := view_nat_value_none' hv2 hv3R hopt
                    refine hneutHelper (fun a0 rest hdrop => ?_) hs
                    rw [drop_eq_cons_of_getElem? hgetA] at hdrop
                    cases hdrop
                    exact ⟨fun ⟨_, _, k, _, _, _, heq⟩ => hnotNat k heq,
                           fun _ _ k _ _ heq => absurd heq (hnotNat k)⟩
                  | some bu0 =>
                    simp only [core.option.Option.is_some] at hs
                    have haEq : a_i = .nat bu0.val := view_nat_value_spec hv2 hv3R hopt
                    obtain ⟨o1, ho1, hs⟩ := bind_eq_ok hs
                    obtain ⟨bu, hbu, hs⟩ := bind_eq_ok hs
                    obtain ⟨bu1, hbu1, hs⟩ := bind_eq_ok hs
                    obtain ⟨n1, hn1, hs⟩ := bind_eq_ok hs
                    obtain ⟨⟨f1, self1⟩, hnat, hs⟩ := bind_eq_ok hs
                    obtain ⟨i2, hi2, hs⟩ := bind_eq_ok hs
                    cases Result.ok_injective hs
                    have hi2Val := usize_add_one_val hi2 hgetV3
                    cases o1 with
                    | none => exact absurd haEq (view_nat_value_none' hv2 hv3R ho1 bu0.val)
                    | some bu' =>
                      have hbu'Val : bu0.val = bu'.val :=
                        CVal.nat.inj (haEq.symm.trans (view_nat_value_spec hv2 hv3R ho1))
                      have hbuEq : bu = bu' := by
                        unfold core.option.Option.unwrap at hbu
                        exact (Result.ok_injective hbu).symm
                      subst hbuEq
                      have hbu1Eq : bu1 = ⟨1⟩ := by
                        rw [num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesOne.one_spec] at hbu1
                        exact (Result.ok_injective hbu1).symm
                      subst hbu1Eq
                      have hn1Eq : n1 = ⟨bu.val + 1⟩ := by
                        rw [Shared0BigUint.Insts.CoreOpsArithAddBigUintBigUint.add_spec] at hn1
                        exact (Result.ok_injective hn1).symm
                      subst hn1Eq
                      obtain ⟨G1, hp1, hf1R, hGf1⟩ := Inv.of_nat hinv hnat
                      rw [← hbu'Val] at hf1R
                      have hargs1 : List.Forall₂ (ReadsVal (EngineRd self1)) args.val argCodes :=
                        List.Forall₂.imp (fun _ _ hr => hr.mono hp1.ext) hargs
                      have hdrop1Allow : ∀ u ∈ args.val.drop i2.val, (G1.handles.val u).Allows Δ := by
                        intro u hu
                        have huDrop : u ∈ args.val.drop i.val := by
                          rw [drop_eq_cons_of_getElem? hgetV3]
                          exact List.mem_cons_of_mem _ (hi2Val ▸ hu)
                        rw [forall₂_valOrigin_eq hp1.ghost hargs u (List.mem_of_mem_drop huDrop)]
                        exact hallowArgs u huDrop
                      obtain ⟨G2, hp2, hrecOut⟩ := hc.apply_many_loop hp1.inv hf1R hargs1
                        (by omega) CVal.Below.nat
                        (fun a ha => hp1.sameD.symm ▸ hbelArgs a (by
                          rw [drop_eq_cons_of_getElem? hgetA]
                          exact List.mem_cons_of_mem _ (hi2Val ▸ ha)))
                        (by rw [hGf1]; trivial) hdrop1Allow h
                      refine ⟨G2, hp1.trans hp2, ?_⟩
                      cases r with
                      | Err _ => receipt
                      | Ok out =>
                        obtain ⟨vr, hvr, hsc2, hu2, hev2⟩ := hrecOut
                        have href2 : ((G1.handles.val f1).join
                            (LocalOrigin.joinList ((args.val.drop i2.val).map G1.handles.val))).Refines o := by
                          apply origin_join_refines (by rw [hGf1]; exact LocalOrigin.Refines.independent _)
                          apply origin_joinList_refines
                          intro x hx
                          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
                          have huDrop : u ∈ args.val.drop i.val := by
                            rw [drop_eq_cons_of_getElem? hgetV3]
                            exact List.mem_cons_of_mem _ (hi2Val ▸ hu)
                          rw [forall₂_valOrigin_eq hp1.ghost hargs u (List.mem_of_mem_drop huDrop)]
                          exact hargUsO u huDrop
                        refine ⟨vr, hvr, fun k ⟨_, haB⟩ => ?_, hu2.trans href2, ?_⟩
                        · refine hsc2 k ⟨.nat, fun a ha => haB a ?_⟩
                          rw [drop_eq_cons_of_getElem? hgetA]
                          exact List.mem_cons_of_mem _ (hi2Val ▸ ha)
                        · intro Δ' hcur hΔ'
                          rw [drop_eq_cons_of_getElem? hgetA, haEq, ← hi2Val]
                          exact .applySpineCons (.succLit hns) (hev2 Δ' hcur (href2 Δ' hΔ'))
                | false =>
                  have hnsNe : W.known.nat_succ ≠ some n := by
                    intro heq
                    exact Bool.false_ne_true (hbIff.mpr (by rw [hinv.world.known]; exact heq.symm))
                  have hcis : W.ClassIs n .Constructor := by
                    rcases hinv.valsClass f (.Const n lvls .Constructor) 0#u32 n lvls .Constructor hsv rfl with
                      heq | hne
                    · exact ⟨heq.symm, fun h' => by cases h'⟩
                    · cases hne
                  exact hneutHelper (fun _ _ _ =>
                    ⟨(fun ⟨_, _, _, hns', hhd, _, _⟩ => by cases hhd; exact hnsNe hns'),
                     (fun _ _ _ hhd _ _ => by cases hhd; exact hcis)⟩) hs
              | Opaque | Definition | Inductive | Recursor | QuotMk | QuotLift | QuotInd =>
                exact hneutHelper (fun _ _ _ =>
                  ⟨(fun ⟨_, _, _, _, hhd, _, _⟩ => by cases hhd),
                   (fun _ _ _ hhd _ _ => by cases hhd)⟩) hs
          | Var _ _ | Local _ | Proj _ _ _ =>
            exact hneutHelper (fun _ _ _ =>
              ⟨(fun ⟨_, _, _, _, hhd, _, _⟩ => by cases hh; cases hhd),
               (fun _ _ _ hhd _ _ => by cases hh; cases hhd)⟩) hs
        · simp only [hsp0, ↓reduceIte] at hs
          have hbaseNe : base ≠ [] := hinv.spine_nonempty_of_ne_zero hspR hsp0
          exact hneutHelper (fun _ _ _ => NeutralApplication.of_nonempty hbaseNe) hs
      | sort hv | nat hv | str hv | lam hv _ | pi hv _ | lamType hv _ _ | unused hv =>
        rw [hsv] at hv; cases hv
    | Lam d env1 body =>
      cases hreadF with
      | @lam _ _ _ _ σ1 hv hσ1 =>
        rw [hsv] at hv; cases hv
        obtain ⟨hlamUs, _, hlamFree⟩ := hinv.closureOrigin.1 f d env1 body (.inl hsv)
        obtain ⟨i3, hi3, hs⟩ := bind_eq_ok hs
        have hgetI : args.val[i.val]? = some (args.val[i.val]'hilt) := List.getElem?_eq_getElem hilt
        have hi3Val := usize_add_one_val hi3 hgetI
        obtain ⟨a_i, hgetA, -⟩ := forall₂_getElem_some' hargs hgetI
        obtain ⟨⟨e1', next, body1⟩, hpeel, hs⟩ := bind_eq_ok hs
        simp only [Aeneas.Std.uncurry_apply_pair] at hs
        obtain ⟨he1, hge, hle, hfree', hder'⟩ :=
          apply_many_loop0_loop0_spec args _ _ _ _ _ _ _ _ _ _ _ _ _ hpeel hinv
        dsimp only at he1 hge hle hfree' hder'
        subst e1'
        have hnextLe : next.val ≤ args.val.length := hle (by omega)
        obtain ⟨sl, hsl, hs⟩ := bind_eq_ok hs
        have hslVal := slice_index_range_val hsl
        have hsplit := drop_split_take_drop argCodes i.val next.val (by omega)
        have hasEq := take_drop_succ_cons hgetA (by omega : i.val + 1 ≤ next.val)
        obtain ⟨⟨r1, self2⟩, hev, hs⟩ := bind_eq_ok hs
        have hbelAs : ∀ a ∈ (argCodes.drop i.val).take (next.val - i.val), a.Below en.d.val :=
          fun a ha => hbelArgs a (List.mem_of_mem_take ha)
        have hbelσ' : (pushArgs σ1 ((argCodes.drop i.val).take (next.val - i.val))).Below en.d.val :=
          pushArgs_below (CVal.Below.lam_inv hbelF) hbelAs
        obtain ⟨G2, hp2, hevOut⟩ := hc.eval_under_args (o := o)
          (as_ := (argCodes.drop i.val).take (next.val - i.val)) hinv hσ1 (CVal.Below.lam_inv hbelF)
          (by rw [hslVal]; exact List.forall₂_take _ (forall₂_drop i.val hargs)) hbelAs hoAllow
          (hlamUs.trans hoSplit.2.1)
          (by intro u hu; rw [hslVal] at hu; exact hargUsO u (List.mem_of_mem_take hu))
          (fun hf => by
            obtain ⟨c, hcf⟩ := hlamFree (hfree' hf)
            exact ⟨c, by
              change (G.handles.val f).join _ = _
              rw [hcf]; cases LocalOrigin.joinList ((args.val.drop i.val).map G.handles.val) <;> rfl⟩)
          hev
        have hp12 := hp2
        cases r1 with
        | Err e0 =>
          cases Result.ok_injective hs
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G2, hp12, (by receipt)⟩
        | Ok val =>
          cases Result.ok_injective hs
          obtain ⟨vVal, hvalR, hscVal, huValO, hevVal⟩ := hevOut
          have hargs2 : List.Forall₂ (ReadsVal (EngineRd self2)) args.val argCodes :=
            List.Forall₂.imp (fun _ _ hr => hr.mono hp12.ext) hargs
          have hdrop2Allow : ∀ u ∈ args.val.drop next.val, (G2.handles.val u).Allows Δ := by
            intro u hu
            have huDrop : u ∈ args.val.drop i.val := by
              rw [drop_split_take_drop args.val i.val next.val (by omega)]
              exact List.mem_append_right _ hu
            rw [forall₂_valOrigin_eq hp12.ghost hargs u (List.mem_of_mem_drop huDrop)]
            exact hallowArgs u huDrop
          obtain ⟨G3, hp3, hrecOut⟩ := hc.apply_many_loop hp2.inv hvalR hargs2
            hnextLe (hp2.sameD.symm ▸ hscVal _ hbelσ')
            (fun a ha => hp12.sameD.symm ▸ hbelArgs a (by
              rw [hsplit]
              exact List.mem_append_right _ ha))
            (huValO Δ hoAllow) hdrop2Allow h
          refine ⟨G3, hp12.trans hp3, ?_⟩
          cases r with
          | Err _ => receipt
          | Ok out =>
            obtain ⟨vr, hvr, hsc3, hu3, hev3⟩ := hrecOut
            have href3 : ((G2.handles.val val).join
                (LocalOrigin.joinList ((args.val.drop next.val).map G2.handles.val))).Refines o := by
              apply origin_join_refines huValO
              apply origin_joinList_refines
              intro x hx
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
              have huDrop : u ∈ args.val.drop i.val := by
                rw [drop_split_take_drop args.val i.val next.val (by omega)]
                exact List.mem_append_right _ hu
              rw [forall₂_valOrigin_eq hp12.ghost hargs u (List.mem_of_mem_drop huDrop)]
              exact hargUsO u huDrop
            refine ⟨vr, hvr, fun k ⟨hfB, haB⟩ => ?_, hu3.trans href3, ?_⟩
            · cases hfB with
              | lam hσ1B =>
                have hσ'B := pushArgs_below hσ1B (fun a ha =>
                  haB a (by rw [hsplit]; exact List.mem_append_left _ ha))
                exact hsc3 k ⟨hscVal k hσ'B, fun a ha =>
                  haB a (by rw [hsplit]; exact List.mem_append_right _ ha)⟩
            · intro Δ' hcur hΔ'
              have hevVal3 := Evidence.mono_locals hp3.ghost.locals hevVal Δ' hcur hΔ'
              rw [hasEq] at hevVal3
              obtain ⟨v0, hev0, hsp0⟩ := hder' Δ' (σ1.push a_i) _ vVal
                (by simp only [List.length_take, List.length_drop, hargsLen]; omega) hevVal3
              have hsp1 : Derives W Δ' (.applySpine (.lam d σ1 body)
                  ((argCodes.drop i.val).take (next.val - i.val)) vVal) := by
                rw [hasEq]; exact .applySpineCons (.beta hev0) hsp0
              have hsp2 := hev3 Δ' hcur (href3 Δ' hΔ')
              rw [hsplit]
              exact Derives.applySpine_append hsp1 hsp2
      | sort hv | nat hv | str hv | neutral hv _ _ | pi hv _ | lamType hv _ _ | unused hv =>
        rw [hsv] at hv; cases hv
    | «Sort» _ | Nat _ | Str _ | Pi _ _ _ | LamType _ _ _ | Unused =>
      obtain ⟨v2, hv2, hs⟩ := bind_eq_ok hs
      have hgetV2 : args.val[i.val]? = some v2 := slice_index_usize_eq' hv2
      obtain ⟨a_i, hgetA, hv2R⟩ := forall₂_getElem_some' hargs hgetV2
      have hv2Mem : v2 ∈ args.val.drop i.val := by
        rw [drop_eq_cons_of_getElem? hgetV2]; exact List.mem_cons_self ..
      have hbelAi : a_i.Below en.d.val :=
        hbelArgs a_i (by rw [drop_eq_cons_of_getElem? hgetA]; exact List.mem_cons_self ..)
      obtain ⟨⟨r1, self1⟩, happ, hs⟩ := bind_eq_ok hs
      obtain ⟨G1, hp1, happOut⟩ := hc.apply hinv hreadF hv2R hbelF hbelAi hallowF (hallowArgs v2 hv2Mem) happ
      cases r1 with
      | Err e0 =>
        cases Result.ok_injective hs
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, (by receipt)⟩
      | Ok val =>
        obtain ⟨i2, hi2, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        have hi2Val := usize_add_one_val hi2 hgetV2
        obtain ⟨vVal, hvalR, hscVal, huVal, happEv⟩ := happOut
        have hfaRef : ((G.handles.val f).join (G.handles.val v2)).Refines o :=
          origin_join_refines hoSplit.2.1 (hargUsO v2 hv2Mem)
        have huValO : UsableBy o (G1.handles.val val) := huVal.trans hfaRef
        have hargs1 : List.Forall₂ (ReadsVal (EngineRd self1)) args.val argCodes :=
          List.Forall₂.imp (fun _ _ hr => hr.mono hp1.ext) hargs
        have hdrop1Allow : ∀ u ∈ args.val.drop i2.val, (G1.handles.val u).Allows Δ := by
          intro u hu
          have huDrop : u ∈ args.val.drop i.val := by
            rw [drop_eq_cons_of_getElem? hgetV2]
            exact List.mem_cons_of_mem _ (hi2Val ▸ hu)
          rw [forall₂_valOrigin_eq hp1.ghost hargs u (List.mem_of_mem_drop huDrop)]
          exact hallowArgs u huDrop
        obtain ⟨G2, hp2, hrecOut⟩ := hc.apply_many_loop hp1.inv hvalR hargs1
          (by omega) (hp1.sameD.symm ▸ hscVal _ ⟨hbelF, hbelAi⟩)
          (fun a ha => hp1.sameD.symm ▸ hbelArgs a (by
            rw [drop_eq_cons_of_getElem? hgetA]
            exact List.mem_cons_of_mem _ (hi2Val ▸ ha)))
          (huValO Δ hoAllow) hdrop1Allow h
        refine ⟨G2, hp1.trans hp2, ?_⟩
        cases r with
        | Err _ => receipt
        | Ok out =>
          obtain ⟨vr, hvr, hsc2, hu2, hev2⟩ := hrecOut
          have href2 : ((G1.handles.val val).join
              (LocalOrigin.joinList ((args.val.drop i2.val).map G1.handles.val))).Refines o := by
            apply origin_join_refines huValO
            apply origin_joinList_refines
            intro x hx
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
            have huDrop : u ∈ args.val.drop i.val := by
              rw [drop_eq_cons_of_getElem? hgetV2]
              exact List.mem_cons_of_mem _ (hi2Val ▸ hu)
            rw [forall₂_valOrigin_eq hp1.ghost hargs u (List.mem_of_mem_drop huDrop)]
            exact hargUsO u huDrop
          refine ⟨vr, hvr, fun k ⟨hfB, haB⟩ => ?_, hu2.trans href2, ?_⟩
          · rw [drop_eq_cons_of_getElem? hgetA] at haB
            exact hsc2 k ⟨hscVal k ⟨hfB, haB a_i (List.mem_cons_self ..)⟩,
              fun a ha => haB a (List.mem_cons_of_mem _ (hi2Val ▸ ha))⟩
          · intro Δ' hcur hΔ'
            have happ2 := Evidence.mono_locals hp2.ghost.locals happEv
            rw [drop_eq_cons_of_getElem? hgetA, ← hi2Val]
            exact .applySpineCons (happ2 Δ' hcur (hfaRef Δ' hΔ')) (hev2 Δ' hcur (href2 Δ' hΔ'))
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hiEq : i.val = args.val.length := by
      have hge : args.val.length ≤ i.val := Nat.le_of_not_lt hlt
      omega
    have hdropV : args.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    have hdropA : argCodes.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdropV, hdropA]
    refine ⟨G, EnginePost.refl hinv, vf, hreadF, fun _ hk => hk.1, ?_, fun _ _ _ => .applySpineNil⟩
    simp [LocalOrigin.joinList, LocalOrigin.join_independent_right]
    exact LocalOrigin.Refines.refl _

theorem apply_many_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ApplyManySpec W (Proof.Core.apply_many (Proof.Core.body fs)) := by
  rw [Proof.Core.apply_many.eq_body]
  intro G Δ en en' f args vf argCodes r hinv hreadF hargs hbelF hbelArgs hallowF hallowArgs h
  core_opaque dsimp only [Proof.Core.apply_many.body] at h
  have hres := hc.apply_many_loop hinv hreadF hargs (Nat.zero_le _) hbelF
    (by simpa using hbelArgs) hallowF (by simpa using hallowArgs) h
  simpa using hres

theorem apply_spine_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ApplySpineSpec W (Proof.Core.apply_spine (Proof.Core.body fs)) := by
  rw [Proof.Core.apply_spine.eq_body]
  intro G Δ en en' f sp vf args bvs r hinv hreadF hspR hbvs hbelF hbelArgs hallowF hallowBvs h
  core_opaque dsimp only [Proof.Core.apply_spine.body] at h
  by_cases hsp0 : sp = 0#u32
  · subst hsp0
    simp only [↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hargsNil : args = [] := by
      cases hspR with
      | @spine _ nd vs _ hnd hvs hlen _ _ =>
        change (EngineRd en).s.spines.val[0]? = some nd at hnd
        rw [hinv.cache.spines0] at hnd; cases hnd
        exact List.eq_nil_of_length_eq_zero (by rw [← hlen, hvs]; rfl)
    have hbvsNil : bvs = [] := by
      obtain ⟨nd, hnd, hlen, _⟩ := hbvs
      change (EngineRd en).s.spines.val[0]? = some nd at hnd
      rw [hinv.cache.spines0] at hnd; cases hnd
      exact List.eq_nil_of_length_eq_zero hlen
    subst hargsNil; subst hbvsNil
    refine ⟨G, EnginePost.refl hinv, vf, hreadF, fun _ hk => hk.1, ?_, fun _ _ _ => .applySpineNil⟩
    simp [LocalOrigin.joinList, LocalOrigin.join_independent_right]
    exact LocalOrigin.Refines.refl _
  · simp only [hsp0, ↓reduceIte] at h
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
    obtain ⟨sv, hsv, h⟩ := bind_eq_ok h
    obtain ⟨sl1, hsl1, h⟩ := bind_eq_ok h
    have hslVal : sl.val = bvs := view_args_spec hvw hbvs hsl
    have hsl1Val : sl1.val = bvs := by
      unfold smallvec.SmallVec.from_slice at hsv
      cases Result.ok_injective hsv
      unfold smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref at hsl1
      cases Result.ok_injective hsl1
      exact hslVal
    obtain ⟨bvs', hbvs', hforB⟩ := SpineHandles.of_reads hspR
    have hbvsEq : bvs' = bvs := hbvs'.functional hbvs
    subst hbvsEq
    have hres := hc.apply_many hinv hreadF (hsl1Val.symm ▸ hforB) hbelF hbelArgs hallowF
      (fun u hu => hallowBvs u (hsl1Val ▸ hu)) h
    simpa [hsl1Val] using hres

end Layered.Nbe.Physical
