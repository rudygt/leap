import Layered.Check.Instantiate

/-! Term and universe arena growth across private builder calls. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- An arena keeps the `.base` and `.private` fields of another. -/
def ArenaForkKeep {α : Type} (a b : verified_arena.Arena α) : Prop :=
  b.base = a.base ∧ b.private = a.private

/-- Each of the seven term arenas of `t` keeps the `.base` and `.private` fields of `s`'s. -/
structure StorageForkKeep (s t : scope_backend.Storage) : Prop where
  packed : ArenaForkKeep s.packed t.packed
  extra : ArenaForkKeep s.extra t.extra
  level_args : ArenaForkKeep s.level_args t.level_args
  wide_masks : ArenaForkKeep s.wide_masks t.wide_masks
  nats : ArenaForkKeep s.nats t.nats
  strs : ArenaForkKeep s.strs t.strs
  free_bounds : ArenaForkKeep s.free_bounds t.free_bounds

/-- `t₁` privately extends `t₀`: preserves `StoreOK`, `LevelArenaWF`, `InstOK`, the `.base` and
`.private` fields of the term arenas and `levels`, monotonically extends them, and keeps the store's base length. -/
def TermsPrivExt (t₀ t₁ : term.Terms) : Prop :=
  StoreOK t₁.u.levels t₁.scope ∧
  LevelArenaWF t₁.u.levels ∧
  InstOK t₁ ∧
  StorageForkKeep t₀.scope t₁.scope ∧
  ArenaForkKeep t₀.u.levels t₁.u.levels ∧
  TermArenasExtend t₀.scope t₁.scope ∧
  ArenaExtends t₀.u.levels t₁.u.levels ∧
  t₁.scope.base_len = t₀.scope.base_len

theorem TermsPrivExt.of_base {t : term.Terms}
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t) :
    TermsPrivExt t t :=
  ⟨hok, hlw, hinst, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
    ⟨rfl, rfl⟩, .refl _, .refl _, rfl⟩

theorem TermsPrivExt.nodesExt {t₀ t₁ : term.Terms} (h : TermsPrivExt t₀ t₁) :
    TermArenasExtend t₀.scope t₁.scope :=
  h.2.2.2.2.2.1

theorem TermsPrivExt.levelsExt {t₀ t₁ : term.Terms} (h : TermsPrivExt t₀ t₁) :
    ArenaExtends t₀.u.levels t₁.u.levels :=
  h.2.2.2.2.2.2.1

theorem TermsPrivExt.trans {t₀ t₁ t₂ : term.Terms}
    (h1 : TermsPrivExt t₀ t₁) (h2 : TermsPrivExt t₁ t₂) : TermsPrivExt t₀ t₂ := by
  obtain ⟨-, -, -, k1, l1, n1, v1, b1⟩ := h1
  obtain ⟨hok, lw, inst, k2, l2, n2, v2, b2⟩ := h2
  have fk : ∀ {α : Type} {a b c : verified_arena.Arena α}, ArenaForkKeep a b → ArenaForkKeep b c →
      ArenaForkKeep a c := fun h k => ⟨k.1.trans h.1, k.2.trans h.2⟩
  exact ⟨hok, lw, inst, ⟨fk k1.packed k2.packed, fk k1.extra k2.extra, fk k1.level_args k2.level_args,
    fk k1.wide_masks k2.wide_masks, fk k1.nats k2.nats, fk k1.strs k2.strs,
    fk k1.free_bounds k2.free_bounds⟩, fk l1 l2, TermArenasExtend.trans n1 n2,
    ArenaExtends.trans v1 v2, b2.trans b1⟩

structure ArenaGrowth {α : Type} (a b : verified_arena.Arena α) : Prop where
  base : b.base = a.base
  privacy : b.private = a.private
  tail : a.tail.val <+: b.tail.val

theorem ArenaGrowth.refl {α : Type} (a : verified_arena.Arena α) : ArenaGrowth a a :=
  ⟨rfl, rfl, ⟨[], List.append_nil _⟩⟩

theorem ArenaGrowth.trans {α : Type} {a b c : verified_arena.Arena α}
    (h : ArenaGrowth a b) (k : ArenaGrowth b c) : ArenaGrowth a c :=
  ⟨k.base.trans h.base, k.privacy.trans h.privacy, h.tail.trans k.tail⟩

private theorem arena_push_growth {α : Type} {a b : verified_arena.Arena α} {x : α}
    (h : verified_arena.Arena.push a x = Result.ok b) : ArenaGrowth a b := by
  unfold verified_arena.Arena.push at h
  obtain ⟨_, pushed, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl, [x], (Leap.Refinement.Models.vec_push_val pushed).symm⟩

theorem rawTermDenotes_lt {A : scope_backend.Storage} (hw : TermStoreWF A)
    {e : U32} {r : RawTerm} (h : RawTermDenotes (termCell A) e r) : e.val < termLen A := by
  cases h <;> exact termCell_some_lt hw.packed ‹_›

private theorem level_intern_growth {a a' : verified_arena.Arena level_ast.Univ}
    {m m' : verified_interner.Interner level_ast.Univ U32} {n : level_ast.Univ} {o : Option U32}
    (h : verified_level_store.intern a m n = Result.ok (o, a', m')) :
    ArenaGrowth a a' := by
  unfold verified_level_store.intern at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨o0, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hsEq : ∀ p, s = Sum.inr p → p.2.1 = a := by
      intro p hsp
      cases o0 with
      | none => rw [hsp] at hs; cases Result.ok_injective hs
      | some idx =>
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨o1, _, hs⟩ := bind_eq_ok hs
        obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
        cases s1 with
        | inl _ => rw [hsp] at hs; cases Result.ok_injective hs
        | inr p1 =>
          have hp1 : p1 = p := Sum.inr.inj ((Result.ok_injective hs).trans hsp)
          subst hp1
          cases o1 with
          | none => cases Result.ok_injective hs1
          | some old =>
            obtain ⟨b1, _, hs1⟩ := bind_eq_ok hs1
            split at hs1
            · cases Sum.inr.inj (Result.ok_injective hs1); rfl
            · cases Result.ok_injective hs1
    cases s with
    | inl _ =>
      dsimp only at h
      split at h
      · cases Result.ok_injective h; exact .refl _
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        split at h
        · cases Result.ok_injective h; exact .refl _
        · obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact arena_push_growth ha1
    | inr p =>
      have hp := hsEq p rfl
      cases Result.ok_injective h
      dsimp only at hp
      rw [hp]; exact .refl _
  · cases Result.ok_injective h; exact .refl _

/-- The worker may append to the tails of the seven term arenas. -/
structure StorageGrowth (s t : scope_backend.Storage) : Prop where
  packed : ArenaGrowth s.packed t.packed
  extra : ArenaGrowth s.extra t.extra
  level_args : ArenaGrowth s.level_args t.level_args
  wide_masks : ArenaGrowth s.wide_masks t.wide_masks
  nats : ArenaGrowth s.nats t.nats
  strs : ArenaGrowth s.strs t.strs
  free_bounds : ArenaGrowth s.free_bounds t.free_bounds

/-- The worker may append to the tails of its term and level arenas. -/
structure TermArenaGrowth (a b : term.Terms) : Prop where
  scope : StorageGrowth a.scope b.scope
  levels : ArenaGrowth a.u.levels b.u.levels

theorem TermArenaGrowth.refl (a : term.Terms) : TermArenaGrowth a a :=
  ⟨⟨.refl _, .refl _, .refl _, .refl _, .refl _, .refl _, .refl _⟩, .refl _⟩

theorem TermArenaGrowth.trans {a b c : term.Terms} (h : TermArenaGrowth a b) (k : TermArenaGrowth b c) :
    TermArenaGrowth a c :=
  ⟨⟨h.scope.packed.trans k.scope.packed, h.scope.extra.trans k.scope.extra,
    h.scope.level_args.trans k.scope.level_args, h.scope.wide_masks.trans k.scope.wide_masks,
    h.scope.nats.trans k.scope.nats, h.scope.strs.trans k.scope.strs,
    h.scope.free_bounds.trans k.scope.free_bounds⟩, h.levels.trans k.levels⟩

theorem term_level_arena_growth {a b : term.Terms} {node i}
    (call : term.Terms.level a node = Result.ok (i, b)) : TermArenaGrowth a b := by
  unfold term.Terms.level at call
  obtain ⟨⟨_, _⟩, level, call⟩ := bind_eq_ok call
  unfold term.Universes.level at level
  obtain ⟨⟨_, _, _⟩, intern, level⟩ := bind_eq_ok level
  obtain ⟨_, _, level⟩ := bind_eq_ok level
  cases Result.ok_injective level
  cases Result.ok_injective call
  exact ⟨⟨.refl _, .refl _, .refl _, .refl _, .refl _, .refl _, .refl _⟩, level_intern_growth intern⟩

theorem terms_level_priv_ext {t₀ t₁ t₂ : term.Terms} {n : level_ast.Univ} {r : U32}
    (hExt : TermsPrivExt t₀ t₁) (h : term.Terms.level t₁ n = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ := by
  obtain ⟨hok1, hlw1, hinst1, hsfk, hlfk, hxN, hxL, hbl⟩ := hExt
  obtain ⟨ht2, hok2, hlw2, hinst2, hxL2, -⟩ := terms_level_ok hok1 hlw1 hinst1 h
  have hg := term_level_arena_growth h
  refine ⟨hok2, hlw2, hinst2, ?_, ⟨hg.levels.base.trans hlfk.1, hg.levels.privacy.trans hlfk.2⟩,
    ?_, hxL.trans hxL2, ?_⟩
  · rw [ht2]; exact hsfk
  · rw [ht2]; exact hxN
  · rw [ht2]; exact hbl

theorem terms_succ_priv_ext {t₀ t₁ t₂ : term.Terms} {a r : U32}
    (hExt : TermsPrivExt t₀ t₁) (h : term.Terms.succ t₁ a = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ := by
  unfold term.Terms.succ term.Universes.succ at h
  exact terms_level_priv_ext hExt h

theorem ArenaGrowth.cells {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α}
    (h : ArenaGrowth a b) (wa : ArenaWF a) (wb : ArenaWF b) : ArenaExtends a b := by
  intro i x hx
  have hi := wa.some_lt hx
  have hm : UScalar.size .Usize = Usize.max + 1 := by
    simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
    have hpos : 0 < 2 ^ Usize.numBits := by positivity
    omega
  have hbl : arenaLen b ≤ Usize.max + 1 := by
    by_contra hc
    obtain ⟨y, hy⟩ := wb.cells (Usize.max + 1) (by omega)
    rw [arenaCell_of_gt_max b (by omega)] at hy
    cases hy
  have himax : i ≤ Usize.max := by
    by_contra hc
    rw [arenaCell_of_gt_max a hc] at hx
    cases hx
  have hlt : i < 2 ^ UScalarTy.Usize.numBits := by
    have : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
      simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
      have : 0 < 2 ^ System.Platform.numBits := by positivity
      omega
    omega
  have hv := Usize.ofNatCore_val_eq hlt
  obtain ⟨o, ho⟩ : ∃ o, verified_arena.Arena.try_get Leap.EndStatement.ArenaRecord.record a
      (Usize.ofNatCore i hlt) = Result.ok o := by
    unfold arenaCell at hx
    rw [dif_pos himax] at hx
    dsimp only at hx
    split at hx
    · next hex => exact hex
    · cases hx
  have hox : o = some x := by
    have := arenaCell_of_try_get ho
    rw [hv, hx] at this
    exact this.symm
  subst hox
  have hc := arenaCell_of_try_get (a := b) (i := Usize.ofNatCore i hlt) (o := some x) ?_
  · rwa [hv] at hc
  obtain ⟨t, ht⟩ := h.tail
  have hlen : a.base.len.val ≤ Usize.max := by scalar_tac
  have hlenA : arenaLen a = a.base.len.val + a.tail.val.length := rfl
  have hlenB : arenaLen b = a.base.len.val + (a.tail.val ++ t).length := by
    show b.base.len.val + b.tail.val.length = _
    rw [h.base, ht]
  unfold verified_arena.Arena.try_get storage.Base.get_with_tail at ho ⊢
  simp only [alloc.sync.Arc.deref, lift, bind_ok, Leap.Refinement.Models.slice_get_usize_spec, alloc.vec.Vec.deref,
    Slice.from_val, h.base, ← ht] at ho ⊢
  revert ho
  cases hval : a.base.values.val[(Usize.ofNatCore i hlt).val]? with
  | some y => exact id
  | none =>
    simp only
    have hw := core.num.Usize.wrapping_sub_val_eq (Usize.ofNatCore i hlt) a.base.len
    rw [hv] at hw
    by_cases hge : a.base.len.val ≤ i
    · have hj : (core.num.Usize.wrapping_sub (Usize.ofNatCore i hlt) a.base.len).val = i - a.base.len.val := by
        rw [hw, show i + (UScalar.size .Usize - a.base.len.val) = (i - a.base.len.val) + UScalar.size .Usize by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hj, List.getElem?_append_left (by omega)]
      exact id
    · have hj : (core.num.Usize.wrapping_sub (Usize.ofNatCore i hlt) a.base.len).val =
          i + (UScalar.size .Usize - a.base.len.val) := by
        rw [hw, Nat.mod_eq_of_lt (by omega)]
      rw [hj, List.getElem?_eq_none (show (a.tail.val ++ t).length ≤ _ by omega),
        List.getElem?_eq_none (show a.tail.val.length ≤ _ by simp at hlenB; omega)]
      exact id

private structure GrowthBL (s t : scope_backend.Storage) : Prop where
  growth : StorageGrowth s t
  baseLen : t.base_len = s.base_len

private theorem GrowthBL.refl (s : scope_backend.Storage) : GrowthBL s s :=
  ⟨⟨.refl _, .refl _, .refl _, .refl _, .refl _, .refl _, .refl _⟩, rfl⟩

private theorem record_free_bound_base_len {s s' : scope_backend.Storage} {index free : U32}
    (h : scope_backend.Storage.record_free_bound s index free = Result.ok s') :
    s'.base_len = s.base_len := by
  unfold scope_backend.Storage.record_free_bound at h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; rfl)
    | (unfold scope_backend.Storage.record_free_bound_grow at h
       unwind h
       all_goals (cases Result.ok_injective h; rfl))

private theorem storage_free_variable_growth {s s' : scope_backend.Storage} {var : U32}
    {o : Option U32} (h : scope_backend.Storage.free_variable s var = Result.ok (o, s')) :
    GrowthBL s s' := by
  unfold scope_backend.Storage.free_variable at h
  unwind h using [arena_push_growth, record_free_bound_arenas, record_free_bound_base_len]
  all_goals
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
      first
      | rfl
      | exact .refl _
      | assumption
      | (simp only [*]; try exact .refl _; try rfl)

theorem StorageGrowth.refl (s : scope_backend.Storage) : StorageGrowth s s :=
  ⟨.refl _, .refl _, .refl _, .refl _, .refl _, .refl _, .refl _⟩

private theorem record_free_bound_growth {s s' : scope_backend.Storage} {index free : U32}
    (h : scope_backend.Storage.record_free_bound s index free = Result.ok s') : GrowthBL s s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := record_free_bound_arenas h
  exact ⟨⟨h1 ▸ .refl _, h2 ▸ .refl _, h3 ▸ .refl _, h4 ▸ .refl _, h5 ▸ .refl _, h6 ▸ .refl _,
    h7 ▸ .refl _⟩, record_free_bound_base_len h⟩

open Lean Elab Tactic Meta in
/-- Close `ArenaGrowth X Y` by reflexivity or by chaining backward from `Y` through a recorded
`ArenaGrowth _ Y` or a field of a recorded `StorageGrowth` / `GrowthBL`. -/
partial def arenaChain (fuel : Nat) : TacticM Unit := withMainContext do
  if fuel == 0 then throwError "arena_chain: no chain"
  evalTactic (← `(tactic| try dsimp only))
  try
    evalTactic (← `(tactic| exact ArenaGrowth.refl _))
    return
  catch _ => pure ()
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    let t ← instantiateMVars ld.type
    let c ← Term.exprToSyntax ld.toExpr
    let steps : Array (TSyntax `term) ←
      if t.isAppOf ``ArenaGrowth then pure #[c]
      else if t.isAppOf ``StorageGrowth then
        [`packed, `extra, `level_args, `wide_masks, `nats, `strs, `free_bounds].toArray.mapM fun f =>
          `(term| ($(mkIdent (`StorageGrowth ++ f)) $c))
      else if t.isAppOf ``GrowthBL then
        [`packed, `extra, `level_args, `wide_masks, `nats, `strs, `free_bounds].toArray.mapM fun f =>
          `(term| ($(mkIdent (`StorageGrowth ++ f)) (GrowthBL.growth $c)))
      else if t.isAppOf ``TermArenaGrowth then do
        let fs ← [`packed, `extra, `level_args, `wide_masks, `nats, `strs, `free_bounds].toArray.mapM
          fun f => `(term| ($(mkIdent (`StorageGrowth ++ f)) (TermArenaGrowth.scope $c)))
        pure (fs.push (← `(term| (TermArenaGrowth.levels $c))))
      else pure #[]
    for st in steps do
      let saved ← saveState
      try
        evalTactic (← `(tactic| refine ArenaGrowth.trans ?_ $st))
        arenaChain (fuel - 1)
        return
      catch _ => saved.restore
  throwError "arena_chain: no chain"

open Lean Elab Tactic Meta in
/-- Close `Y.base_len = X.base_len` by chaining `GrowthBL.baseLen` equalities from `Y` to `X`. -/
private partial def baseLenChain (fuel : Nat) : TacticM Unit := withMainContext do
  let saved ← saveState
  try
    evalTactic (← `(tactic| rfl))
    return
  catch _ =>
    saved.restore
  if fuel == 0 then throwError "base_len_chain: out of fuel"
  let target ← instantiateMVars (← getMainTarget)
  let some (_, goalLhs, _) := target.eq? | throwError "base_len_chain: not an equality"
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    let t ← instantiateMVars ld.type
    if t.isAppOf ``GrowthBL then
      let args := t.getAppArgs
      if args.size == 2 then
        let bl1 := mkApp (mkConst ``scope_backend.Storage.base_len) args[1]!
        let bl0 := mkApp (mkConst ``scope_backend.Storage.base_len) args[0]!
        if (← isDefEq bl1 bl0) then continue
        if !(← isDefEq goalLhs bl1) then continue
        let c ← Term.exprToSyntax ld.toExpr
        let saved ← saveState
        try
          evalTactic (← `(tactic| refine Eq.trans (GrowthBL.baseLen $c) ?_))
          baseLenChain (fuel - 1)
          return
        catch _ => saved.restore
  throwError "base_len_chain: no chain"

/-- Chain the arena growth facts recorded in the context from `X` to `Y`. -/
elab "arena_chain" : tactic => arenaChain 12

/-- Chain `base_len` equalities recorded in `GrowthBL` facts from `Y` to `X`. -/
elab "base_len_chain" : tactic => baseLenChain 12

/-- Close `GrowthBL s r` for each return `h : Result.ok x = Result.ok r` of an unwound call. -/
macro "growth_close " h:ident : tactic => `(tactic| (
  subst_pairs
  cases Result.ok_injective $h:ident
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> first | arena_chain | base_len_chain))

/-- Close `TermArenaGrowth t r` for each return `h : Result.ok x = Result.ok r` of an unwound call. -/
macro "term_growth_close " h:ident : tactic => `(tactic| (
  subst_pairs
  cases Result.ok_injective $h:ident
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> arena_chain))

private theorem pack_and_push_loop_growth {mt : scope_backend.Meta} {index : U32}
    {kind : scope_backend.PackedKind} {a b : U32} {pe : Option (Array U32 2#usize)}
    {pnat : Option (alloc.sync.Arc num_bigint.biguint.BigUint)} {pstr : Option (alloc.sync.Arc String)}
    {rng : U16} {u : U32} {pw : Option U64} {us : expr_ast.universe_args.UniverseArgs}
    {sl : Slice U32} {i1 : U16} :
    ∀ (k : Nat) (s s' : scope_backend.Storage) (i : Usize), sl.val.length - i.val = k →
      scope_backend.Storage.pack_and_push_loop s mt index kind a b pe pnat pstr rng u pw us sl i i1 =
        Result.ok s' → GrowthBL s s'
  | 0, s, s', i, hk, h => by
    unfold scope_backend.Storage.pack_and_push_loop at h
    have hn : ¬ i < Slice.len sl := by simp [Slice.len]; scalar_tac
    simp only [hn, ↓reduceIte] at h
    cases Result.ok_injective h
    exact .refl _
  | k + 1, s, s', i, hk, h => by
    unfold scope_backend.Storage.pack_and_push_loop at h
    have hlt : i < Slice.len sl := by simp [Slice.len]; scalar_tac
    simp only [hlt, ↓reduceIte, lift, bind_ok] at h
    obtain ⟨x, _, h⟩ := bind_eq_ok h
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      have : i.val + 1 ≤ Usize.max := by have := sl.property; simp [Slice.len] at hlt; scalar_tac
      exact Leap.Refinement.Models.usize_wrapping_add_val i 1#usize (by simpa using this)
    have g := pack_and_push_loop_growth k { s with level_args := a1 } s' _ (by rw [hi1]; omega) h
    have g1 := arena_push_growth ha1
    exact ⟨⟨g.growth.packed, g.growth.extra, g1.trans g.growth.level_args, g.growth.wide_masks,
      g.growth.nats, g.growth.strs, g.growth.free_bounds⟩, g.baseLen⟩

private theorem pack_and_push_loop_growth' {s : scope_backend.Storage} {mt : scope_backend.Meta}
    {index : U32} {kind : scope_backend.PackedKind} {a b : U32} {pe : Option (Array U32 2#usize)}
    {pnat : Option (alloc.sync.Arc num_bigint.biguint.BigUint)} {pstr : Option (alloc.sync.Arc String)}
    {rng : U16} {u : U32} {pw : Option U64} {us : expr_ast.universe_args.UniverseArgs}
    {sl : Slice U32} {i : Usize} {i1 : U16} {s' : scope_backend.Storage}
    (h : scope_backend.Storage.pack_and_push_loop s mt index kind a b pe pnat pstr rng u pw us sl i i1 =
      Result.ok s') : GrowthBL s s' :=
  pack_and_push_loop_growth _ s s' i rfl h

set_option maxHeartbeats 4000000 in
-- the extracted body unwinds into many returns, each closed by chaining growth facts
private theorem push_binary_inline_growth {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {a b : U32} {r : Option (Option U32) × scope_backend.Storage}
    (h : scope_backend.Storage.push_binary_inline s kind binder a b = Result.ok r) :
    GrowthBL s r.2 := by
  unfold scope_backend.Storage.push_binary_inline at h
  wind_using h [arena_push_growth, record_free_bound_growth]
  all_goals growth_close h

set_option maxHeartbeats 4000000 in
-- the extracted body unwinds into many returns, each closed by chaining growth facts
private theorem try_push_inline_growth {s : scope_backend.Storage} {node : expr_ast.Node} {leaf : Bool}
    {r : Option (Option U32) × scope_backend.Storage}
    (h : scope_backend.Storage.try_push_inline s node leaf = Result.ok r) : GrowthBL s r.2 := by
  unfold scope_backend.Storage.try_push_inline at h
  wind_using h [arena_push_growth, record_free_bound_growth, push_binary_inline_growth]
  all_goals growth_close h

set_option maxHeartbeats 4000000 in
-- the extracted body unwinds into many returns, each closed by chaining growth facts
private theorem pack_and_push_growth {s : scope_backend.Storage} {node : expr_ast.Node}
    {mt : scope_backend.Meta} {r : Option U32 × scope_backend.Storage}
    (h : scope_backend.Storage.pack_and_push s node mt = Result.ok r) : GrowthBL s r.2 := by
  unfold scope_backend.Storage.pack_and_push at h
  wind_using h [arena_push_growth, record_free_bound_growth, pack_and_push_loop_growth']
  all_goals growth_close h

private theorem push_node_slow_growth {s : scope_backend.Storage} {node : expr_ast.Node} {leaf : Bool}
    {r : Option U32 × scope_backend.Storage}
    (h : scope_backend.Storage.push_node_slow s node leaf = Result.ok r) : GrowthBL s r.2 := by
  unfold scope_backend.Storage.push_node_slow at h
  wind_using h [pack_and_push_growth]
  all_goals first | exact pack_and_push_growth h | growth_close h

set_option maxHeartbeats 4000000 in
-- the extracted body unwinds into many returns, each closed by chaining growth facts
private theorem storage_node_growth {s s' : scope_backend.Storage} {nd : expr_ast.Node}
    {leaf useHints : Bool} {o : Option U32}
    (h : scope_backend.Storage.node s nd leaf useHints = Result.ok (o, s')) :
    GrowthBL s s' := by
  unfold scope_backend.Storage.node at h
  wind_using h [try_push_inline_growth, push_node_slow_growth]
  all_goals first | exact storage_free_variable_growth h | growth_close h

private theorem terms_node_growth {t t' : term.Terms} {nd : expr_ast.Node} {i : U32}
    (h : term.Terms.node t nd = Result.ok (i, t')) :
    GrowthBL t.scope t'.scope := by
  unfold term.Terms.node at h
  obtain ⟨⟨o, s⟩, hc, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold scope_backend.Storage.construct at hc
  obtain ⟨_, _, hc⟩ := bind_eq_ok hc
  obtain ⟨b, _, hc⟩ := bind_eq_ok hc
  split at hc
  · obtain ⟨_, _, hc⟩ := bind_eq_ok hc
    exact storage_node_growth hc
  · cases Result.ok_injective hc; exact .refl _

private theorem terms_node_growth' {t : term.Terms} {nd : expr_ast.Node} {r : U32 × term.Terms}
    (h : term.Terms.node t nd = Result.ok r) : GrowthBL t.scope r.2.scope :=
  terms_node_growth (i := r.1) h

private theorem TermsPrivExt.scope_step {t₀ t₁ t₂ : term.Terms} (hExt : TermsPrivExt t₀ t₁)
    (hok : StoreOK t₂.u.levels t₂.scope) (hu : t₂.u = t₁.u) (hsc : ScopeOnly t₁ t₂)
    (hx : TermArenasExtend t₁.scope t₂.scope) (g : GrowthBL t₁.scope t₂.scope) :
    TermsPrivExt t₀ t₂ := by
  obtain ⟨_, hlw1, hinst1, hsfk, hlfk, hxN, hxL, hbl1⟩ := hExt
  have fk : ∀ {α : Type} {a b c : verified_arena.Arena α},
      ArenaForkKeep a b → ArenaGrowth b c → ArenaForkKeep a c :=
    fun h k => ⟨k.base.trans h.1, k.privacy.trans h.2⟩
  refine ⟨hok, by rw [hu]; exact hlw1, hinst1.scope_grow hsc hx,
    ⟨fk hsfk.packed g.growth.packed, fk hsfk.extra g.growth.extra,
     fk hsfk.level_args g.growth.level_args, fk hsfk.wide_masks g.growth.wide_masks,
     fk hsfk.nats g.growth.nats, fk hsfk.strs g.growth.strs,
     fk hsfk.free_bounds g.growth.free_bounds⟩,
    by rw [hu]; exact hlfk, hxN.trans hx, by rw [hu]; exact hxL, g.baseLen.trans hbl1⟩

theorem terms_node_priv_ext {t₀ t₁ t₂ : term.Terms} {nd : expr_ast.Node} {r : RawTerm} {i : U32}
    (hExt : TermsPrivExt t₀ t₁) (h : term.Terms.node t₁ nd = Result.ok (i, t₂))
    (_hr : RawOfNode (termCell t₁.scope) nd r) :
    TermsPrivExt t₀ t₂ ∧ i.val < termLen t₂.scope := by
  obtain ⟨hok2, hxN, hu2, old, hc, -⟩ := terms_node_store_ok hExt.1 h
  exact ⟨hExt.scope_step hok2 hu2 (terms_node_scope h) hxN (terms_node_growth h),
    termCell_some_lt hok2.terms.store.packed hc⟩

theorem terms_app_priv_ext {t₀ t₁ t₂ : term.Terms} {f a r : U32}
    (hExt : TermsPrivExt t₀ t₁)
    (hf : f.val < termLen t₁.scope) (ha : a.val < termLen t₁.scope)
    (h : term.Terms.app t₁ f a = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ ∧ r.val < termLen t₂.scope := by
  unfold term.Terms.app at h
  obtain ⟨rf, hrf⟩ := hExt.1.terms.decodes f hf
  obtain ⟨ra, hra⟩ := hExt.1.terms.decodes a ha
  exact terms_node_priv_ext hExt h (r := .app rf ra) ⟨rf, ra, rfl, hrf, hra⟩

theorem terms_apps_loop_priv_ext (t₀ : term.Terms) :
    ∀ (iter : core.slice.iter.Iter U32) (t₁ : term.Terms) (f : U32) (res : U32 × term.Terms),
      term.Terms.apps_loop iter t₁ f = Result.ok res →
      TermsPrivExt t₀ t₁ → f.val < termLen t₁.scope →
      (∀ a ∈ iter.slice.val.drop iter.i, a.val < termLen t₁.scope) →
      TermsPrivExt t₀ res.2 ∧ res.1.val < termLen res.2.scope := by
  partial_induct term.Terms.apps_loop
  intro loop ih iter t₁ f res h hExt hf hargs
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
    have hdrop : iter.slice.val.drop iter.i =
        iter.slice.val[iter.i] :: iter.slice.val.drop (iter.i + 1) :=
      (List.cons_getElem_drop_succ (h := hlt')).symm
    obtain ⟨⟨f1, t2⟩, happ, hloop⟩ := bind_eq_ok h
    have ha0 : (iter.slice.val[iter.i]'hlt').val < termLen t₁.scope :=
      hargs _ (by rw [hdrop]; exact .head _)
    obtain ⟨hExt2, hf1⟩ :=
      terms_app_priv_ext (t₀ := t₁) (TermsPrivExt.of_base hExt.1 hExt.2.1 hExt.2.2.1) hf ha0 happ
    have hle : termLen t₁.scope ≤ termLen t2.scope :=
      arenaLen_le_of_extends hExt.1.terms.store.packed hExt2.1.terms.store.packed hExt2.nodesExt.packed
    exact ih { iter with i := iter.i + 1 } t2 f1 res hloop (hExt.trans hExt2) hf1
      (fun a ha => Nat.lt_of_lt_of_le (hargs a (by rw [hdrop]; exact .tail _ ha)) hle)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    exact ⟨hExt, hf⟩

theorem terms_apps_priv_ext {t₀ t₁ t₂ : term.Terms} {f r : U32} {args : Slice U32}
    (hExt : TermsPrivExt t₀ t₁)
    (hf : f.val < termLen t₁.scope)
    (hargs : ∀ a ∈ args.val, a.val < termLen t₁.scope)
    (h : term.Terms.apps t₁ f args = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ ∧ r.val < termLen t₂.scope := by
  unfold term.Terms.apps SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  cases Result.ok_injective hiter
  exact terms_apps_loop_priv_ext t₀ _ t₁ f (r, t₂) h hExt hf (by simpa using hargs)

theorem terms_constant_priv_ext {t₀ t₁ t₂ : term.Terms} {n r : U32} {us : Slice U32}
    (hExt : TermsPrivExt t₀ t₁) (h : term.Terms.constant t₁ n us = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ ∧ r.val < termLen t₂.scope := by
  unfold term.Terms.constant at h
  obtain ⟨ua, _, h⟩ := bind_eq_ok h
  exact terms_node_priv_ext hExt h (r := .const n (UniverseArgs.toList ua)) rfl

private theorem abstract_range_go_growth (p : U32 × U32) :
    ∀ (t : term.Terms) (e depth : U32) (cache : RangeMap) (out : U32 × term.Terms × RangeMap),
      term.Terms.abstract_range.go t e p depth cache = Result.ok out →
      GrowthBL t.scope out.2.1.scope := by
  partial_induct term.Terms.abstract_range.go
  intro go ih t e depth cache out h
  wind_using h [terms_node_growth']
  all_goals steps_with (ih _ _ _ _ _)
  all_goals growth_close h

private theorem terms_abstract_range_growth_bl {t₁ t₂ : term.Terms} {e lo hi r : U32}
    (h : term.Terms.abstract_range t₁ e lo hi = Result.ok (r, t₂)) : GrowthBL t₁.scope t₂.scope := by
  unfold term.Terms.abstract_range at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _⟩, hgo, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact abstract_range_go_growth _ _ _ _ _ _ hgo

theorem terms_abstract_range_growth {t₁ t₂ : term.Terms} {e lo hi r : U32}
    (h : term.Terms.abstract_range t₁ e lo hi = Result.ok (r, t₂)) : StorageGrowth t₁.scope t₂.scope :=
  (terms_abstract_range_growth_bl h).growth

theorem terms_abstract_range_priv_ext {t₀ t₁ t₂ : term.Terms} {e lo hi r : U32}
    (hExt : TermsPrivExt t₀ t₁) (he : e.val < termLen t₁.scope)
    (h : term.Terms.abstract_range t₁ e lo hi = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ ∧ r.val < termLen t₂.scope := by
  obtain ⟨hok2, hxN, hu2, -, hraw⟩ := abstract_range_ok hExt.1 h
  obtain ⟨raw, hraw0⟩ := hExt.1.terms.decodes e he
  exact ⟨hExt.scope_step hok2 hu2 (abstract_range_scope h) hxN (terms_abstract_range_growth_bl h),
    rawTermDenotes_lt hok2.terms.store (hraw raw hraw0)⟩

/-- The store a hint lookup returns with the node it found, or `s` when it found none. -/
abbrev foundStore {α β : Type} (s : scope_backend.Storage) :
    α ⊕ (β × scope_backend.Storage) → scope_backend.Storage
  | .inl _ => s
  | .inr p => p.2

/-- The store either side of an `intern_binary` chain step carries. -/
abbrev stepStore {α β : Type} : (α × scope_backend.Storage) ⊕ (β × scope_backend.Storage) →
    scope_backend.Storage
  | .inl p => p.2
  | .inr p => p.2

private theorem bound_candidates_growth (s : scope_backend.Storage) (i : U32) (hash : U64) (tag : U32)
    (ph : alloc.sync.Arc hint_index.HintIndex) (i1 : U32) (hi : hint_index.HintIndex) :
    ∀ iter out, scope_backend.Storage.intern_bound_loop0_loop0 iter s i hash tag ph i1 hi =
      Result.ok out → GrowthBL s (foundStore s out) := by
  partial_induct scope_backend.Storage.intern_bound_loop0_loop0
  intro loop ih iter out h
  wind_using h []
  all_goals first | exact ih _ _ h | growth_close h

private theorem bound_candidates_growth' {s : scope_backend.Storage} {i : U32} {hash : U64} {tag : U32}
    {ph : alloc.sync.Arc hint_index.HintIndex} {i1 : U32} {hi : hint_index.HintIndex} {iter} {out}
    (h : scope_backend.Storage.intern_bound_loop0_loop0 iter s i hash tag ph i1 hi = Result.ok out) :
    GrowthBL s (foundStore s out) :=
  bound_candidates_growth s i hash tag ph i1 hi iter out h

private theorem binary_candidates_growth (s : scope_backend.Storage) (kind : scope_backend.PackedKind)
    (binder : Bool) (tw : U64) (a b : U32) (len : Usize) (hash : U64) (tag : U32) (ib : Bool)
    (ph : alloc.sync.Arc hint_index.HintIndex) (nd : expr_ast.Node) (hi : hint_index.HintIndex) :
    ∀ iter out, scope_backend.Storage.intern_binary_loop0_loop0 iter s kind binder tw a b len hash tag ib
      ph nd hi = Result.ok out → GrowthBL s (foundStore s out) := by
  partial_induct scope_backend.Storage.intern_binary_loop0_loop0
  intro loop ih iter out h
  wind_using h []
  all_goals first | exact ih _ _ h | growth_close h

private theorem binary_candidates_growth' {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {tw : U64} {a b : U32} {len : Usize} {hash : U64} {tag : U32} {ib : Bool}
    {ph : alloc.sync.Arc hint_index.HintIndex} {nd : expr_ast.Node} {hi : hint_index.HintIndex} {iter}
    {out}
    (h : scope_backend.Storage.intern_binary_loop0_loop0 iter s kind binder tw a b len hash tag ib
      ph nd hi = Result.ok out) : GrowthBL s (foundStore s out) :=
  binary_candidates_growth s kind binder tw a b len hash tag ib ph nd hi iter out h

set_option maxHeartbeats 4000000 in
-- the extracted body unwinds into many returns, each closed by chaining growth facts
private theorem intern_bound_loop0_growth (s : scope_backend.Storage) (i : U32) (hash : U64)
    (tag : U32) :
    ∀ next r, scope_backend.Storage.intern_bound_loop0 next s i hash tag = Result.ok r →
      GrowthBL s r.2 := by
  partial_induct scope_backend.Storage.intern_bound_loop0
  intro loop ih next r h
  wind_using h [arena_push_growth, push_node_slow_growth, bound_candidates_growth']
  all_goals first | exact ih _ _ h | growth_close h

set_option maxHeartbeats 4000000 in
-- the extracted body unwinds into many returns, each closed by chaining growth facts
private theorem intern_binary_loop0_growth (s : scope_backend.Storage) (kind : scope_backend.PackedKind)
    (binder : Bool) (tw : U64) (a b : U32) (len : Usize) (hash : U64) (tag : U32) (ib : Bool) :
    ∀ next out, scope_backend.Storage.intern_binary_loop0 s kind binder tw a b len hash tag ib next =
      Result.ok out → GrowthBL s (stepStore out) := by
  partial_induct scope_backend.Storage.intern_binary_loop0
  intro loop ih next out h
  wind_using h [push_binary_inline_growth, push_node_slow_growth, binary_candidates_growth']
  all_goals first | exact ih _ _ h | growth_close h

private theorem intern_binary_loop0_growth' {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {tw : U64} {a b : U32} {len : Usize} {hash : U64} {tag : U32} {ib : Bool} {next}
    {out}
    (h : scope_backend.Storage.intern_binary_loop0 s kind binder tw a b len hash tag ib next =
      Result.ok out) : GrowthBL s (stepStore out) :=
  intern_binary_loop0_growth s kind binder tw a b len hash tag ib next out h

private theorem intern_bound_growth {s : scope_backend.Storage} {i : U32}
    {r : Option U32 × scope_backend.Storage}
    (h : scope_backend.Storage.intern_bound s i = Result.ok r) : GrowthBL s r.2 := by
  unfold scope_backend.Storage.intern_bound at h
  wind_using h []
  all_goals exact intern_bound_loop0_growth _ _ _ _ _ _ h

private theorem intern_binary_growth {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {tw : U64} {a b : U32} {r : Option U32 × scope_backend.Storage}
    (h : scope_backend.Storage.intern_binary s kind binder tw a b = Result.ok r) : GrowthBL s r.2 := by
  unfold scope_backend.Storage.intern_binary at h
  wind_using h [intern_binary_loop0_growth']
  all_goals growth_close h

private theorem storage_intern_growth_bl {s s' : scope_backend.Storage} {sh : scope_store.Shape}
    {o : Option U32}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s sh = Result.ok (o, s')) :
    GrowthBL s s' := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at h
  wind_using h []
  all_goals first
    | exact intern_bound_growth h
    | exact intern_binary_growth h
    | exact storage_node_growth h
    | growth_close h

theorem storage_intern_growth {s s' : scope_backend.Storage} {sh : scope_store.Shape}
    {o : Option U32}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s sh = Result.ok (o, s')) :
    StorageGrowth s s' :=
  (storage_intern_growth_bl h).growth

private theorem store_intern_growth {s : scope_backend.Storage} {sh : scope_store.Shape}
    {r : Option U32 × scope_backend.Storage}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s sh = Result.ok r) :
    GrowthBL s r.2 :=
  storage_intern_growth_bl (o := r.1) h

private theorem save_abstract_growth {s s' : scope_backend.Storage} {e target depth v : U32}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract s e target depth v =
      Result.ok s') : GrowthBL s s' := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract at h
  wind_using h []
  all_goals growth_close h

private theorem close_atom_growth (target : U32) :
    ∀ (s : scope_backend.Storage) (e depth : U32) (res : Option U32 × scope_backend.Storage),
      verified_scope_engine.close_atom
        scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e target depth = Result.ok res →
      GrowthBL s res.2 := by
  partial_induct verified_scope_engine.close_atom
  intro go ih s e depth res h
  wind_using h [store_intern_growth, save_abstract_growth]
  all_goals steps_with (ih _ _ _ _)
  all_goals growth_close h

private theorem close_atom_growth' {s : scope_backend.Storage} {e target depth : U32}
    {res : Option U32 × scope_backend.Storage}
    (h : verified_scope_engine.close_atom
      scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e target depth = Result.ok res) :
    GrowthBL s res.2 :=
  close_atom_growth target s e depth res h

private theorem adapter_close_growth {t t' : term.Terms} {e var depth r : U32}
    (h : term.scope_adapter.close t e var depth = Result.ok (r, t')) : GrowthBL t.scope t'.scope := by
  unfold term.scope_adapter.close scope_backend.Storage.close at h
  wind_using h [terms_node_growth', close_atom_growth']
  all_goals growth_close h

private theorem terms_abstract_free_growth_bl {t₁ t₂ : term.Terms} {e var depth r : U32}
    (h : term.Terms.abstract_free t₁ e var depth = Result.ok (r, t₂)) : GrowthBL t₁.scope t₂.scope := by
  unfold term.Terms.abstract_free at h
  wind_using h []
  all_goals first | exact adapter_close_growth h | growth_close h

theorem terms_abstract_free_growth {t₁ t₂ : term.Terms} {e var depth r : U32}
    (h : term.Terms.abstract_free t₁ e var depth = Result.ok (r, t₂)) : StorageGrowth t₁.scope t₂.scope :=
  (terms_abstract_free_growth_bl h).growth

theorem terms_abstract_free_priv_ext {t₀ t₁ t₂ : term.Terms} {e var depth r : U32}
    (hExt : TermsPrivExt t₀ t₁) (he : e.val < termLen t₁.scope)
    (h : term.Terms.abstract_free t₁ e var depth = Result.ok (r, t₂)) :
    TermsPrivExt t₀ t₂ ∧ r.val < termLen t₂.scope := by
  obtain ⟨hok2, hxN, hu2, hraw⟩ := abstract_free_ok hExt.1 h
  obtain ⟨raw, hraw0⟩ := hExt.1.terms.decodes e he
  exact ⟨hExt.scope_step hok2 hu2 (abstract_free_scope h) hxN (terms_abstract_free_growth_bl h),
    rawTermDenotes_lt hok2.terms.store (hraw raw hraw0)⟩

theorem term_node_arena_growth {a b : term.Terms} {node i}
    (call : term.Terms.node a node = Result.ok (i, b)) : TermArenaGrowth a b := by
  refine ⟨(terms_node_growth call).growth, ?_⟩
  rw [terms_node_scope call]
  exact .refl _

theorem LevelSteps.arena_growth {a b : term.Terms} (steps : LevelSteps a b) : TermArenaGrowth a b := by
  induction steps with
  | refl => exact .refl _
  | step _ call ih => exact ih.trans (term_level_arena_growth call)

private theorem max_level_growth {a h x y o b k} (call : verified_level_store.make_max a h x y = Result.ok (o, b, k)) :
    ArenaGrowth a b := by
  unfold verified_level_store.make_max at call
  repeat' split at call
  all_goals first | exact level_intern_growth call | cases Result.ok_injective call; exact .refl _

private theorem imax_level_growth {a h x y o b k} (call : verified_level_store.make_imax a h x y = Result.ok (o, b, k)) :
    ArenaGrowth a b := by
  unfold verified_level_store.make_imax at call
  repeat' split at call
  all_goals try (cases Result.ok_injective call; exact .refl _)
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · exact max_level_growth call
  · exact level_intern_growth call

private theorem level_substitute_growth (ps us : Slice U32) : ∀ a h i out,
    verified_level_subst.substitute a h i ps us = Result.ok out → ArenaGrowth a out.2.1 := by
  partial_induct verified_level_subst.substitute
  intro sub ih a h i out call
  rcases out with ⟨o, b, k⟩
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨node, _, call⟩ := bind_eq_ok call
  obtain ⟨path, choose, call⟩ := bind_eq_ok call
  cases node with
  | Zero => cases Result.ok_injective choose; cases Result.ok_injective call; exact .refl _
  | Param n =>
    obtain ⟨v, _, choose⟩ := bind_eq_ok choose
    cases v <;> cases Result.ok_injective choose <;> cases Result.ok_injective call <;> exact .refl _
  | Succ j =>
    obtain ⟨⟨idx, a1, h1⟩, left, choose⟩ := bind_eq_ok choose
    cases idx with
    | none => cases Result.ok_injective choose; cases Result.ok_injective call; exact ih _ _ _ _ left
    | some v =>
      obtain ⟨⟨_, _, _⟩, intern, choose⟩ := bind_eq_ok choose
      cases Result.ok_injective choose
      cases Result.ok_injective call
      exact (ih _ _ _ _ left).trans (level_intern_growth intern)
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
      | some v => first | exact both.trans (max_level_growth call) | exact both.trans (imax_level_growth call)

theorem subst_level_growth {t b e ps us i} (call : term.Terms.subst_level t e ps us = Result.ok (i, b)) :
    TermArenaGrowth t b := by
  unfold term.Terms.subst_level at call
  obtain ⟨⟨_, _⟩, sub, call⟩ := bind_eq_ok call
  unfold term.Universes.subst_level at sub
  dsimp only at sub
  split at sub
  · obtain ⟨⟨_, _, _⟩, run, sub⟩ := bind_eq_ok sub
    obtain ⟨_, _, sub⟩ := bind_eq_ok sub
    cases Result.ok_injective sub
    cases Result.ok_injective call
    exact ⟨.refl _, level_substitute_growth _ _ _ _ _ _ run⟩
  · obtain ⟨_, _, sub⟩ := bind_eq_ok sub
    exact (fail_not_ok sub).elim

private theorem subst_level_growth' {t : term.Terms} {e : U32} {ps us : Slice U32} {r : U32 × term.Terms}
    (call : term.Terms.subst_level t e ps us = Result.ok r) : TermArenaGrowth t r.2 :=
  subst_level_growth (i := r.1) call

private theorem subst_levels_loop_growth (ps us : Slice U32) :
    ∀ iter t v (out : term.Terms × alloc.vec.Vec U32),
      term.Terms.instantiate_levels.subst_levels_loop ps us iter t v = Result.ok out →
      TermArenaGrowth t out.1 := by
  partial_induct term.Terms.instantiate_levels.subst_levels_loop
  intro loop ih iter t v out call
  obtain ⟨⟨arg, next⟩, _, call⟩ := bind_eq_ok call
  cases arg with
  | none => cases Result.ok_injective call; exact .refl _
  | some l =>
    obtain ⟨⟨i, t'⟩, sub, call⟩ := bind_eq_ok call
    obtain ⟨v', _, call⟩ := bind_eq_ok call
    exact (subst_level_growth sub).trans (ih next t' v' out call)

theorem subst_levels_growth {t : term.Terms} {ls ps us : Slice U32}
    {r : expr_ast.universe_args.UniverseArgs × term.Terms}
    (call : term.Terms.instantiate_levels.subst_levels t ls ps us = Result.ok r) : TermArenaGrowth t r.2 := by
  unfold term.Terms.instantiate_levels.subst_levels at call
  obtain ⟨iter, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨t1, v1⟩, loop, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact subst_levels_loop_growth ps us iter t _ (t1, v1) loop

private theorem term_node_arena_growth' {t : term.Terms} {nd : expr_ast.Node} {r : U32 × term.Terms}
    (call : term.Terms.node t nd = Result.ok r) : TermArenaGrowth t r.2 :=
  term_node_arena_growth (i := r.1) call

private theorem instantiate_go_growth (ps us : Slice U32) :
    ∀ t e cache (out : U32 × term.Terms × InstMap),
      term.Terms.instantiate_levels.go t e ps us cache = Result.ok out →
      TermArenaGrowth t out.2.1 := by
  partial_induct term.Terms.instantiate_levels.go
  intro go ih t e cache out h
  unwind h using [subst_level_growth', subst_levels_growth, term_node_arena_growth']
  all_goals steps_with (ih _ _ _ _)
  all_goals term_growth_close h

private theorem instantiate_go_growth' {t : term.Terms} {e : U32} {ps us : Slice U32} {cache : InstMap}
    {out : U32 × term.Terms × InstMap}
    (call : term.Terms.instantiate_levels.go t e ps us cache = Result.ok out) : TermArenaGrowth t out.2.1 :=
  instantiate_go_growth ps us t e cache out call

theorem terms_instantiate_levels_growth {a b : term.Terms} {e i : U32} {ps us : Slice U32}
    (call : term.Terms.instantiate_levels a e ps us = Result.ok (i, b)) :
    TermArenaGrowth a b := by
  unfold term.Terms.instantiate_levels at call
  wind_using call [instantiate_go_growth']
  all_goals term_growth_close call

end Layered.Check
