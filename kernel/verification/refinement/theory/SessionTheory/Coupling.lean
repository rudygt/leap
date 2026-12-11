module

public import SessionTheory.Ledger
public import SessionTheory.Lift

/-!
# The coupling across a step

Theory paper §4.3: `CutSem` at the next cut from `CutSem` at the predecessor and the new rows'
evidence (T10), the quotient-equation clause across a step that adds no quotient head (T10′),
and the reserved clauses across a step whose rows take no reserved name (T11).
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement Layered.Check

variable {H : Type} (index : H → Nat)

/-- T10. -/
theorem cutSem_step {W₀ W₁ : TWorld} {h : Cut H} {q : RecordView H} {ext : W₀.E.as ⟶ W₁.E.as}
    {added : List (Placement × RoleCoord (ζ := W₁.ζ))}
    (hwf : CutWF index (h.snoc q)) (hE₀ : EnvWF W₀.E) (hE₁ : EnvWF W₁.E)
    (hcat : CatOK index h W₀) (hB : BindingsExtendT W₀ W₁ ext added) (hS : CutSem index h W₀)
    (h1 : ∀ r ∈ q.placed index, r.safeRecord = true →
      RowReads index (W₁.logical index hE₁ (h.snoc q) r.cells List.nil .nil) r.row r.occ)
    (h2 : ∀ {ι} (η : Head W₀.ζ (.inductive ι)) d₁, W₁.indDecor (η.map ext.sigs) = some d₁ →
      ∃ d₀, W₀.indDecor η = some d₀ ∧ d₁ = d₀.map ext)
    (h3 : ∀ p ∈ added, ∀ {ι} (η : Head W₁.ζ (.inductive ι)) s c, p.2 = .ctor η s c →
      ∃ r ∈ q.placed index, r.occ = p.1 ∧ ∃ parent np nf, r.row.kind = .ctor parent np nf)
    (h4 : ∀ p ∈ added, ∀ η : Head W₁.ζ .quot,
      (p.2 = .quotTy η → ∃ r ∈ q.placed index, r.occ = p.1 ∧ r.name = `Quot) ∧
      (p.2 = .quotMk η → ∃ r ∈ q.placed index, r.occ = p.1 ∧ r.name = `Quot.mk) ∧
      (p.2 = .quotLift η → ∃ r ∈ q.placed index, r.occ = p.1 ∧ r.name = `Quot.lift) ∧
      (p.2 = .quotInd η → ∃ r ∈ q.placed index, r.occ = p.1 ∧ r.name = `Quot.ind))
    (h4one : ∀ η₁ η₂ : Head W₁.ζ .quot, η₁ = η₂)
    (h4eq : ∀ (ηQ : Head W₁.ζ .quot) (c : Cells H) occ (ηEq : Head W₁.ζ (.inductive Eq.sig)),
      (W₁.chk index (h.snoc q) c).support `Eq = some occ →
      W₁.coord occ = some (.ind ηEq ⟨0, by decide⟩) → (W₁.E.get ηQ).eqHead = ηEq)
    (h5 : ∀ c : Cells H, Reserved W₁ (W₁.chk index (h.snoc q) c))
    (h6 : PropProjMotiveOKStable W₁.E W₁.pre W₁.indDecor) :
    CutSem index (h.snoc q) W₁ := by
  -- A row of the next cut is old or new; an old row's `W₁` coordinate is a mapped one.
  have hsplit : ∀ {r : PlacedRow H}, r ∈ (h.snoc q).rows index →
      r ∈ h.rows index ∨ r ∈ q.placed index := fun hr => List.mem_append.mp hr
  have hnewEq : ∀ {r r' : PlacedRow H}, r ∈ (h.snoc q).rows index → r' ∈ q.placed index →
      r'.occ = r.occ → r' = r := fun hr hr' ho =>
    nodup_map_inj hwf.occs (List.mem_append_right _ hr') hr ho
  refine ⟨?rows, ?ctorKind, ?quotName, h4one, h4eq, h5, h6⟩
  case rows =>
    intro hE r hr hsafe
    rcases hsplit hr with hold | hnew
    · have h₀ := hS.rows hE₀ r hold hsafe
      refine rowReads_lift index (L₀ := W₀.logical index hE₀ h r.cells List.nil .nil)
        (L₁ := W₁.logical index hE (h.snoc q) r.cells List.nil .nil) ext
        (tableExt_step index hB (CellsLe.refl _))
        (fun _ _ h => h) (fun _ _ h => h) (fun η d₁ hd => h2 η d₁ hd) h₀
    · exact h1 r hnew hsafe
  case ctorKind =>
    intro r ι η s c hr hco
    rcases hB.2.2.2.2.1 r.occ _ hco with ⟨rc₀, h₀, hmap⟩ | hadd
    · cases rc₀ <;> simp only [RoleCoord.map, reduceCtorEq] at hmap
      rename_i ι₀ η₀ s₀ c₀
      exact hS.ctorKind r η₀ s₀ c₀ (old_of_coord index hcat hwf hr h₀) h₀
    · obtain ⟨r', hr', ho, hk⟩ := h3 _ hadd η s c rfl
      rw [hnewEq hr hr' ho] at hk
      exact hk
  case quotName =>
    intro r η hr
    have hold : ∀ rc₁ : RoleCoord (ζ := W₁.ζ), W₁.coord r.occ = some rc₁ →
        (∃ rc₀, W₀.coord r.occ = some rc₀ ∧ rc₁ = rc₀.map ext.sigs) ∨ (r.occ, rc₁) ∈ added :=
      fun rc₁ h => hB.2.2.2.2.1 r.occ rc₁ h
    refine ⟨fun hco => ?_, fun hco => ?_, fun hco => ?_, fun hco => ?_⟩
    · rcases hold _ hco with ⟨rc₀, h₀, hmap⟩ | hadd
      · cases rc₀ <;> simp only [RoleCoord.map, reduceCtorEq] at hmap
        rename_i η₀
        exact (hS.quotName r η₀ (old_of_coord index hcat hwf hr h₀)).1 h₀
      · obtain ⟨r', hr', ho, hn⟩ := (h4 _ hadd η).1 rfl
        rw [← hnewEq hr hr' ho]; exact hn
    · rcases hold _ hco with ⟨rc₀, h₀, hmap⟩ | hadd
      · cases rc₀ <;> simp only [RoleCoord.map, reduceCtorEq] at hmap
        rename_i η₀
        exact (hS.quotName r η₀ (old_of_coord index hcat hwf hr h₀)).2.1 h₀
      · obtain ⟨r', hr', ho, hn⟩ := (h4 _ hadd η).2.1 rfl
        rw [← hnewEq hr hr' ho]; exact hn
    · rcases hold _ hco with ⟨rc₀, h₀, hmap⟩ | hadd
      · cases rc₀ <;> simp only [RoleCoord.map, reduceCtorEq] at hmap
        rename_i η₀
        exact (hS.quotName r η₀ (old_of_coord index hcat hwf hr h₀)).2.2.1 h₀
      · obtain ⟨r', hr', ho, hn⟩ := (h4 _ hadd η).2.2.1 rfl
        rw [← hnewEq hr hr' ho]; exact hn
    · rcases hold _ hco with ⟨rc₀, h₀, hmap⟩ | hadd
      · cases rc₀ <;> simp only [RoleCoord.map, reduceCtorEq] at hmap
        rename_i η₀
        exact (hS.quotName r η₀ (old_of_coord index hcat hwf hr h₀)).2.2.2 h₀
      · obtain ⟨r', hr', ho, hn⟩ := (h4 _ hadd η).2.2.2 rfl
        rw [← hnewEq hr hr' ho]; exact hn

/-- T10′. -/
theorem quotEq_step {W₀ W₁ : TWorld} {h : Cut H} {q : RecordView H} {ext : W₀.E.as ⟶ W₁.E.as}
    {added : List (Placement × RoleCoord (ζ := W₁.ζ))}
    (hwf : CutWF index (h.snoc q)) (hB : BindingsExtendT W₀ W₁ ext added)
    (h0 : ∀ p ∈ added, ∃ r ∈ q.placed index, r.occ = p.1)
    (hquot : ∀ η₁ : Head W₁.ζ .quot, ∃ η₀ : Head W₀.ζ .quot, η₁ = η₀.map ext.sigs)
    (hname : ∀ r ∈ q.placed index, r.name ≠ `Eq)
    (hS : ∀ (ηQ : Head W₀.ζ .quot) (c : Cells H) occ (ηEq : Head W₀.ζ (.inductive Eq.sig)),
      (W₀.chk index h c).support `Eq = some occ →
      W₀.coord occ = some (.ind ηEq ⟨0, by decide⟩) → (W₀.E.get ηQ).eqHead = ηEq) :
    ∀ (ηQ : Head W₁.ζ .quot) (c : Cells H) occ (ηEq : Head W₁.ζ (.inductive Eq.sig)),
      (W₁.chk index (h.snoc q) c).support `Eq = some occ →
      W₁.coord occ = some (.ind ηEq ⟨0, by decide⟩) → (W₁.E.get ηQ).eqHead = ηEq := by
  intro ηQ c occ ηEq hs hco
  obtain ⟨hs₀, rc₀, h₀, h₁⟩ := chk_support_step index hB h0 hwf hname hs
  rw [hco, Option.some.injEq] at h₁
  cases rc₀ <;> simp only [RoleCoord.map, reduceCtorEq] at h₁
  rename_i ι₀ η₀ s₀
  obtain ⟨rfl, hη, hs⟩ := by simpa using h₁
  obtain ⟨ηQ₀, rfl⟩ := hquot ηQ
  have hEq := hS ηQ₀ c occ η₀ hs₀ (by rw [h₀]; congr 2; exact Fin.ext (by simp))
  rw [Env.get_map ext]
  cases hq : W₀.E.get ηQ₀
  simp only [hq, Entry.eqHead] at hEq
  subst hEq
  exact (eq_of_heq hη).symm

/-! ### T11 -/

/-- `reserved_lift`: the reserved clauses move along a table extension when every reserved
spelling the new table supports is supported by the old one at a mapped coordinate. -/
theorem reserved_lift {W₀ W₁ : TWorld} {B₀ : BindingTable H W₀.E W₀.pre}
    {B₁ : BindingTable H W₁.E W₁.pre} {ext : W₀.E.as ⟶ W₁.E.as} (hext : TableExt B₀ B₁ ext)
    (hsupp : ∀ sp ∈ [`Nat, `Nat.zero, `Nat.succ, `Bool, `Eq], ∀ occ, B₁.support sp = some occ →
      B₀.support sp = some occ ∧ ∃ rc₀, B₀.coord occ = some rc₀ ∧
        B₁.coord occ = some (rc₀.map ext.sigs))
    (hR : Reserved W₀ B₀) : Reserved W₁ B₁ where
  nat occ hs := by
    obtain ⟨hs₀, -⟩ := hsupp `Nat (by simp) occ hs
    obtain ⟨natT, hC, hN⟩ := hR.nat occ hs₀
    refine ⟨natT.map ext.sigs, litC_map hext hC, fun k => ?_⟩
    obtain ⟨t, ht, hty⟩ := hN k
    exact ⟨t.map ext.sigs, litN_map hext k ht, by simpa using hty.map ext⟩
  zero occ hs := by
    obtain ⟨hs₀, -⟩ := hsupp `Nat.zero (by simp) occ hs
    obtain ⟨t, ht⟩ := hR.zero occ hs₀
    exact ⟨t.map ext.sigs, litC_map hext ht⟩
  succ occ hs := by
    obtain ⟨hs₀, -⟩ := hsupp `Nat.succ (by simp) occ hs
    obtain ⟨t, ht⟩ := hR.succ occ hs₀
    exact ⟨t.map ext.sigs, litC_map hext ht⟩
  bool occ hs := by
    obtain ⟨hs₀, -⟩ := hsupp `Bool (by simp) occ hs
    obtain ⟨boolT, bt, bf, h1, h2, h3, h4, h5⟩ := hR.bool occ hs₀
    exact ⟨boolT.map ext.sigs, bt.map ext.sigs, bf.map ext.sigs, litC_map hext h1,
      litC_map hext h2, litC_map hext h3, by simpa using h4.map ext, by simpa using h5.map ext⟩
  eq occ rc hs hco := by
    obtain ⟨hs₀, rc₀, h₀, h₁⟩ := hsupp `Eq (by simp) occ hs
    rw [hco, Option.some.injEq] at h₁
    obtain ⟨ηEq, rfl, hblk⟩ := hR.eq occ rc₀ hs₀ h₀
    refine ⟨ηEq.map ext.sigs, h₁, ?_⟩
    rw [block_map ext, hblk]
    exact Eq.block_map _

/-- T11. -/
theorem reserved_step {W₀ W₁ : TWorld} {h : Cut H} {q : RecordView H} {ext : W₀.E.as ⟶ W₁.E.as}
    {added : List (Placement × RoleCoord (ζ := W₁.ζ))}
    (hwf : CutWF index (h.snoc q)) (hB : BindingsExtendT W₀ W₁ ext added)
    (hS : CutSem index h W₀)
    (h0 : ∀ p ∈ added, ∃ r ∈ q.placed index, r.occ = p.1)
    (hname : ∀ r ∈ q.placed index,
      r.name ∉ [`Nat, `Nat.zero, `Nat.succ, `Bool, `Bool.true, `Bool.false, `Eq]) :
    ∀ c, Reserved W₁ (W₁.chk index (h.snoc q) c) := by
  intro c
  refine reserved_lift (tableExt_step index hB (CellsLe.refl _))
    ?_ (hS.reserved c)
  intro sp hsp occ hs
  have hn : ∀ r ∈ q.placed index, r.name ≠ sp := by
    intro r hr he
    apply hname r hr
    rw [he]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsp ⊢
    rcases hsp with h | h | h | h | h <;> simp [h]
  obtain ⟨hs₀, rc₀, h₀, h₁⟩ := chk_support_step index hB h0 hwf hn hs
  exact ⟨hs₀, rc₀, h₀, h₁⟩

end Leap.SessionTheory
