module

public import ModuleTheory.Invariant
public import ModuleTheory.Extension

/-!
# Transporting a certified step (X0 dispatch)

Every case of `StepRecordAt` is a step of one of the shapes of X0: a constant, a quotient type and
a block add one entry with all new bindings at its head; a quotient member binds one role of the
captured family's head; a flagged record binds nothing. So a certified step at a home transports
along any world morphism out of the home's predecessor, given vacant target placements and, for a
quotient member, a vacant member role in the target.
-/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Leap.EndStatement Leap.SessionTheory Layered.Check

theorem envWF_of_heq {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} (hζ : ζ₁ = ζ₂) (h : HEq E₁ E₂)
    (wf : EnvWF E₁) : EnvWF E₂ := by
  subst hζ
  cases h
  exact wf

theorem entryWF_of_snoc {ζ : Sigs} {sig : Sig} {E : Env ζ} {e : Entry ζ sig}
    (wf : EnvWF (E.snoc e)) : EntryWF E e := by
  cases wf
  assumption

theorem cast_here_position {ζ ζ' : Sigs} {sig : Sig} (h : ζ' = ζ.snoc sig) :
    (h ▸ (Head.here : Head (ζ.snoc sig) sig) : Head ζ' sig).position = ζ.length := by
  subst h
  rfl

theorem roleCoord_map_self {ζ₀ ζ₁ : Sigs} (hζ : ζ₁ = ζ₀) (p : ζ₀ ⟶ ζ₁) (rc : RoleCoord (ζ := ζ₀)) :
    HEq (rc.map p) rc := by
  subst hζ
  rw [sigsPrefix_self_eq_refl p, roleCoord_map_refl]

/-- Two lists of new bindings of one step have the same members. -/
theorem bindings_members {W₀ W₁ : TWorld} {ext ext' : W₀.E.as ⟶ W₁.E.as}
    {l l' : List (Placement × RoleCoord (ζ := W₁.ζ))}
    (h : BindingsExtendT W₀ W₁ ext l) (h' : BindingsExtendT W₀ W₁ ext' l') (p) :
    p ∈ l ↔ p ∈ l' := by
  rw [envPrefix_eq ext ext'] at h
  obtain ⟨o, rc⟩ := p
  rw [bindingsExtend_mem_iff h, bindingsExtend_mem_iff h']

theorem bindingsExtend_congr {W₀ W₁ : TWorld} {ext : W₀.E.as ⟶ W₁.E.as}
    {l l' : List (Placement × RoleCoord (ζ := W₁.ζ))} (same : ∀ p, p ∈ l ↔ p ∈ l')
    (h : BindingsExtendT W₀ W₁ ext l) : BindingsExtendT W₀ W₁ ext l' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, h3, h4, ?_, ?_, h7⟩
  · intro o rc hc
    rcases h5 o rc hc with old | new
    · exact .inl old
    · exact .inr ((same _).mp new)
  · intro p hp
    exact h6 p ((same p).mpr hp)

/-- `Ext` reads its list of new bindings only through its members. -/
theorem ext_congr {Ws₀ Ws₁ Wt₀ Wt₁ : TWorld} {φ : Placement → Placement} {m : WMor Ws₀ Wt₀ φ}
    {exts : Ws₀.E.as ⟶ Ws₁.E.as} {l l' : List (Placement × RoleCoord (ζ := Ws₁.ζ))}
    (same : ∀ p, p ∈ l ↔ p ∈ l') (h : Ext m exts l Wt₁) : Ext m exts l' Wt₁ := by
  obtain ⟨extt, m₁, square, binds, heads, decor⟩ := h
  refine ⟨extt, m₁, square, bindingsExtend_congr ?_ binds, heads, decor⟩
  intro p
  simp only [List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, (same q).mp hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, (same q).mpr hq, rfl⟩

section

variable {fullInd : Bool} {C : CaptureData Nat} {h t : ModuleCut Nat} {q : RecordView Nat}
  {occ : Nat → Placement} {sites : RecordSites} {keep : Bool}
  {Ws₀ Ws₁ Wt₀ : TWorld} {φ : Placement → Placement}

/-- X0 for a certified step: it transports along any morphism out of its predecessor. -/
theorem ext_of_stepRecord (m : WMor Ws₀ Wt₀ φ)
    (step : StepRecordAt fullInd C h t q occ sites keep Ws₀ Ws₁) (wf₁ : EnvWF Ws₁.E)
    {exts : Ws₀.E.as ⟶ Ws₁.E.as} {addeds : List (Placement × RoleCoord (ζ := Ws₁.ζ))}
    (hb : BindingsExtendT Ws₀ Ws₁ exts addeds)
    (reflect : ∀ {ι} (η : Head Ws₀.ζ (.inductive ι)) d₁, Ws₁.indDecor (η.map exts.sigs) = some d₁ →
      ∃ d₀, Ws₀.indDecor η = some d₀ ∧ d₁ = d₀.map exts)
    (vacantT : ∀ p ∈ addeds, Wt₀.coord (φ p.1) = none)
    (places : ∀ {p q : Placement × RoleCoord (ζ := Ws₁.ζ)},
      p ∈ addeds → q ∈ addeds → φ p.1 = φ q.1 → p.1 = q.1)
    (vacantRole : ∀ sig k, q.submittedSafe = true → q.submitted = .quotient sig k →
      MemberVacant C (occ 0) m)
    (wf : EnvWF Wt₀.E) :
    ∃ Wt₁, Ext m exts addeds Wt₁ ∧ EnvWF Wt₁.E := by
  /- A step adding one entry with all its new bindings at the new head. -/
  have snocCase : ∀ {sig} (e : Entry Ws₀.ζ sig) (hζ : Ws₁.ζ = Ws₀.ζ.snoc sig)
      (hE : HEq Ws₁.E (Ws₀.E.snoc e)) {ext : Ws₀.E.as ⟶ Ws₁.E.as}
      {l : List (Placement × RoleCoord (ζ := Ws₁.ζ))}, BindingsExtendT Ws₀ Ws₁ ext l →
      (∀ p ∈ l, p.2.entryIndex = Ws₀.ζ.length) → ∃ Wt₁, Ext m exts addeds Wt₁ ∧ EnvWF Wt₁.E := by
    intro sig e hζ hE ext l hb' new
    have same := bindings_members hb hb'
    obtain ⟨Wt₁, hext, hwf, -⟩ := ext_exists_snoc m hζ hE hb (fun p hp => new p ((same p).mp hp)) reflect
      vacantT places wf (entryWF_of_snoc (envWF_of_heq hζ hE wf₁))
    exact ⟨Wt₁, hext, hwf⟩
  /- Constants: one new entry with one role at its head. -/
  have constCase : ∀ {o sigSite valueSite} {sig : SignatureView Nat} {value isThm} {kind : ConstKind},
      StepConstAt C h o sigSite valueSite sig value isThm kind Ws₀ Ws₁ →
      ∃ Wt₁, Ext m exts addeds Wt₁ ∧ EnvWF Wt₁.E := by
    intro o sigSite valueSite sig value isThm kind step
    obtain ⟨_, _, _, entry, _, _, _, _, hζ, hE, ext, hb'⟩ := step
    refine snocCase entry hζ hE hb' ?_
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact cast_here_position hζ
  unfold StepRecordAt at step
  split at step
  · exact step.elim
  · obtain ⟨hζ, hE, ext, -, hb'⟩ := step
    have same := bindings_members hb hb'
    have empty : addeds = [] := List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
      have := (same p).mp hp
      cases this
    subst empty
    exact ext_exists_refl m hζ hE hb reflect wf
  case h_3 => exact constCase step
  case h_4 => exact constCase step
  case h_5 => exact constCase step
  case h_6 => exact constCase step
  case h_7 =>
    obtain ⟨_, ηEq, _, _, _, _, _, _, _, _, _, _, _, _, hζ, hE, _, _, ext, hb'⟩ := step
    refine snocCase (.quot ηEq) hζ hE hb' ?_
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact cast_here_position hζ
  case h_8 =>
    rename_i sig k _ hs hq
    obtain ⟨_, ηQ, family, _, _, _, _, _, hkind, hne, _, hfam, hcoord, _, _, _, _, _, hζ, hE, ext, hb'⟩ :=
      step
    have same := bindings_members hb hb'
    have hb'' := bindingsExtend_congr same hb
    refine (ext_exists_bindRole m hζ hE hb'' reflect ?_
      (vacantT _ ((same _).mpr (List.mem_singleton_self _))) wf).imp fun Wt₁ hw =>
        ⟨ext_congr (fun p => (same p).symm) hw.1, hw.2.1⟩
    intro rc' hrc'
    rw [eq_of_heq (hrc'.symm.trans (roleCoord_map_self hζ ext.sigs _)), quotRole_mapHead]
    have := vacantRole sig k hs hq ηQ family (by rw [hkind]; exact hne) hfam hcoord
    rw [hkind] at this
    exact this
  case h_9 =>
    obtain ⟨ι, I, hζ, hE, decor, ext, _, _, hb', _⟩ := step
    refine snocCase (.inductive I) hζ hE hb' ?_
    intro p hp
    exact (blockRoles_entryIndex hp).trans (cast_here_position hζ)
  all_goals exact step.elim

end

end Leap.ModuleTheory
