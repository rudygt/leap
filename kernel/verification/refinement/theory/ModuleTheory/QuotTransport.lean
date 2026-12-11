module

public import ModuleTheory.StepTransport
import Mathlib.Tactic.FinCases

/-!
# Transporting a quotient step (X2)

A quotient member step at the home binds one role of its family's head; along a world morphism the
receiver binds the mapped role of the mapped head at the placed occurrence, reading the signature
at the placed capture and the quotient prerequisites at the placed operands. The head
specifications move with the head (their only environment dependence is the family's `Eq`).
-/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Layered.Check Leap.EndStatement Leap.SessionTheory

/-- The head specification of a quotient role along a head renaming. -/
theorem quotHeadSpec_mapHead {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {r : HeadRen ζ₁ ζ₂}
    (hE : EnvMap E₁ E₂ r) {η : Head ζ₁ .quot} {k : KQuotKind} {ℓ : Nat} {ls : List (Level ℓ)}
    {H : HeadSpec ζ₁ ℓ} (h : quotHeadSpec E₁ η k ls = some H) :
    ∃ H', quotHeadSpec E₂ (r.apply η) k ls = some H' ∧ H'.type = H.type.mapHead r := by
  cases k <;> rcases ls with _ | ⟨u, _ | ⟨v, _ | ⟨w, rest⟩⟩⟩ <;>
    simp only [quotHeadSpec, Option.some.injEq, reduceCtorEq] at h ⊢ <;> subst h <;>
    refine ⟨_, rfl, ?_⟩ <;>
    simp [HeadSpec.type, Expr.mapHead, Quot.relType, Quot.compatType, Quot.motiveType,
      Quot.minorType, hE.get_eqHead η]
  all_goals constructor <;> (funext i; fin_cases i <;> rfl)

/-- The level-parameter instance of a quotient role's specification at a renamed arity. -/
theorem quotSpec_arity {ζ : Sigs} {E : Env ζ} {η : Head ζ .quot} {k : KQuotKind} {n n' : Nat}
    (h : n = n') {A : Expr ζ n 0} {H : HeadSpec ζ n}
    (spec : quotHeadSpec E η k ((List.finRange n).map Level.param) = some H)
    (conv : E[.nil] ⊢ A ≡ H.type typ) :
    ∃ H', quotHeadSpec E η k ((List.finRange n').map Level.param) = some H' ∧
      (E[.nil] ⊢ arityExpr h A ≡ H'.type typ) := by
  subst h
  exact ⟨H, spec, conv⟩

/-- The quotient prerequisites of a placed site: each handle relocated. -/
def QuotOperands.reloc (ρ : Reloc) (ops : QuotOperands) : QuotOperands :=
  ⟨ρ.decl ops.eqFormer, ops.family.map ρ.decl, ops.mkHandle.map ρ.decl⟩

/-- The recorded prerequisite edges of a site, each placed, bind the placed capture. -/
theorem QuotOperands.bind_placed {φ : Placement → Placement} {ρ : Reloc} {c c' : Capture Nat}
    {ops : QuotOperands}
    (refs : ∀ n ∈ ops.handles, ∀ p, resolveAt c n = some p → resolveAt c' (ρ.decl n) = some (φ p))
    {q : QuotCapture} (h : ops.Bind c q) : (ops.reloc ρ).Bind c' (q.map φ) := by
  obtain ⟨hf, hfam, hmk⟩ := h
  refine ⟨refs _ (List.mem_cons_self ..) _ hf, ?_, ?_⟩
  · rcases hfam with ⟨h₁, h₂⟩ | ⟨n, p, h₁, h₂, h₃⟩
    · exact .inl ⟨by simp [QuotOperands.reloc, h₁], by simp [QuotCapture.map, h₂]⟩
    · exact .inr ⟨ρ.decl n, φ p, by simp [QuotOperands.reloc, h₁], by simp [QuotCapture.map, h₂],
        refs _ (by simp [QuotOperands.handles, h₁]) _ h₃⟩
  · rcases hmk with ⟨h₁, h₂⟩ | ⟨n, p, h₁, h₂, h₃⟩
    · exact .inl ⟨by simp [QuotOperands.reloc, h₁], by simp [QuotCapture.map, h₂]⟩
    · exact .inr ⟨ρ.decl n, φ p, by simp [QuotOperands.reloc, h₁], by simp [QuotCapture.map, h₂],
        refs _ (by simp [QuotOperands.handles, h₁]) _ h₃⟩

theorem eqRole_map {Ws Wt : TWorld} {φ : Placement → Placement} (m : WMor Ws Wt φ) {q : QuotCapture}
    {η : Head Ws.ζ (.inductive Eq.sig)} (h : eqRole q Ws η) : eqRole (q.map φ) Wt (m.ρ.apply η) := by
  obtain ⟨hf, hc, hb⟩ := h
  exact ⟨m.coord _ _ hf, m.coord _ _ hc, by rw [EnvMap.get_block m.env η, hb, eq_block_mapHead]⟩

theorem quotRole_map {ζ₁ ζ₂ : Sigs} (p : ζ₁ ⟶ ζ₂) (k : KQuotKind) (η : Head ζ₁ .quot) :
    (quotRole k η).map p = quotRole k (η.map p) := by
  cases k <;> rfl

/-- X2 for a quotient member: the receiver binds the mapped role of the mapped family. -/
theorem quotMember_transported {C : CaptureData Nat} {s₀ t₀ : ModuleCut Nat} {Ws₀ Ws₁ Wt₀ : TWorld}
    {φ : Placement → Placement} (m : WMor Ws₀ Wt₀ φ) (wf : EnvWF Wt₀.E)
    {o : Placement} {sigS sigT : ReadSite Nat} {sig : SignatureView Nat} {kind : KQuotKind}
    (src : StepQuotMemberAt C s₀ o sigS sig kind Ws₀ Ws₁)
    {exts : Ws₀.E.as ⟶ Ws₁.E.as} {addeds : List (Placement × RoleCoord (ζ := Ws₁.ζ))}
    (hb : BindingsExtendT Ws₀ Ws₁ exts addeds)
    (reflect : ∀ {ι} (η : Head Ws₀.ζ (.inductive ι)) d₁, Ws₁.indDecor (η.map exts.sigs) = some d₁ →
      ∃ d₀, Ws₀.indDecor η = some d₀ ∧ d₁ = d₀.map exts)
    (vacant : Wt₀.coord (φ o) = none)
    (vacantRole : MemberVacant C o m)
    {ρ : Reloc} (nd' : (sig.params.map ρ.name).Nodup)
    (tree : TreePlaced (capAt id C s₀ o sigS).cells (capAt id C t₀ (φ o) sigT).cells ρ sig.ty)
    (refs : TreeRefsPlaced φ ρ (capAt id C s₀ o sigS) (capAt id C t₀ (φ o) sigT) sig.ty)
    (capPlaced : CapturePlaced C φ o (φ o))
    (opsRefs : ∃ ops : QuotOperands, ops.Bind (capAt id C s₀ o sigS) (C.quotient o) ∧
      ∀ n ∈ ops.handles, ∀ p, resolveAt (capAt id C s₀ o sigS) n = some p →
        resolveAt (capAt id C t₀ (φ o) sigT) (ρ.decl n) = some (φ p)) :
    ∃ Wt₁, Ext m exts addeds Wt₁ ∧ EnvWF Wt₁.E ∧
      StepQuotMemberAt C t₀ (φ o) sigT (SignatureView.reloc ρ sig) kind Wt₀ Wt₁ := by
  obtain ⟨recordedOps, recorded⟩ := opsRefs
  obtain ⟨_, ηQ, family, A, u, Hspec, -, hrow, hkind, hne, -, hfam, hcoord, heq, hif, hspec,
    hread, hconv, hζ, hE, ext, hb'⟩ := src
  have same := bindings_members hb hb'
  have hb'' := bindingsExtend_congr same hb
  obtain ⟨Wt₁, ⟨extt, m₁, stepExt⟩, hwf, hζt, hEt⟩ := ext_exists_bindRole m hζ hE hb'' reflect
    (fun rc' hrc' => by
      rw [eq_of_heq (hrc'.symm.trans (roleCoord_map_self hζ ext.sigs _)), quotRole_mapHead]
      have := vacantRole ηQ family (by rw [hkind]; exact hne) hfam hcoord
      rw [hkind] at this
      exact this) vacant wf
  have len : sig.params.length = (sig.params.map ρ.name).length := (List.length_map _).symm
  obtain ⟨H₁, hH₁, hty₁⟩ := quotHeadSpec_mapHead m.env hspec
  have conv₁ : Wt₀.E[.nil] ⊢ A.mapHead m.ρ ≡ H₁.type typ := by
    rw [hty₁]; exact typeEq_mapHead m.env hconv
  obtain ⟨H₂, hH₂, conv₂⟩ := quotSpec_arity len hH₁ conv₁
  have hq' : C.quotient (φ o) = (C.quotient o).map φ := capPlaced
  refine ⟨Wt₁, ext_congr (fun p => (same p).symm) ⟨extt, m₁, stepExt⟩, hwf, nd', m.ρ.apply ηQ, φ family,
    arityExpr len (A.mapHead m.ρ), arityLevel len u, H₂, recordedOps.reloc ρ, ?_, ?_, hne, ?_, ?_,
    m.coord _ _ hcoord, ?_, ?_, hH₂, ?_, conv₂, hζt, hEt, extt, ?_⟩
  · rw [hq']; simp [QuotCapture.map, hrow]
  · rw [hq']; simp [QuotCapture.map, hkind]
  · rw [hq']; exact QuotOperands.bind_placed recorded.2 recorded.1
  · rw [hq']; simp [QuotCapture.map, hfam]
  · rw [hq', EnvMap.get_eqHead m.env ηQ]; exact eqRole_map m heq
  · rw [hq']
    split
    · rename_i hk; simp only [hk, ↓reduceIte] at hif; simp [QuotCapture.map, hif]
    · rename_i hk
      simp only [hk, ↓reduceIte] at hif
      obtain ⟨mk, hmk, hmkc⟩ := hif
      exact ⟨φ mk, by simp [QuotCapture.map, hmk], m.coord _ _ hmkc⟩
  · have := ClosedReadAt.placed m wf tree refs nd' hread
    dsimp only at this
    rw [show (Expr.sort u : Expr Ws₀.ζ sig.params.length 0).mapHead m.ρ = .sort u from rfl,
      sort_arity] at this
    exact this
  · refine bindingsExtend_congr ?_ stepExt.2.1
    intro p
    have hrc : roleCoordMapHead m₁.ρ ((quotRole kind ηQ).map ext.sigs) =
        (quotRole kind (m.ρ.apply ηQ)).map extt.sigs := by
      rw [quotRole_map, quotRole_mapHead, quotRole_map, envPrefix_eq ext exts, stepExt.1 ηQ]
    constructor
    · intro hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      rw [List.mem_singleton] at hq
      subst hq
      rw [List.mem_singleton]
      exact congrArg (Prod.mk (φ o)) hrc
    · intro hp
      rw [List.mem_singleton] at hp
      subst hp
      rw [← hrc]
      exact List.mem_map_of_mem (f := fun (p : Placement × RoleCoord (ζ := Ws₁.ζ)) =>
        (φ p.1, roleCoordMapHead m₁.ρ p.2)) (List.mem_singleton_self _)

/-- A placed quotient type added by a one-entry receiver step is the receiver's new head. -/
theorem receiver_new_quot {t₀ : ModuleCut Nat} {Wt₀ Wt₁ : TWorld} (catT₀ : CatOKM t₀ Wt₀)
    {extt : Wt₀.E.as ⟶ Wt₁.E.as} {l : List (Placement × RoleCoord (ζ := Wt₁.ζ))}
    (hb : BindingsExtendT Wt₀ Wt₁ extt l) {o : Placement} {η : Head Wt₁.ζ .quot}
    (hmem : (o, RoleCoord.quotTy η) ∈ l) : ∀ η₀ : Head Wt₀.ζ .quot, η ≠ η₀.map extt.sigs := by
  intro η₀ heq
  obtain ⟨vacant, bound⟩ := hb.2.2.2.2.2.1 _ hmem
  obtain ⟨p, hp⟩ := catT₀.roles _ η₀
  have moved := hb.2.2.2.1 p _ hp
  have same := Wt₁.coordInj p o _ moved (by rw [bound, heq]; rfl)
  rw [same, vacant] at hp
  cases hp

theorem quotTy_here_cast {ζ ζ' : Sigs} (hζ : ζ' = ζ.snoc .quot) (η : Head ζ' .quot)
    (hη : HEq η (hζ ▸ (Head.here : Head (ζ.snoc .quot) .quot))) :
    RoleCoord.quotTy η = RoleCoord.quotTy (hζ ▸ (Head.here : Head (ζ.snoc .quot) .quot)) := by
  cases hζ; cases hη; rfl

theorem quotTypeConv_arity {ζ : Sigs} {E : Env ζ} {ηEq : Head ζ (.inductive Eq.sig)} {n n' : Nat}
    (h : n = n') {A : Expr ζ n 0} {u : Level n} {H : HeadSpec (ζ.snoc .quot) n}
    (spec : quotHeadSpec (E.snoc (.quot ηEq)) .here .type ((List.finRange n).map Level.param) = some H)
    (conv : (E.snoc (.quot ηEq))[.nil] ⊢ A.map (Env.Prefix.step (E₁ := E) (entry := .quot ηEq) .refl).sigs ≡
      H.type typ)
    (typed : (E.snoc (.quot ηEq))[.nil] ⊢ A.map (Env.Prefix.step (E₁ := E) (entry := .quot ηEq) .refl).sigs :
      .sort u) :
    ∃ H', quotHeadSpec (E.snoc (.quot ηEq)) .here .type ((List.finRange n').map Level.param) = some H' ∧
      ((E.snoc (.quot ηEq))[.nil] ⊢
        (arityExpr h A).map (Env.Prefix.step (E₁ := E) (entry := .quot ηEq) .refl).sigs ≡ H'.type typ) ∧
      ((E.snoc (.quot ηEq))[.nil] ⊢
        (arityExpr h A).map (Env.Prefix.step (E₁ := E) (entry := .quot ηEq) .refl).sigs :
        .sort (arityLevel h u)) := by
  subst h
  exact ⟨H, spec, conv, typed⟩

/-- X2 for a quotient type: the receiver adds the quotient over the mapped `Eq` at the placed
occurrence. -/
theorem quotType_transported {C : CaptureData Nat} {s₀ t₀ : ModuleCut Nat} {Ws₀ Ws₁ Wt₀ : TWorld}
    {φ : Placement → Placement} (m : WMor Ws₀ Wt₀ φ) (wf : EnvWF Wt₀.E) (wf₁ : EnvWF Ws₁.E)
    (catT₀ : CatOKM t₀ Wt₀)
    {o : Placement} {sigS sigT : ReadSite Nat} {sig : SignatureView Nat}
    (src : StepQuotTypeAt C s₀ o sigS sig Ws₀ Ws₁)
    {exts : Ws₀.E.as ⟶ Ws₁.E.as} {addeds : List (Placement × RoleCoord (ζ := Ws₁.ζ))}
    (hb : BindingsExtendT Ws₀ Ws₁ exts addeds)
    (reflect : ∀ {ι} (η : Head Ws₀.ζ (.inductive ι)) d₁, Ws₁.indDecor (η.map exts.sigs) = some d₁ →
      ∃ d₀, Ws₀.indDecor η = some d₀ ∧ d₁ = d₀.map exts)
    (vacant : Wt₀.coord (φ o) = none)
    {ρ : Reloc} (nd' : (sig.params.map ρ.name).Nodup)
    (tree : TreePlaced (capAt id C s₀ o sigS).cells (capAt id C t₀ (φ o) sigT).cells ρ sig.ty)
    (refs : TreeRefsPlaced φ ρ (capAt id C s₀ o sigS) (capAt id C t₀ (φ o) sigT) sig.ty)
    (capPlaced : CapturePlaced C φ o (φ o))
    (opsRefs : ∃ ops : QuotOperands, ops.Bind (capAt id C s₀ o sigS) (C.quotient o) ∧
      ∀ n ∈ ops.handles, ∀ p, resolveAt (capAt id C s₀ o sigS) n = some p →
        resolveAt (capAt id C t₀ (φ o) sigT) (ρ.decl n) = some (φ p)) :
    ∃ Wt₁, Ext m exts addeds Wt₁ ∧ EnvWF Wt₁.E ∧
      StepQuotTypeAt C t₀ (φ o) sigT (SignatureView.reloc ρ sig) Wt₀ Wt₁ := by
  obtain ⟨recordedOps, recorded⟩ := opsRefs
  obtain ⟨_, ηEq, A, u, Hspec, -, hrow, hkind, hfam, hmk, -, heq, hread, hspec, hζ, hE, hconv,
    htyped, ext, hb'⟩ := src
  have same := bindings_members hb hb'
  have atO : ∀ p ∈ addeds, p.1 = o := fun p hp => by
    have := (same p).mp hp
    rw [List.mem_singleton] at this
    rw [this]
  obtain ⟨Wt₁, hext, hwf, hζt, hEt⟩ := ext_exists_snoc m hζ hE hb
    (fun p hp => by
      have := (same p).mp hp
      rw [List.mem_singleton] at this
      subst this
      exact cast_here_position hζ)
    reflect (fun p hp => by rw [atO p hp]; exact vacant)
    (fun hp hq _ => (atO _ hp).trans (atO _ hq).symm) wf (entryWF_of_snoc (envWF_of_heq hζ hE wf₁))
  have len : sig.params.length = (sig.params.map ρ.name).length := (List.length_map _).symm
  have liftEnv : EnvMap (Ws₀.E.snoc (.quot ηEq)) (Wt₀.E.snoc (.quot (m.ρ.apply ηEq)))
      (m.ρ.liftSelf .quot) := EnvMap.snoc (e₁ := .quot ηEq) m.env rfl
  obtain ⟨H₁, hH₁, hty₁⟩ := quotHeadSpec_mapHead liftEnv hspec
  have liftMap : ∀ e : Expr Ws₀.ζ sig.params.length 0,
      (e.map (Env.Prefix.step (E₁ := Ws₀.E) (entry := .quot ηEq) .refl).sigs).mapHead (m.ρ.liftSelf .quot) =
        (e.mapHead m.ρ).map (Env.Prefix.step (E₁ := Wt₀.E) (entry := .quot (m.ρ.apply ηEq)) .refl).sigs := by
    intro e
    rw [Expr.map_eq_mapHead, Expr.map_eq_mapHead, Expr.mapHead_comp, Expr.mapHead_comp]
    exact congrArg (fun r => e.mapHead r) (liftSelf_step m.ρ .quot)
  have conv₁ := typeEq_mapHead liftEnv hconv
  rw [liftMap, ← hty₁] at conv₁
  have typed₁ := defeq_mapHead liftEnv htyped
  rw [liftMap] at typed₁
  obtain ⟨H₂, hH₂, conv₂, typed₂⟩ := quotTypeConv_arity len hH₁ conv₁ typed₁
  have hq' : C.quotient (φ o) = (C.quotient o).map φ := capPlaced
  have hζ' : Wt₁.ζ = Wt₀.ζ.snoc .quot := hζt
  refine ⟨Wt₁, hext, hwf, nd', m.ρ.apply ηEq, arityExpr len (A.mapHead m.ρ), arityLevel len u, H₂,
    recordedOps.reloc ρ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hH₂, hζ', hEt, conv₂, typed₂, ?_⟩
  · rw [hq']; simp [QuotCapture.map, hrow]
  · rw [hq']; simp [QuotCapture.map, hkind]
  · rw [hq']; simp [QuotCapture.map, hfam]
  · rw [hq']; simp [QuotCapture.map, hmk]
  · rw [hq']; exact QuotOperands.bind_placed recorded.2 recorded.1
  · rw [hq']; exact eqRole_map m heq
  · have := ClosedReadAt.placed m wf tree refs nd' hread
    dsimp only at this
    rw [show (Expr.sort u : Expr Ws₀.ζ sig.params.length 0).mapHead m.ρ = .sort u from rfl,
      sort_arity] at this
    exact this
  · obtain ⟨extt, m₁, -, hbt, -, -⟩ := hext
    refine ⟨extt, bindingsExtend_congr ?_ hbt⟩
    have hmem : (o, RoleCoord.quotTy (hζ ▸ Head.here)) ∈ addeds := (same _).mpr (List.mem_singleton_self _)
    have hmapped : (φ o, RoleCoord.quotTy (m₁.ρ.apply (hζ ▸ Head.here))) ∈
        addeds.map fun (o, rc) => (φ o, roleCoordMapHead m₁.ρ rc) :=
      List.mem_map_of_mem (f := fun (p : Placement × RoleCoord (ζ := Ws₁.ζ)) =>
        (φ p.1, roleCoordMapHead m₁.ρ p.2)) hmem
    obtain ⟨-, hη⟩ := snoc_new_head hζt extt.sigs _ (receiver_new_quot catT₀ hbt hmapped)
    have hrc := quotTy_here_cast hζt _ hη
    intro p
    constructor
    · intro hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      have hq' := (same q).mp hq
      rw [List.mem_singleton] at hq'
      subst hq'
      rw [List.mem_singleton]
      exact congrArg (Prod.mk (φ o)) hrc
    · intro hp
      rw [List.mem_singleton] at hp
      subst hp
      rw [← hrc]
      exact hmapped

end Leap.ModuleTheory
