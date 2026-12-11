module

public import ModuleTheory.ConstantStep

/-! # Quotient steps at their introducing captures -/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Leap.EndStatement Leap.SessionTheory

/-- The handles the routed quotient prerequisites returned at this site: `Eq` always, `Quot` for
a member and `Quot.mk` for an eliminator. The constructor of `Eq` is the first constructor slot of
the routed `Eq`, which `eqRole` fixes; it is not looked up. -/
structure QuotOperands where
  eqFormer : Nat
  family : Option Nat
  mkHandle : Option Nat

/-- Each returned handle resolves at the capture to its captured occurrence. -/
def QuotOperands.Bind (ops : QuotOperands) (c : Capture Nat) (q : QuotCapture) : Prop :=
  resolveAt c ops.eqFormer = some q.eqFormer ∧
  (ops.family = none ∧ q.family = none ∨
    ∃ n p, ops.family = some n ∧ q.family = some p ∧ resolveAt c n = some p) ∧
  (ops.mkHandle = none ∧ q.mkRow = none ∨
    ∃ n p, ops.mkHandle = some n ∧ q.mkRow = some p ∧ resolveAt c n = some p)

/-- The prerequisite edges a site records. -/
def QuotOperands.handles (ops : QuotOperands) : List Nat :=
  ops.eqFormer :: (ops.family.toList ++ ops.mkHandle.toList)

/-- A quotient type binds a new head over the captured canonical Eq. -/
noncomputable def StepQuotTypeAt (C : CaptureData Nat) (h : ModuleCut Nat)
    (o : Placement) (sigSite : ReadSite Nat) (sig : SignatureView Nat) (W₀ W₁ : TWorld) : Prop :=
  let c := capAt id C h o sigSite
  let q := C.quotient o
  ∃ (nd : sig.params.Nodup) (ηEq : Head W₀.ζ (.inductive Eq.sig))
    (A : Expr W₀.ζ sig.params.length 0) (u : Level sig.params.length)
    (Hspec : HeadSpec (W₀.ζ.snoc .quot) sig.params.length) (ops : QuotOperands),
    q.row = o ∧ q.kind = .type ∧ q.family = none ∧ q.mkRow = none ∧
    ops.Bind c q ∧ eqRole q W₀ ηEq ∧
    ClosedReadAt id W₀ c sig.params nd sig.ty A (.sort u) ∧
    quotHeadSpec (W₀.E.snoc (.quot ηEq)) .here .type
      ((List.finRange sig.params.length).map Level.param) = some Hspec ∧
    ∃ hζ : W₁.ζ = W₀.ζ.snoc .quot, HEq W₁.E (W₀.E.snoc (.quot ηEq)) ∧
      ((W₀.E.snoc (.quot ηEq))[.nil] ⊢ A.map (Env.Prefix.step (E₁ := W₀.E) (entry := .quot ηEq) .refl).sigs ≡
        Hspec.type typ) ∧
      ((W₀.E.snoc (.quot ηEq))[.nil] ⊢ A.map (Env.Prefix.step (E₁ := W₀.E) (entry := .quot ηEq) .refl).sigs :
        .sort u) ∧
      ∃ ext : W₀.E.as ⟶ W₁.E.as, BindingsExtendT W₀ W₁ ext ([(o, .quotTy (hζ ▸ Head.here))])

/-- A quotient member adds one role to its captured family. -/
noncomputable def StepQuotMemberAt (C : CaptureData Nat) (h : ModuleCut Nat)
    (o : Placement) (sigSite : ReadSite Nat) (sig : SignatureView Nat) (kind : KQuotKind)
    (W₀ W₁ : TWorld) : Prop :=
  let c := capAt id C h o sigSite
  let q := C.quotient o
  ∃ (nd : sig.params.Nodup) (ηQ : Head W₀.ζ .quot) (family : Placement)
    (A : Expr W₀.ζ sig.params.length 0) (u : Level sig.params.length)
    (Hspec : HeadSpec W₀.ζ sig.params.length) (ops : QuotOperands),
    q.row = o ∧ q.kind = kind ∧ kind ≠ .type ∧ ops.Bind c q ∧ q.family = some family ∧
    W₀.coord family = some (.quotTy ηQ) ∧ eqRole q W₀ (W₀.E.get ηQ).eqHead ∧
    (if kind = .mk then q.mkRow = none else
      ∃ mk, q.mkRow = some mk ∧ W₀.coord mk = some (.quotMk ηQ)) ∧
    quotHeadSpec W₀.E ηQ kind ((List.finRange sig.params.length).map Level.param) = some Hspec ∧
    ClosedReadAt id W₀ c sig.params nd sig.ty A (.sort u) ∧
    (W₀.E[.nil] ⊢ A ≡ Hspec.type typ) ∧ W₁.ζ = W₀.ζ ∧ HEq W₁.E W₀.E ∧
    ∃ ext : W₀.E.as ⟶ W₁.E.as,
      BindingsExtendT W₀ W₁ ext ([(o, (quotRole kind ηQ).map ext.sigs)])

end Leap.ModuleTheory
