import ReleaseAudit.Check

namespace AuditFixture

def Required (p : Prop) : Prop := p

inductive Record where
  | read (p : Prop) (hRead : Required p) : Record

inductive Receipt where
  | certified (p : Prop) (hChecked : p) : Receipt

structure Nested where
  steps : List (Nat × (Σ _ : Nat, Record))
  receipt : ∀ _ : Nat, ∃ _ : Nat, True ∧ Nonempty Receipt

def Outcome (_trace : Nested) : Prop := True

theorem claimed (trace : Nested) : Outcome trace := by simp [Outcome]
#audit_export claimed : ∀ (trace : Nested), Outcome trace

theorem conditionalResult {p : Prop} (proof : p) : p := proof
#audit_conditional conditionalResult : ∀ {p : Prop} (proof : p), p

#audit_contracts "../audit/fixtures/fixture.tsv"

end AuditFixture
