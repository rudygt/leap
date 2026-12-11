import ReleaseAudit.Check

namespace AuditFixture

axiom unreviewed : False
theorem viaForeign : False := unreviewed
theorem viaHole : False := by sorry

open Lean Elab Command ReleaseAudit in
run_cmd liftTermElabM do checkAxiomKind `AuditFixture.unreviewed

open Lean Elab Command ReleaseAudit in
run_cmd liftCoreM (checkTheoremAxioms `AuditFixture.viaForeign)

open Lean Elab Command ReleaseAudit in
run_cmd liftCoreM (checkTheoremAxioms `AuditFixture.viaHole)

end AuditFixture
