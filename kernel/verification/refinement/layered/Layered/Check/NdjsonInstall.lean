import Layered.Check.CommitRewind
import Layered.Check.NdjsonFootprint
import Layered.Check.DeclInsertDeps
import Layered.Check.InstallUninterpreted
import Layered.Check.NdjsonRecords
import Layered.Check.DeclareFrames

/-!
# The Dependency Tables across `install` (`parse.rs:1276-1369`)

While a stream is read, submission is deferred, and `install` changes the dependency tables only by its
dependency walks over the declaration's type and value. It keeps the table in use closed, and when the type
and value decode in an earlier arena the input extends, it marks nothing outside that arena.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

/-- `check_dependencies_monotonic` from a root that decodes in an arena of length `N`, which the current one
extends, marks only nodes below `N`. -/
theorem MarksBelow.of_dep_mono {self self' : parse.Input} {root : U32}
    {a : scope_backend.Storage}
    (hwf : TermStoreWF self.t.scope) (hwa : TermStoreWF a)
    (hdc : DepClosed self) (hrec : self.recording_deps = true)
    (hx : TermArenasExtend a self.t.scope) (hroot : ∃ raw, RawTermDenotes (termCell a) root raw)
    (hmb : MarksBelow self (termLen a))
    (h : parse.Input.check_dependencies_monotonic self root = Result.ok (.Ok (), self')) :
    MarksBelow self' (termLen a) := by
  sorry

/-- The ingest index maps and the open mutual block of two inputs agree. -/
def MapsKeep (a b : parse.Input) : Prop :=
  a.names = b.names ∧ a.levels = b.levels ∧ a.exprs = b.exprs ∧ a.clique = b.clique

theorem MapsKeep.trans {a b c : parse.Input} (h1 : MapsKeep a b) (h2 : MapsKeep b c) : MapsKeep a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

theorem InputOuterEq.maps {a b : parse.Input} (h : InputOuterEq a b) : MapsKeep a b := by
  sorry

/-- `fingerprint_of` changes only its cache. -/
theorem fingerprint_of_frame {self self' : parse.Input} {e : U32}
    {r : core.result.Result U128 (error_ast.Error error.Diagnostic)}
    (h : declaration.identical.fingerprint_of self e = Result.ok (r, self')) :
    self'.t = self.t ∧ self'.env = self.env ∧ self'.views = self.views ∧ self'.recording_deps = self.recording_deps ∧
      self'.stream_memo = self.stream_memo ∧ self'.dependencies = self.dependencies ∧
      self'.jobs = self.jobs ∧ MapsKeep self' self := by
  sorry

/-- The dependency facts the checks of `install` keep, for a bound arena `a`: outside recording mode the stream
memo stays. -/
def InstallKeeps (inp : parse.Input) (a : scope_backend.Storage) (s : parse.Input) : Prop :=
  InputInstallCoreEq s inp ∧ s.recording_deps = inp.recording_deps ∧ DepClosed s ∧
    (MarksBelow inp (termLen a) → MarksBelow s (termLen a)) ∧
    (inp.recording_deps = false → s.stream_memo = inp.stream_memo)

theorem InstallKeeps.refl {inp : parse.Input} {a : scope_backend.Storage} (hdc : DepClosed inp) :
    InstallKeeps inp a inp :=
  ⟨InputInstallCoreEq.refl _, rfl, hdc, id, fun _ => rfl⟩

theorem InstallKeeps.tables {inp s s' : parse.Input} {a : scope_backend.Storage}
    (hk : InstallKeeps inp a s) (hc : InputInstallCoreEq s' s) (ht : DepTablesEq s' s) :
    InstallKeeps inp a s' := by
  sorry

theorem InstallKeeps.dep {inp s s' : parse.Input} {a : scope_backend.Storage} {root : U32}
    (hk : InstallKeeps inp a s) (hwf : TermStoreWF inp.t.scope) (hwa : TermStoreWF a)
    (hx : TermArenasExtend a inp.t.scope) (hroot : ∃ raw, RawTermDenotes (termCell a) root raw)
    (h : parse.Input.check_dependencies s root = Result.ok (.Ok (), s')) : InstallKeeps inp a s' := by
  sorry

theorem InstallKeeps.dep_mono {inp s s' : parse.Input} {a : scope_backend.Storage} {root : U32}
    (hk : InstallKeeps inp a s) (hrec : s.recording_deps = true)
    (hwf : TermStoreWF inp.t.scope) (hwa : TermStoreWF a)
    (hx : TermArenasExtend a inp.t.scope) (hroot : ∃ raw, RawTermDenotes (termCell a) root raw)
    (h : parse.Input.check_dependencies_monotonic s root = Result.ok (.Ok (), s')) : InstallKeeps inp a s' := by
  sorry

theorem InstallKeeps.scope {inp s s' : parse.Input} {a : scope_backend.Storage} {root : U32}
    {params : Slice U32} {nm : U32} (hk : InstallKeeps inp a s)
    (h : parse.Input.check_universe_scope s root params nm = Result.ok (.Ok (), s')) : InstallKeeps inp a s' :=
  hk.tables (check_universe_scope_install_core h) (universe_scope_tables h)

/-- The input after a tail that leaves the expressions, views and dependency tables of `s` and only adds
declared constants keeps the table in use closed and its marks. -/
theorem InstallKeeps.grow {inp s s' : parse.Input} {a : scope_backend.Storage}
    (hk : InstallKeeps inp a s) (hok : StoreOK s.t.u.levels s.t.scope)
    (hx : TermArenasExtend s.t.scope s'.t.scope) (hdecl : ∀ n, Declared s n → Declared s' n)
    (hr : s'.recording_deps = s.recording_deps) (hsm : s'.stream_memo = s.stream_memo)
    (hd : s'.dependencies = s.dependencies) :
    DepClosed s' ∧ (MarksBelow inp (termLen a) → MarksBelow s' (termLen a)) := by
  sorry

/-- The fields of the input the tail of `install` leaves. -/
def TailFrame (a b : parse.Input) : Prop :=
  a.t = b.t ∧ a.env = b.env ∧ a.views = b.views ∧ a.recording_deps = b.recording_deps ∧
    a.stream_memo = b.stream_memo ∧ a.dependencies = b.dependencies ∧ a.jobs = b.jobs ∧
    MapsKeep a b

/-- `install` (`parse.rs`) keeps the dependency table in use closed; when the declaration's type and value decode in an arena the input extends, it marks nothing
outside it. -/
theorem install_depClosed (hbv : BuiltinsValidateFrame) {inp inp' : parse.Input} {d : env.Decl}
    {value : Option U32} {thm fp : Bool} {rows : U32 → Option env.Decl} {a : scope_backend.Storage}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hrows : EnvRows inp.env rows) (hdc : DepClosed inp)
    (hwa : TermStoreWF a) (hx : TermArenasExtend a inp.t.scope)
    (hty : ∃ raw, RawTermDenotes (termCell a) d.ty raw)
    (hval : ∀ v, value = some v → ∃ raw, RawTermDenotes (termCell a) v raw)
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), inp')) :
    (DepClosed inp' ∧ (MarksBelow inp (termLen a) → MarksBelow inp' (termLen a))) ∧ MapsKeep inp' inp ∧
      inp'.recording_deps = inp.recording_deps ∧
      (inp.recording_deps = false → inp'.stream_memo = inp.stream_memo) := by
  sorry

#print axioms install_depClosed

/-- A constant record keeps the dependency table in use closed and marks nothing outside the input's
expressions: its type and value are expressions of the index map, and a mutual block leaves the tables. -/
theorem constantArm_depClosed (hbv : BuiltinsValidateFrame) {inp inp' : parse.Input} {v : json.Value}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hE : EnvOK inp.t inp.env ctx rows) (hT : IngestTablesOK inp) (hdc : DepClosed inp)
    (h : ConstantArm inp inp' v) :
    DepClosed inp' ∧ (MarksBelow inp (termLen inp.t.scope) → MarksBelow inp' (termLen inp.t.scope)) := by
  sorry

#print axioms constantArm_depClosed

/-- Inputs with the same dependency tables mark the same nodes. -/
theorem DepKeep.marksBelow {a b : parse.Input} {N : Nat} (hk : DepKeep a b) (h : MarksBelow b N) :
    MarksBelow a N := fun u hu => h u (by
  unfold DepMarked at hu ⊢
  rw [hk.1, hk.2.1, hk.2.2] at hu
  exact hu)

/-- A quotient record (`quotient.rs:9-15`) and `finish_package` leave the dependency tables as they were:
the table in use stays closed once the arena grows and the declared constants stay declared, and it
marks the same nodes. -/
theorem quotArm_depClosed {inp inp1 inp' : parse.Input} {v : json.Value} {N : Nat}
    (hq : quotient.add inp v = Result.ok (.Ok (), inp1))
    (hfp : parse.Input.finish_package inp1 (.Ok ()) = Result.ok (.Ok (), inp'))
    (hdc : DepClosed inp) (hok : StoreOK inp.t.u.levels inp.t.scope)
    (hxN : TermArenasExtend inp.t.scope inp'.t.scope) (hdecl : ∀ n, Declared inp n → Declared inp' n) :
    DepClosed inp' ∧ (MarksBelow inp N → MarksBelow inp' N) := by
  sorry

#print axioms quotArm_depClosed

end Layered.Check
