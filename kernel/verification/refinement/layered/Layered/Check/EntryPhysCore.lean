import Layered.Check.NdjsonBuilders
import Layered.Check.NdjsonDeps

/-!
# The physical tables between entry points

The ingest index maps hold live handles, no job ownership is recorded, the plain dependency table is closed, and no mutual block is open.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms
open Metalean Layered.Nbe

namespace Layered.Check

/-- The tables an entry point keeps whatever the open mutual block: live ingest index maps, dependency recording
off, and a closed plain dependency table. -/
def PhysCore (inp : parse.Input) : Prop :=
  IngestTablesOK inp ∧ inp.recording_deps = false ∧ DepClosed inp

/-- The tables between entry points: `PhysCore` with no open mutual block. -/
def EntryPhys (inp : parse.Input) : Prop :=
  PhysCore inp ∧ inp.clique = none

end Layered.Check
