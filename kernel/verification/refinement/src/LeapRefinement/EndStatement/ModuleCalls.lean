module

public import LeapRefinement.EndStatement.Calls
public import LeapRefinement.EndStatement.ModuleWire
import LeapRefinement.Fixpoint

/-! # Module operations at the kernel ABI -/

@[expose] public section

namespace Leap.EndStatement

open Aeneas Aeneas.Std
open ModuleWire (Digest Provenance WireBytes)

structure ModuleArg where
  index : U32
  «name» : String
  toolchain : Digest
  imports : List (U32 × Digest)
  partialAxioms : List (U32 × U32)

inductive ModuleOp : Type → Type where
  | newRoot (threads : NonZeroUsize) : ModuleOp InputId
  | nameNative (input : InputId) (index : U32) («name» : String) :
      ModuleOp (core.result.Result Unit KernelError)
  | enterRootView (input : InputId) (index : U32) («name» : String) (parents : List U32)
      (mask : List (U32 × U32)) : ModuleOp (core.result.Result Unit KernelError)
  | beginArtifact (input : InputId) (arg : ModuleArg) :
      ModuleOp (core.result.Result TokenId KernelError)
  | commitArtifact (input : InputId) (pair : TokenId) (arg : ModuleArg) (provenance : Provenance) :
      ModuleOp (core.result.Result (WireBytes × Digest) KernelError)
  | rollbackArtifact (input : InputId) (pair : TokenId) :
      ModuleOp (core.result.Result Unit KernelError)
  | importArtifact (input : InputId) (arg : ModuleArg) (bytes : WireBytes) (hash : Digest) :
      ModuleOp (core.result.Result Provenance KernelError)

def ModuleOp.entry {α : Type} : ModuleOp α → AbiEntry
  | .newRoot _ => .inputNewRoot
  | .nameNative .. => .nameNativeModule
  | .enterRootView .. => .enterRootView
  | .beginArtifact .. => .beginModuleArtifact
  | .commitArtifact .. => .commitModuleArtifact
  | .rollbackArtifact .. => .rollbackModuleArtifact
  | .importArtifact .. => .importModuleArtifact

def ModuleOp.receiver {α : Type} : ModuleOp α → Option InputId
  | .newRoot _ => none
  | .nameNative i .. | .enterRootView i .. | .beginArtifact i .. | .commitArtifact i ..
  | .rollbackArtifact i .. | .importArtifact i .. => some i

/-- The wrapper consumes its caller-owned compound handle on either verdict. -/
def ModuleOp.consumedPair {α : Type} : ModuleOp α → Option TokenId
  | .commitArtifact _ pair .. | .rollbackArtifact _ pair => some pair
  | _ => none

open Kernel

abbrev ArtifactCommit :=
  parse.Input → parse.artifact.ModuleCheckpoint → parse.artifact.Module →
    parse.artifact.manifest.Provenance →
    Result (core.result.Result parse.artifact.Section KernelError × parse.Input)

abbrev ArtifactImport :=
  parse.Input → parse.artifact.Module → Slice U8 → Array U8 32#usize →
    Result (core.result.Result parse.artifact.manifest.Provenance KernelError × parse.Input)

/-- The dictionary with which the generic artifact code is interpreted at a build. -/
structure ArtifactInterpretation (build : BuildIdentity) where
  Hasher : Type
  dictionary : parse.artifact.SectionHasher Hasher
  hasher : Hasher

/-- The publication guard borrows the input. Its error returns that receiver. -/
noncomputable def ArtifactInterpretation.commit {b : BuildIdentity}
    (I : ArtifactInterpretation b) : ArtifactCommit :=
  fun input pair arg tag => do
    let guard ← parse.Input.ensure_publishes input
    match guard with
    | .Err e => .ok (.Err e, input)
    | .Ok () => parse.artifact.Input.commit_hashed_artifact I.dictionary input pair arg tag I.hasher

noncomputable def ArtifactInterpretation.importSection {b : BuildIdentity}
    (I : ArtifactInterpretation b) : ArtifactImport :=
  fun input arg bytes hash =>
    parse.artifact.Input.import_hashed_artifact I.dictionary input arg bytes hash I.hasher

/-- Public Rust interpretations at the build boundary. The digest field denotes
`*blake3::hash(bytes).as_bytes()` on the very slice passed to it. -/
structure PublicArtifactOps (build : BuildIdentity) where
  commitModuleArtifact : ArtifactCommit
  importModuleArtifact : ArtifactImport
  blake3Digest : Slice U8 → Array U8 32#usize

/-- Correspondence with the public functions, including both layers of return
and the mutable receiver. The equality for the dictionary is on the input bytes. -/
def ArtifactWrapperBinding {b : BuildIdentity} (rust : PublicArtifactOps b)
    (I : ArtifactInterpretation b) : Prop :=
  rust.commitModuleArtifact = I.commit ∧
  rust.importModuleArtifact = I.importSection ∧
  ∀ bytes, I.dictionary.hash I.hasher bytes = .ok (rust.blake3Digest bytes)

theorem ArtifactInterpretation.commit_refused {b : BuildIdentity} {I : ArtifactInterpretation b}
    {input : parse.Input} {pair : parse.artifact.ModuleCheckpoint} {arg : parse.artifact.Module}
    {tag : parse.artifact.manifest.Provenance} {error : KernelError}
    (guard : parse.Input.ensure_publishes input = .ok (.Err error)) :
    I.commit input pair arg tag = .ok (.Err error, input) := by
  simp [commit, guard]

theorem ArtifactInterpretation.commit_success_iff {b : BuildIdentity}
    {I : ArtifactInterpretation b} {input after : parse.Input}
    {pair : parse.artifact.ModuleCheckpoint} {arg : parse.artifact.Module}
    {tag : parse.artifact.manifest.Provenance} {sec : parse.artifact.Section} :
    I.commit input pair arg tag = .ok (.Ok sec, after) ↔
      parse.Input.ensure_publishes input = .ok (.Ok ()) ∧
      parse.artifact.Input.commit_hashed_artifact I.dictionary input pair arg tag I.hasher =
        .ok (.Ok sec, after) := by
  constructor
  · intro step
    unfold commit at step
    obtain ⟨verdict, guard, next⟩ := Leap.Refinement.Fixpoint.bind_eq_ok step
    cases verdict with
    | Ok success =>
      cases success
      exact ⟨guard, next⟩
    | Err _ => exact nomatch congrArg Prod.fst (Result.ok_injective next)
  · rintro ⟨guard, step⟩
    simpa [commit, guard] using step

end Leap.EndStatement
