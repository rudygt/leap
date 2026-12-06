module

public import LeapRefinement.EndStatement.ModuleGraph
public import LeapRefinement.EndStatement.ModuleBodies

/-! # Public artifact calls in the extracted kernel image -/

set_option autoImplicit false

@[expose] public section

open Kernel Aeneas.Std Leap.Host

namespace Leap.EndStatement

noncomputable def extractedArtifactInterpretation (build : BuildIdentity) : ArtifactInterpretation build :=
  ⟨parse.artifact.io.Blake3, parse.artifact.io.Blake3.Insts.Leap_kernelParseArtifactSectionHasher, ()⟩

noncomputable def extractedArtifactOps (build : BuildIdentity) : PublicArtifactOps build :=
  ⟨parse.artifact.io.Input.commit_module_artifact, parse.artifact.io.Input.import_module_artifact,
    parse.artifact.io.blake3Digest⟩

theorem extractedArtifactWrapperBinding (build : BuildIdentity) :
    ArtifactWrapperBinding (extractedArtifactOps build) (extractedArtifactInterpretation build) := by
  refine ⟨?_, rfl, fun _ => rfl⟩
  funext input checkpoint arg tag
  unfold extractedArtifactOps extractedArtifactInterpretation ArtifactInterpretation.commit
    parse.artifact.io.Input.commit_module_artifact
  change Aeneas.Std.bind (input.ensure_publishes) _ = Aeneas.Std.bind (input.ensure_publishes) _
  apply congrArg (Aeneas.Std.bind (input.ensure_publishes))
  funext verdict
  cases verdict with
  | Err _ => rfl
  | Ok accepted =>
    cases accepted
    rfl

theorem extracted_commit_core (b : BuildIdentity) (input : parse.Input)
    (pair : parse.artifact.ModuleCheckpoint) (arg : parse.artifact.Module)
    (tag : parse.artifact.manifest.Provenance) :
    (commitModuleBody (extractedArtifactInterpretation b) input pair arg tag).core =
      (publicCommitModuleBody input pair arg tag).core := by
  unfold commitModuleBody publicCommitModuleBody
  change bindCore (liftCore (parse.Input.ensure_publishes input)) _ =
    bindCore (liftCore (parse.Input.ensure_publishes input)) _
  congr 1
  funext guard
  cases guard with
  | Err _ => rfl
  | Ok accepted => cases accepted; rfl

theorem extracted_import_core (b : BuildIdentity) (input : parse.Input)
    (arg : parse.artifact.Module) (bytes : Slice U8) (hash : Array U8 32#usize) :
    (importModuleBody (extractedArtifactInterpretation b) input arg bytes hash).core =
      (publicImportModuleBody input arg bytes hash).core := by
  rfl

/-- At the pinned build the artifact graph uses the actual public functions,
including the guard refusal and the receiver returned on either verdict. -/
theorem moduleStep_iff_extracted {LaterOp : Type → Type} (build : BuildIdentity)
    (state : EndHostState) (event : EndEvent LaterOp) :
    ModuleStep (extractedArtifactInterpretation build) state event ↔
      build.kernel = extractedImage ∧
      moduleGraphWith build parse.artifact.io.Input.commit_module_artifact
        parse.artifact.io.Input.import_module_artifact state event := by
  exact and_congr_right (fun _ => moduleGraph_iff_public (extractedArtifactWrapperBinding build) state event)

end Leap.EndStatement
