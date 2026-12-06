namespace LoaderHostRows

theorem mappedClone (backing : flat.Mapped) :
    flat.Mapped.Insts.CoreCloneClone.clone backing = ok backing := rfl
#check_case_reference LoaderHostRows.mappedClone flat.Mapped.Insts.CoreCloneClone.clone

theorem mappedBytes (backing : flat.Mapped) (bytes : Slice U8) (aligned : Bool)
    (observed : flat.observe backing = ok (bytes, aligned)) :
    flat.mapped_bytes backing = ok bytes := by simp [flat.mapped_bytes, observed]
#check_case_reference LoaderHostRows.mappedBytes flat.mapped_bytes

theorem bad (message : Str) :
    flat.bad message = ok (flat.invalidDataError message) := rfl
#check_case_reference LoaderHostRows.bad flat.bad

theorem refused (message : Str) :
    snapshot.thaw.refused message = ok (snapshot.thaw.otherError message) := rfl
#check_case_reference LoaderHostRows.refused snapshot.thaw.refused

theorem sectionHash (bytes : Slice U8) :
    parse.artifact.io.section_hash bytes = ok (parse.artifact.io.blake3Digest bytes) := rfl
#check_case_reference LoaderHostRows.sectionHash parse.artifact.io.section_hash

theorem checkpointStatic : parse.transaction.CHECKPOINTS = ok (.processStatic .checkpoints) := rfl
#check_case_reference LoaderHostRows.checkpointStatic parse.transaction.CHECKPOINTS

theorem neverStatic : limits.NEVER = ok (.processStatic .neverCancel) := rfl
#check_case_reference LoaderHostRows.neverStatic limits.NEVER

theorem checkpoint_ne_caller (id : Nat) : parse.transaction.CHECKPOINTS ≠ ok (.caller id) := by
  intro h
  cases Result.ok_injective h

theorem never_ne_caller (id : Nat) : limits.NEVER ≠ ok (.caller id) := by
  intro h
  cases Result.ok_injective h

-- Each named symbol must inhabit the element and storage indices of its Rust static.
example : True := by
  fail_if_success have _ : core.sync.atomic.Atomic Bool (core.sync.atomic.private.Align1 U8) :=
    .processStatic .checkpoints
  fail_if_success have _ : core.sync.atomic.Atomic U64 (core.sync.atomic.private.Align8 U64) :=
    .processStatic .neverCancel
  trivial

end LoaderHostRows
