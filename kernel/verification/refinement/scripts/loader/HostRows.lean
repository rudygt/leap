namespace LoaderHostRows

theorem mappedClone (mapped : flat.mapped.Mapped) :
    flat.mapped.Mapped.Insts.CoreCloneClone.clone mapped = ok mapped := rfl
#check_case_reference LoaderHostRows.mappedClone flat.mapped.Mapped.Insts.CoreCloneClone.clone

theorem mappedRead (mapped : flat.mapped.Mapped) : flat.mapped.Mapped.read mapped = mapped.bytes := rfl
#check_case_reference LoaderHostRows.mappedRead flat.mapped.Mapped.read

theorem mappedNew (backing : alloc.sync.Arc (Dyn (fun t => core.convert.AsRef t (Slice U8)))) :
    flat.mapped.Mapped.new backing = ok ⟨(alloc.sync.Arc.deref backing).inst.as_ref (alloc.sync.Arc.deref backing).value⟩ := rfl
#check_case_reference LoaderHostRows.mappedNew flat.mapped.Mapped.new

theorem bad (message : Str) :
    flat.bad message = ok (flat.invalidDataError message) := rfl
#check_case_reference LoaderHostRows.bad flat.bad

theorem refused (message : Str) :
    snapshot.thaw.refused message = ok (snapshot.thaw.otherError message) := rfl
#check_case_reference LoaderHostRows.refused snapshot.thaw.refused

theorem sectionHash (bytes : Slice U8) :
    parse.artifact.io.section_hash bytes = ok (parse.artifact.io.blake3Digest bytes) := rfl
#check_case_reference LoaderHostRows.sectionHash parse.artifact.io.section_hash

end LoaderHostRows
