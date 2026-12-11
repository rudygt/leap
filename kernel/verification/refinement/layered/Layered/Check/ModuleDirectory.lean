import Layered.Check.ModuleBinds
import Layered.Check.ModuleTableDecode
import Layered.Check.MapJournal
import Layered.Check.EnvInsert
import Layered.Check.ModuleNameFrame

/-! # Directory block headers at their wire cursors -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (vec_push_val usize_wrapping_succ_val)
open Leap.EndStatement.ModuleWire

namespace Layered.Check.ModuleCodec

def groupView : parse.artifact.decls.Group → BlockGroup
  | .Single => .single
  | .Inductive => .inductive
  | .Unsafe => .unsafe
  | .Partial => .partial
  | .BootstrapInductive => .bootstrapInductive

theorem reader_group_fields {r r' : parse.artifact.wire.Reader}
    {provenance : parse.artifact.manifest.Provenance} {group : parse.artifact.decls.Group}
    (call : parse.artifact.decls.Group.read r provenance = Result.ok (.Ok group, r')) :
    reads readGroup (remainingBytes r) (groupView group) (remainingBytes r') ∧
      (group = .BootstrapInductive → provenance = .StockBootstrap) := by
  unfold parse.artifact.decls.Group.read at call
  obtain ⟨⟨field, tail⟩, byteRead, call⟩ := bind_eq_ok call
  cases field with
  | Err _ => cases Result.ok_injective call
  | Ok byte =>
    have read := reader_byte_fields byteRead
    change readByte (remainingBytes r) = some (UInt8.ofNat byte.val, remainingBytes tail) at read
    change (match byte with
      | 0#uscalar => Result.ok (core.result.Result.Ok parse.artifact.decls.Group.Single, tail)
      | 1#uscalar => Result.ok (core.result.Result.Ok parse.artifact.decls.Group.Inductive, tail)
      | 2#uscalar => Result.ok (core.result.Result.Ok parse.artifact.decls.Group.Unsafe, tail)
      | 3#uscalar => Result.ok (core.result.Result.Ok parse.artifact.decls.Group.Partial, tail)
      | 4#uscalar => _
      | _ => _) = _ at call
    split at call
    · obtain ⟨checked, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      cases core.result.Result.Ok.inj checked
      exact ⟨by simp only [reads, readGroup, Bind.bind, StateT.bind, read, Option.bind_some]; rfl,
        fun h => by cases h⟩
    · obtain ⟨checked, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      cases core.result.Result.Ok.inj checked
      exact ⟨by simp only [reads, readGroup, Bind.bind, StateT.bind, read, Option.bind_some]; rfl,
        fun h => by cases h⟩
    · obtain ⟨checked, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      cases core.result.Result.Ok.inj checked
      exact ⟨by simp only [reads, readGroup, Bind.bind, StateT.bind, read, Option.bind_some]; rfl,
        fun h => by cases h⟩
    · obtain ⟨checked, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      cases core.result.Result.Ok.inj checked
      exact ⟨by simp only [reads, readGroup, Bind.bind, StateT.bind, read, Option.bind_some]; rfl,
        fun h => by cases h⟩
    · obtain ⟨bootstrap, test, call⟩ := bind_eq_ok call
      cases bootstrap with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
      | true =>
        simp only [↓reduceIte] at call
        obtain ⟨checked, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
        cases core.result.Result.Ok.inj checked
        refine ⟨by simp only [reads, readGroup, Bind.bind, StateT.bind, read, Option.bind_some]; rfl, ?_⟩
        intro _
        cases provenance <;>
          simp [parse.artifact.manifest.Provenance.Insts.CoreCmpPartialEqProvenance.eq,
            parse.artifact.manifest.Provenance.read_discriminant] at test ⊢
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call

private abbrev ReservedKeys :=
  std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global

private abbrev DirectoryBlockReturn :=
  core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.artifact.decls.Directory ×
    parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Rows × ReservedKeys

private abbrev DirectoryLoopReturn :=
  DirectoryBlockReturn ⊕ (parse.artifact.decls.Directory × parse.Input ×
    parse.artifact.wire.Reader × parse.artifact.arena.Rows × ReservedKeys)

private def finishDirectoryBlock : DirectoryLoopReturn → Result DirectoryBlockReturn
  | .inl stopped => Result.ok stopped
  | .inr (directory, input, reader, rows, reserved) => Result.ok (.Ok (), directory, input, reader, rows, reserved)

/-- A successful directory block enters the member loop after the actual group,
count and block digest, with the old declaration length as its base index. -/
theorem directory_block_header {prior after : parse.artifact.decls.Directory} {input input' : parse.Input}
    {r tail : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {rows rows' : parse.artifact.arena.Rows} {reserved reserved' : ReservedKeys} {block : U32}
    {provenance : parse.artifact.manifest.Provenance}
    (call : prior.read_block input r imported rows reserved block provenance =
      Result.ok (.Ok (), after, input', tail, rows', reserved')) :
    ∃ (group : parse.artifact.decls.Group) (size : Usize) (digest : Digest)
      (wireAddress : Array U8 32#usize) (addressBytes : Slice U8)
      (rGroup rCount rDigest : parse.artifact.wire.Reader)
      (groups : alloc.vec.Vec parse.artifact.decls.Group) (sizes : alloc.vec.Vec Usize)
      (result : DirectoryLoopReturn),
      reads readGroup (remainingBytes r) (groupView group) (remainingBytes rGroup) ∧
      reads (readCount 13) (remainingBytes rGroup) size.val (remainingBytes rCount) ∧
      0 < size.val ∧ (group = .Single → size.val = 1) ∧
      (group = .BootstrapInductive → provenance = .StockBootstrap) ∧
      reads readDigest (remainingBytes rCount) digest (remainingBytes rDigest) ∧
      digest.toArray = (addressBytes.val.map (fun b => UInt8.ofNat b.val)).toArray ∧
      core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 addressBytes = Result.ok (.Ok wireAddress) ∧
      groups.val = prior.groups.val ++ [group] ∧ sizes.val = prior.sizes.val ++ [size] ∧
      parse.artifact.decls.Directory.read_block_loop imported { prior with groups := groups, sizes := sizes }
        input rDigest rows reserved block provenance group size wireAddress (alloc.vec.Vec.len rows.declarations)
        0#usize .Single rGroup.remaining rCount.remaining = Result.ok result ∧
      finishDirectoryBlock result = Result.ok (.Ok (), after, input', tail, rows', reserved') := by
  unfold parse.artifact.decls.Directory.read_block at call
  obtain ⟨⟨groupResult, rGroup⟩, readGroup, call⟩ := bind_eq_ok call
  cases groupResult with
  | Err _ => cases Result.ok_injective call
  | Ok group =>
    obtain ⟨⟨sizeResult, rCount⟩, readSize, call⟩ := bind_eq_ok call
    cases sizeResult with
    | Err _ => cases Result.ok_injective call
    | Ok size =>
      change (if size = 0#usize then _ else _) = _ at call
      split at call
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
      · rename_i nonempty
        obtain ⟨single, isSingle, call⟩ := bind_eq_ok call
        have singleIff : single = true ↔ group = .Single := by
          have same := Result.ok_injective isSingle
          cases group <;> simp [parse.artifact.decls.Group.read_discriminant] at same ⊢ <;> simp [← same]
        obtain ⟨step, sizeCheck, call⟩ := bind_eq_ok call
        have ready : step = .inl rCount ∧ (single = true → size.val = 1) := by
          cases single with
          | false => exact ⟨(Result.ok_injective sizeCheck).symm, by simp⟩
          | true =>
            simp only [↓reduceIte] at sizeCheck
            split at sizeCheck
            · obtain ⟨_, _, failed⟩ := bind_eq_ok sizeCheck
              cases (Result.ok_injective failed).symm
              cases Result.ok_injective call
            · rename_i one
              exact ⟨(Result.ok_injective sizeCheck).symm, fun _ => by simpa using one⟩
        obtain ⟨rfl, singletonSize⟩ := ready
        obtain ⟨⟨addressResult, rDigest⟩, readAddress, call⟩ := bind_eq_ok call
        cases addressResult with
        | Err _ => cases Result.ok_injective call
        | Ok addressBytes =>
          change (core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 addressBytes >>= _) = _ at call
          obtain ⟨address, converted, call⟩ := bind_eq_ok call
          change (core.result.Result.map_err
            parse.artifact.decls.Directory.read_block.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorShared0Str
            address () >>= _) = _ at call
          obtain ⟨checkedAddress, mapped, call⟩ := bind_eq_ok call
          cases checkedAddress with
          | Err _ =>
            obtain ⟨_, _, failed⟩ := bind_eq_ok call
            cases Result.ok_injective failed
          | Ok wireAddress =>
            cases address with
            | Err _ =>
              unfold core.result.Result.map_err at mapped
              obtain ⟨_, _, failed⟩ := bind_eq_ok mapped
              cases Result.ok_injective failed
            | Ok a =>
              have same : a = wireAddress := core.result.Result.Ok.inj (Result.ok_injective mapped)
              subst a
              simp only [mapped, bind_tc_ok] at call
              change (alloc.vec.Vec.push prior.groups group >>= _) = _ at call
              obtain ⟨groups, pushGroup, call⟩ := bind_eq_ok call
              obtain ⟨sizes, pushSize, call⟩ := bind_eq_ok call
              obtain ⟨result, loop, call⟩ := bind_eq_ok call
              obtain ⟨groupRead, bootstrap⟩ := reader_group_fields readGroup
              obtain ⟨digest, bytesEq, readDigest⟩ := reader_digest_fields readAddress
              have nz : 0 < size.val := Nat.pos_of_ne_zero
                (fun h => nonempty (UScalar.eq_of_val_eq h))
              have finish : finishDirectoryBlock result = Result.ok (.Ok (), after, input', tail, rows', reserved') := by
                cases result with
                | inl stopped => exact call
                | inr value =>
                  rcases value with ⟨d, i, r, rows, reserved⟩
                  exact call
              exact ⟨group, size, digest, wireAddress, addressBytes, rGroup, rCount, rDigest, groups, sizes, result,
                groupRead, reader_count_fields (by decide) readSize, nz,
                (fun h => singletonSize (singleIff.mpr h)),
                bootstrap, readDigest, bytesEq, converted, vec_push_val pushGroup, vec_push_val pushSize, loop, finish⟩

private inductive DirectoryParentFields :
    parse.artifact.wire.Reader → Option Nat → parse.artifact.wire.Reader → Prop
  | none {r tail} (flag : r.flag = Result.ok (.Ok false, tail)) : DirectoryParentFields r none tail
  | some {r mid tail word} (flag : r.flag = Result.ok (.Ok true, mid)) (parent : mid.u32 = Result.ok (.Ok word, tail)) :
      DirectoryParentFields r (some word.val) tail

private theorem directory_member_fields {r r₁ r₂ r₃ : parse.artifact.wire.Reader}
    {ref : parse.artifact.wire.Row} {arity : U32} {parent : Option Nat}
    (row : r.row = Result.ok (.Ok ref, r₁)) (readParent : DirectoryParentFields r₁ parent r₂)
    (readArity : r₂.u32 = Result.ok (.Ok arity, r₃)) :
    reads readDirMember (remainingBytes r)
      ⟨⟨UInt32.ofNat ref.slot.val, UInt32.ofNat ref.index.val⟩, parent, arity.val⟩ (remainingBytes r₃) := by
  have display := reader_row_fields row
  have arity := reader_u32_fields readArity
  cases readParent with
  | none flag =>
    have flag := reader_flag_fields flag
    simp only [reads] at display flag arity
    simp [reads, readDirMember, readRow, Bind.bind, StateT.bind, Pure.pure, StateT.pure, display, flag, arity]
  | some flag parent =>
    have flag := reader_flag_fields flag
    have parent := reader_u32_fields parent
    simp only [reads] at display flag parent arity
    simp [reads, readDirMember, readRow, Bind.bind, StateT.bind, Functor.map, StateT.map, Pure.pure, StateT.pure, display, flag, parent, arity]

open Lean Elab Tactic Meta in
elab "directory_next_call" h:ident fn:ident : tactic => withMainContext do
  let type ← inferType (mkFVar (← getFVarId h))
  let some (_, lhs, _) := type.eq? | throwError "expected a call equation"
  unless lhs.getAppFn.isConstOf ``Aeneas.Std.bind || lhs.getAppFn.isConstOf ``Bind.bind do
    throwError "expected a monadic bind"
  let args := lhs.getAppArgs
  let called := args[args.size - 2]!
  unless called.getAppFn.isConstOf (← realizeGlobalConstNoOverloadWithInfo fn) do
    throwError "different first call"

open Lean Elab Tactic Meta in
elab "directory_next_bind" h:ident : tactic => withMainContext do
  let type ← inferType (mkFVar (← getFVarId h))
  let some (_, lhs, _) := type.eq? | throwError "expected a call equation"
  unless lhs.getAppFn.isConstOf ``Aeneas.Std.bind || lhs.getAppFn.isConstOf ``Bind.bind do
    throwError "expected a monadic bind"

local macro "directory_advance " h:ident : tactic => `(tactic|
  first
  | dsimp! (config := {zeta := true, iota := true, proj := true}) only at $h:ident
  | simp only [lift, bind_ok, bind_tc_ok, Aeneas.Std.bind_assoc] at $h:ident
  | split at $h:ident
  | (directory_next_bind $h
     obtain ⟨stepValue, stepAt, $h⟩ := bind_eq_ok $h))

private theorem flag_if_true {r tail : parse.artifact.wire.Reader} {flag : Bool}
    (read : r.flag = Result.ok (.Ok flag, tail)) (tested : flag = true) :
    r.flag = Result.ok (.Ok true, tail) := by simpa only [tested] using read

private theorem flag_if_false {r tail : parse.artifact.wire.Reader} {flag : Bool}
    (read : r.flag = Result.ok (.Ok flag, tail)) (tested : ¬ flag = true) :
    r.flag = Result.ok (.Ok false, tail) := by
  simpa only [Bool.eq_false_of_not_eq_true tested] using read

private theorem prepend_directory_member {r r₁ r₂ r₃ tail : parse.artifact.wire.Reader}
    {ref : parse.artifact.wire.Row} {arity : U32} {count : Nat} {members : List DirMember}
    {parent : Option Nat}
    (row : r.row = Result.ok (.Ok ref, r₁)) (readArity : r₂.u32 = Result.ok (.Ok arity, r₃))
    (rest : reads (readMany count readDirMember) (remainingBytes r₃) members (remainingBytes tail))
    (readParent : DirectoryParentFields r₁ parent r₂) :
    reads (readMany (count + 1) readDirMember) (remainingBytes r)
      (⟨wireRow ref, parent, arity.val⟩ :: members) (remainingBytes tail) := by
  have member := directory_member_fields row readParent readArity
  simp only [reads] at member rest
  simp [reads, readMany, Bind.bind, StateT.bind, Pure.pure, StateT.pure, member, rest, wireRow]

private def readMemberRow {r tail : parse.artifact.wire.Reader} {ref : parse.artifact.wire.Row}
    (_ : r.row = Result.ok (.Ok ref, tail)) : parse.artifact.wire.Row := ref

private def readMemberWord {r tail : parse.artifact.wire.Reader} {word : U32}
    (_ : r.u32 = Result.ok (.Ok word, tail)) : U32 := word

/-- Physical member fields in the order in which the directory reserves them. -/
structure DirectoryMemberRead where
  key : U32
  display : U32
  generated : Bool
  arity : Usize
  digest : Array U8 32#usize
  member : U32
  wire : DirMember

/-- The generated flag and arity are the fields written at the same member
as the wire name. That reference resolves against the recorded name table. -/
def DirectoryMemberFields (rows : parse.artifact.arena.Rows) (imported : Slice parse.artifact.InstalledRows)
    (member : DirectoryMemberRead) : Prop :=
  member.wire.parent.isSome = member.generated ∧ member.wire.arity = member.arity.val ∧
  ∃ ref, member.wire.display = wireRow ref ∧
    parse.artifact.arena.resolve ref rows imported .Names = Result.ok (.Ok member.display)

private theorem DirectoryMemberFields.declarations {rows : parse.artifact.arena.Rows}
    {decls : alloc.vec.Vec U32} {imported : Slice parse.artifact.InstalledRows} {member : DirectoryMemberRead} :
    DirectoryMemberFields { rows with declarations := decls } imported member ↔
      DirectoryMemberFields rows imported member := by
  rfl

/-- The reservation set enforces distinct receiver keys across the entire directory. -/
def DirectoryKeysFresh (reserved : ReservedKeys) (keys : List U32) : Prop :=
  keys.Nodup ∧ ∀ key ∈ keys, Layered.Check.setMem reserved key = false

/-- Directory decoding reserves keys and interns names while retaining the
effective declaration map and its saved masks. -/
def DirectoryRowFrame (before after : parse.Input) (keys : List U32) : Prop :=
  DeclarationFrame before after ∧
  ∀ key ∈ keys, Leap.EndStatement.lookupDeclInMap before.env.decls key = Result.ok none

private theorem DirectoryRowFrame.append {before middle after : parse.Input} {left right : List U32}
    (first : DirectoryRowFrame before middle left) (rest : DirectoryRowFrame middle after right) :
    DirectoryRowFrame before after (left ++ right) := by
  refine ⟨first.1.trans rest.1, ?_⟩
  intro key found
  rcases List.mem_append.mp found with inLeft | inRight
  · exact first.2 key inLeft
  · simpa only [first.1.1.1] using rest.2 key inRight

/-- Directory reservation keeps the term store and the level operands decoded by the tables. -/
abbrev DirectoryReserveFrame (before after : parse.Input) (rows result : parse.artifact.arena.Rows)
    (keys : List U32) : Prop :=
  DirectoryRowFrame before after keys ∧ after.t = before.t ∧
    result.levels = rows.levels ∧ result.level_parameters = rows.level_parameters ∧
    result.names = rows.names ∧ result.terms = rows.terms

private theorem DirectoryReserveFrame.append {before middle after : parse.Input}
    {rows next result : parse.artifact.arena.Rows} {left right : List U32}
    (first : DirectoryReserveFrame before middle rows next left)
    (rest : DirectoryReserveFrame middle after next result right) :
    DirectoryReserveFrame before after rows result (left ++ right) :=
  ⟨first.1.append rest.1, rest.2.1.trans first.2.1,
    rest.2.2.1.trans first.2.2.1, rest.2.2.2.1.trans first.2.2.2.1,
    rest.2.2.2.2.1.trans first.2.2.2.2.1, rest.2.2.2.2.2.trans first.2.2.2.2.2⟩

private theorem directory_key_absent {input : env.Environment} {key : U32}
    {map : storage.Map U32 (alloc.sync.Arc env.Decl)}
    (mapAt : env.Environment.impl.decls input = Result.ok map)
    (absent : storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
      PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord map key = Result.ok false) :
    Leap.EndStatement.lookupDeclInMap input.decls key = Result.ok none := by
  cases Result.ok_injective mapAt
  unfold storage.Map.contains_key at absent
  obtain ⟨row, lookup, verdict⟩ := bind_eq_ok absent
  cases row with
  | none => exact lookup
  | some _ => cases Result.ok_injective verdict

private theorem DirectoryKeysFresh.append {before after : ReservedKeys} {left right : List U32}
    (freshLeft : DirectoryKeysFresh before left) (freshRight : DirectoryKeysFresh after right)
    (inserted : ∀ key ∈ left, Layered.Check.setMem after key = true)
    (preserved : ∀ key, Layered.Check.setMem before key = true → Layered.Check.setMem after key = true) :
    DirectoryKeysFresh before (left ++ right) := by
  refine ⟨List.nodup_append.mpr ⟨freshLeft.1, freshRight.1, ?_⟩, ?_⟩
  · intro key inLeft other inRight same
    subst other
    have conflict := freshRight.2 key inRight
    rw [inserted key inLeft] at conflict
    contradiction
  · intro key present
    rcases List.mem_append.mp present with inLeft | inRight
    · exact freshLeft.2 key inLeft
    · apply Bool.eq_false_of_not_eq_true
      intro taken
      have conflict := freshRight.2 key inRight
      rw [preserved key taken] at conflict
      contradiction

private def DirectoryKeysAdded (before after : ReservedKeys) (keys : List U32) : Prop :=
  DirectoryKeysFresh before keys ∧
  (∀ key ∈ keys, Layered.Check.setMem after key = true) ∧
  (∀ key, Layered.Check.setMem before key = true → Layered.Check.setMem after key = true)

private theorem directory_reservation_fields {before after : ReservedKeys} {key : U32}
    (call : std.collections.hash.set.HashSet.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher before key = Result.ok (true, after)) :
    DirectoryKeysAdded before after ([key]) := by
  have membership := Layered.Check.hs_insert _ _ _ Layered.Check.lawfulEq_u32 call
  unfold std.collections.hash.set.HashSet.insert at call
  obtain ⟨⟨old, table⟩, insertAt, call⟩ := bind_eq_ok call
  have previous := (Layered.Check.hm_insert _ _ _ Layered.Check.lawfulEq_u32 insertAt).2
  have accepted : old.isNone = true := (Prod.mk.inj (Result.ok_injective call)).1
  refine ⟨⟨by simp, ?_⟩, ?_, ?_⟩
  · intro k present
    have same : k = key := by simpa using present
    subst k
    unfold Layered.Check.setMem
    rw [← previous]
    cases old <;> simp_all
  · intro k present
    have same : k = key := by simpa using present
    subst k
    simp [membership]
  · intro k present
    by_cases same : k = key
    · subst k
      simp [membership]
    · simp [membership, Function.update_of_ne same, present]

private theorem DirectoryKeysAdded.cons {before middle after : ReservedKeys} {key : U32} {keys : List U32}
    (head : DirectoryKeysAdded before middle ([key])) (rest : DirectoryKeysAdded middle after keys) :
    DirectoryKeysAdded before after (key :: keys) := by
  refine ⟨head.1.append rest.1 head.2.1 head.2.2, ?_, fun k old => rest.2.2 k (head.2.2 k old)⟩
  intro k present
  rcases List.mem_cons.mp present with rfl | later
  · exact rest.2.2 k (head.2.1 k (by simp))
  · exact rest.2.1 k later

private def directoryMemberResult (imported : Slice parse.artifact.InstalledRows) (input : parse.Input)
    (reader : parse.artifact.wire.Reader)
    (prior : parse.artifact.decls.Directory) (rows : parse.artifact.arena.Rows)
    (reserved : ReservedKeys) (block : U32) (address : Array U8 32#usize) (first count : Nat) :
    DirectoryLoopReturn → Prop
  | .inl (.Err _, _, _, _, _, _) => True
  | .inl (.Ok (), _, _, _, _, _) => False
  | .inr (directory, output, tail, installed, final) =>
    ∃ (members : List DirMember) (placed : List DirectoryMemberRead),
      members.length = count ∧
      reads (readMany count readDirMember) (remainingBytes reader) members (remainingBytes tail) ∧
      placed.map (fun p : DirectoryMemberRead => p.member.val) = List.range' first count ∧
      (∀ p ∈ placed, p.digest = address) ∧
      installed.declarations.val = rows.declarations.val ++ placed.map (·.key) ∧
      directory.display.val = prior.display.val ++ placed.map (·.display) ∧
      directory.generated.val = prior.generated.val ++ placed.map (·.generated) ∧
      directory.arities.val = prior.arities.val ++ placed.map (·.arity) ∧
      directory.blocks.val = prior.blocks.val ++ placed.map (fun _ => block) ∧
      directory.addresses.val = prior.addresses.val ++ placed.map (fun p => (p.digest, p.member)) ∧
      directory.groups.val = prior.groups.val ∧ directory.sizes.val = prior.sizes.val ∧
      placed.map (·.wire) = members ∧
      DirectoryKeysAdded reserved final (placed.map (·.key)) ∧
      (∀ member ∈ placed, DirectoryMemberFields rows imported member) ∧ installed.names = rows.names ∧
      DirectoryReserveFrame input output rows installed (placed.map (·.key))

open Lean Elab Tactic Meta in
elab "directory_push_proof " vec:term " as " found:ident : tactic => withMainContext do
  let base ← elabTerm vec none
  for decl in (← getLCtx) do
    let some (_, lhs, _) := decl.type.eq? | continue
    unless lhs.getAppFn.isConstOf ``alloc.vec.Vec.push do continue
    let args := lhs.getAppArgs
    unless ← isDefEq args[args.size - 2]! base do continue
    let goal ← (← getMainGoal).assert found.getId decl.type decl.toExpr
    let (_, goal) ← goal.intro1P
    replaceMainGoal [goal]
    return
  throwError "expected a push from the indicated directory vector"

private def pushedValue {T : Type} {old new : alloc.vec.Vec T} {value : T}
    (_ : old.push value = Result.ok new) : T := value

set_option maxHeartbeats 1200000 in
-- The extracted member loop represents each early return with nested sums.
set_option linter.unusedTactic false in
-- The call guards select a bind without modifying the proof state.
private theorem directory_members_read (imported : Slice parse.artifact.InstalledRows) :
    ∀ directory input reader rows reserved block provenance group size address start index g s s1 returned,
      parse.artifact.decls.Directory.read_block_loop imported directory input reader rows reserved
        block provenance group size address start index g s s1 = Result.ok returned →
      directoryMemberResult imported input reader directory rows reserved block address index.val
        (size.val - index.val) returned := by
  intro directory input reader rows reserved block provenance group size address start index g s s1 returned
  generalize measured : size.val - index.val = remaining
  induction remaining using Nat.strong_induction_on generalizing directory input reader rows reserved block
      provenance group size address start index g s s1 returned with
  | h remaining ih =>
    intro call
    rw [parse.artifact.decls.Directory.read_block_loop] at call
    split at call
    · rename_i more
      repeat' first
        | (directory_next_call call parse.artifact.wire.Reader.row
           obtain ⟨⟨status, next⟩, displayAt, call⟩ := bind_eq_ok call
           cases status)
        | (directory_next_call call parse.artifact.wire.Reader.flag
           obtain ⟨⟨status, next⟩, flagAt, call⟩ := bind_eq_ok call
           cases status)
        | (directory_next_call call parse.artifact.wire.Reader.u32
           obtain ⟨⟨status, next⟩, wordAt, call⟩ := bind_eq_ok call
           cases status)
        | (directory_next_call call parse.artifact.arena.resolve
           obtain ⟨resolved, resolvedAt, call⟩ := bind_eq_ok call
           cases resolved)
        | (directory_next_call call std.collections.hash.set.HashSet.insert
           obtain ⟨⟨freshKey, nextReserved⟩, reservationAt, call⟩ := bind_eq_ok call)
        | (directory_next_call call env.Environment.name_key
           obtain ⟨nameKey, keyAt, call⟩ := bind_eq_ok call
           rw [nameKey_clone nameKey, bind_ok] at call
           cases nameKey)
        | (directory_next_call call env.Environment.str_name
           obtain ⟨⟨actualKey, namedEnv⟩, generatedNameAt, call⟩ := bind_eq_ok call)
        | (directory_next_call call parse.views.Input.replay_declaration_name
           obtain ⟨⟨actualKey, namedInput⟩, replayNameAt, call⟩ := bind_eq_ok call)
        | (directory_next_call call env.Environment.impl.decls
           obtain ⟨declMap, readDeclMap, call⟩ := bind_eq_ok call)
        | (directory_next_call call storage.Map.contains_key
           obtain ⟨presentKey, lookupKey, call⟩ := bind_eq_ok call)
        | directory_advance call
      all_goals try (cases Result.ok_injective call; exact True.intro)
      all_goals
        let next := index.wrapping_add 1#usize
        have more : index.val < size.val := more
        have advanced : next.val = index.val + 1 := usize_wrapping_succ_val index more (by scalar_tac)
        have shorter : size.val - next.val < remaining := by omega
        have following := ih _ shorter _ _ _ _ _ _ _ _ _ _ _ next _ _ _ _ rfl call
        rcases returned with error | ⟨out, final, tail, result, seen⟩
        · rcases error with ⟨status, _, _, _, _, _⟩
          cases status
          · cases following
          · trivial
        · obtain ⟨members, placed, len, rest, indices, digests, declarations, displays, generated,
              arities, blocks, addresses, groups, sizes, wire, fresh, fields, namesKept, frame⟩ := following
          have count : remaining = (size.val - next.val) + 1 := by omega
          directory_push_proof rows.declarations as pushKey
          rw [show freshKey = true from by assumption] at reservationAt
          have headFresh := directory_reservation_fields reservationAt
          directory_push_proof directory.display as pushDisplay
          directory_push_proof directory.generated as pushGenerated
          directory_push_proof directory.arities as pushArity
          directory_push_proof directory.blocks as pushBlock
          directory_push_proof directory.addresses as pushAddress
          let displayRef := readMemberRow displayAt
          let arityWord := readMemberWord wordAt
          obtain ⟨parent, parsed, generatedAt⟩ :
              ∃ parent : Option Nat, reads (readMany remaining readDirMember) (remainingBytes reader)
                (⟨wireRow displayRef, parent, arityWord.val⟩ :: members) (remainingBytes tail) ∧
                parent.isSome = pushedValue pushGenerated := by
            rw [count]
            first
            | refine ⟨none, prepend_directory_member displayAt wordAt rest (.none (flag_if_false flagAt ‹_›)), ?_⟩
              exact (Bool.eq_false_of_not_eq_true ‹_›).symm
            | refine ⟨some _, prepend_directory_member displayAt wordAt rest
                (.some (flag_if_true flagAt ‹_›) (by assumption)), ?_⟩
              exact (show _ = true by assumption).symm
          let wireMember : DirMember := ⟨wireRow displayRef, parent, arityWord.val⟩
          let member := (pushedValue pushAddress).2
          have atIndex : parse.artifact.wire.index32 index = Result.ok (.Ok member) := by assumption
          let head : DirectoryMemberRead :=
            ⟨pushedValue pushKey, pushedValue pushDisplay, pushedValue pushGenerated,
             pushedValue pushArity, address, member, wireMember⟩
          refine ⟨wireMember :: members, head :: placed, by simp only [List.length_cons, len, count],
            parsed, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, groups, sizes, by simp only [List.map_cons, head, wire], headFresh.cons fresh, ?_, namesKept, ?_⟩
          · simp only [List.map_cons, head, index32_value atIndex, indices, advanced, count, List.range'_succ]
          · intro p contains
            rcases List.mem_cons.mp contains with rfl | old
            · rfl
            · exact digests p old
          · dsimp only at declarations
            rw [declarations, vec_push_val pushKey, List.map_cons, List.append_assoc, List.singleton_append]
            rfl
          · dsimp only at displays
            rw [displays, vec_push_val pushDisplay, List.map_cons, List.append_assoc, List.singleton_append]
            rfl
          · dsimp only at generated
            rw [generated, vec_push_val pushGenerated, List.map_cons, List.append_assoc, List.singleton_append]
            rfl
          · dsimp only at arities
            rw [arities, vec_push_val pushArity, List.map_cons, List.append_assoc, List.singleton_append]
            rfl
          · dsimp only at blocks
            rw [blocks, vec_push_val pushBlock, List.map_cons, List.append_assoc, List.singleton_append]
          · dsimp only at addresses
            rw [addresses, vec_push_val pushAddress, List.map_cons, List.append_assoc, List.singleton_append]
            rfl
          · intro p present
            rcases List.mem_cons.mp present with rfl | earlier
            · refine ⟨generatedAt, ?_, displayRef, rfl, resolvedAt⟩
              dsimp only [head, wireMember, arityWord, readMemberWord, pushedValue]
              scalar_tac
            · exact DirectoryMemberFields.declarations.mp (fields p earlier)
          · rw [show presentKey = false from Bool.eq_false_of_not_eq_true (by assumption)] at lookupKey
            have vacant := directory_key_absent readDeclMap lookupKey
            refine DirectoryReserveFrame.append (left := [head.key]) ?_ frame
            first
            | have kept := str_name_decl_frame generatedNameAt
              refine ⟨⟨.str generatedNameAt (.suffix keyAt), ?_⟩, rfl, rfl, rfl, rfl, rfl⟩
              simpa only [List.mem_singleton, forall_eq, head, pushedValue, kept.1] using vacant
            | obtain ⟨named, terms⟩ := view_declaration_name_frame replayNameAt
              refine ⟨⟨named, ?_⟩, terms, rfl, rfl, rfl, rfl⟩
              simpa only [List.mem_singleton, forall_eq, head, pushedValue, named.1.1] using vacant
    · rename_i done
      cases Result.ok_injective call
      have count : remaining = 0 := by
        have bound : size.val ≤ index.val := Nat.le_of_not_gt done
        omega
      refine ⟨[], [], count.symm, ?_, ?_, by simp, by simp, by simp, by simp, by simp, by simp, by simp, rfl, rfl, rfl, ⟨⟨by simp, by simp⟩, by simp, fun _ old => old⟩, by simp, rfl, ⟨⟨DeclarationFrame.refl _, by simp⟩, rfl, rfl, rfl, rfl, rfl⟩⟩
      · rw [count]; rfl
      · rw [count]; rfl

/-- The actual directory rows of one independently decoded block. -/
structure DirectoryBlockRead where
  ordinal : U32
  group : parse.artifact.decls.Group
  size : Usize
  digest : Digest
  members : List DirMember
  placed : List DirectoryMemberRead
  single : group = .Single → size.val = 1

def DirectoryBlockRead.record (b : DirectoryBlockRead) : DirBlock :=
  ⟨groupView b.group, b.digest, b.members⟩

theorem directory_block_placement {prior after : parse.artifact.decls.Directory} {input input' : parse.Input}
    {r tail : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {rows rows' : parse.artifact.arena.Rows} {reserved reserved' : ReservedKeys} {block : U32}
    {provenance : parse.artifact.manifest.Provenance}
    (call : prior.read_block input r imported rows reserved block provenance =
      Result.ok (.Ok (), after, input', tail, rows', reserved')) :
    ∃ decoded : DirectoryBlockRead,
      reads (readDirBlock (provenanceView provenance)) (remainingBytes r)
        decoded.record (remainingBytes tail) ∧
      decoded.ordinal = block ∧ decoded.members.length = decoded.size.val ∧
      decoded.placed.map (fun p => p.member.val) = List.range' 0 decoded.size.val ∧
      (∀ p ∈ decoded.placed, p.digest.val.map (fun b => UInt8.ofNat b.val) = decoded.digest.toArray.toList) ∧
      rows'.declarations.val = rows.declarations.val ++ decoded.placed.map (·.key) ∧
      after.display.val = prior.display.val ++ decoded.placed.map (·.display) ∧
      after.generated.val = prior.generated.val ++ decoded.placed.map (·.generated) ∧
      after.arities.val = prior.arities.val ++ decoded.placed.map (·.arity) ∧
      after.blocks.val = prior.blocks.val ++ decoded.placed.map (fun _ => block) ∧
      after.addresses.val = prior.addresses.val ++ decoded.placed.map (fun p => (p.digest, p.member)) ∧
      after.groups.val = prior.groups.val ++ [decoded.group] ∧
      after.sizes.val = prior.sizes.val ++ [decoded.size] ∧
      decoded.placed.map (·.wire) = decoded.members ∧
      DirectoryKeysAdded reserved reserved' (decoded.placed.map (·.key)) ∧
      (∀ member ∈ decoded.placed, DirectoryMemberFields rows imported member) ∧ rows'.names = rows.names ∧
      DirectoryReserveFrame input input' rows rows' (decoded.placed.map (·.key)) := by
  obtain ⟨group, size, digest, wireAddress, addressBytes, rGroup, rCount, rDigest, groups, sizes, result,
    groupField, sizeField, positive, single, bootstrap, digestField, digestBytes, addressAt, groupsAt, sizesAt, loop, returned⟩ :=
    directory_block_header call
  have observed := directory_members_read imported { prior with groups := groups, sizes := sizes }
    input rDigest rows reserved block provenance group size wireAddress (alloc.vec.Vec.len rows.declarations)
    0#usize .Single rGroup.remaining rCount.remaining result loop
  cases result with
  | inl stopped =>
    cases Result.ok_injective returned
    exact observed.elim
  | inr completed =>
    rcases completed with ⟨directory, out, cursor, table, seen⟩
    cases Result.ok_injective returned
    obtain ⟨members, placed, count, rest, indices, hashes, decls, displays, generated,
      arities, blocks, addresses, groupsKept, sizesKept, wire, fresh, fields, namesKept, frame⟩ := observed
    have lengthEq : members.length = size.val := by simpa using count
    have wireDigest : digest.toArray.toList =
        wireAddress.val.map (fun b => UInt8.ofNat b.val) := by
      unfold core.array.TryFromArrayCopySlice.try_from at addressAt
      split at addressAt
      · cases core.result.Result.Ok.inj (Result.ok_injective addressAt)
        simpa using congrArg Array.toList digestBytes
      · cases Result.ok_injective addressAt
    have singleGuard : groupView group = .single → size.val = 1 := by
      intro h
      cases group <;> first | exact single rfl | cases h
    have bootstrapGuard : groupView group = .bootstrapInductive →
        provenanceView provenance = .stockBootstrap := by
      intro h
      have tag : group = .BootstrapInductive := by cases group <;> first | rfl | cases h
      rw [bootstrap tag]
      rfl
    change reads (readMany (size.val - (0#usize).val) readDirMember)
      (remainingBytes rDigest) members (remainingBytes tail) at rest
    have zero : (0#usize).val = 0 := rfl
    simp only [reads, zero, Nat.sub_zero] at rest
    simp only [reads] at groupField sizeField digestField
    refine ⟨⟨block, group, size, digest, members, placed, single⟩, ?_, rfl, lengthEq, ?_, ?_, decls, displays, generated,
      arities, blocks, addresses, ?_, ?_, wire, fresh, fields, namesKept, frame⟩
    · simp [reads, readDirBlock, Bind.bind, StateT.bind, Pure.pure, StateT.pure, groupField, sizeField,
        guard, positive, ite_eq_left singleGuard, ite_eq_left bootstrapGuard, digestField, rest, DirectoryBlockRead.record]
    · simpa only [zero, Nat.sub_zero] using indices
    · intro p present
      rw [hashes p present, wireDigest]
    · exact groupsKept.trans groupsAt
    · exact sizesKept.trans sizesAt


/-- The independent block parser consumes the successful directory block at
the exact cursor returned by the member loop. -/
theorem directory_block_fields {prior after : parse.artifact.decls.Directory} {input input' : parse.Input}
    {r tail : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {rows rows' : parse.artifact.arena.Rows} {reserved reserved' : ReservedKeys} {block : U32}
    {provenance : parse.artifact.manifest.Provenance}
    (call : prior.read_block input r imported rows reserved block provenance =
      Result.ok (.Ok (), after, input', tail, rows', reserved')) :
    ∃ decoded, reads (readDirBlock (provenanceView provenance)) (remainingBytes r)
      decoded (remainingBytes tail) := by
  obtain ⟨b, read, _⟩ := directory_block_placement call
  exact ⟨b.record, read⟩

private abbrev ReadDirectoryResult :=
  core.result.Result parse.artifact.decls.Directory (error_ast.Error error.Diagnostic) ×
    parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Rows

private abbrev DirectoryReadLoopReturn :=
  ReadDirectoryResult ⊕ (parse.artifact.decls.Directory × parse.Input × parse.artifact.wire.Reader ×
    parse.artifact.arena.Rows)

/-- The arrays emitted by the directory carry the same block and member order
as the independent parse. -/
def DirectoryColumns (prior out : parse.artifact.decls.Directory)
    (rows result : parse.artifact.arena.Rows) (blocks : List DirectoryBlockRead) : Prop :=
  out.groups.val = prior.groups.val ++ blocks.map (·.group) ∧
  out.sizes.val = prior.sizes.val ++ blocks.map (·.size) ∧
  result.declarations.val = rows.declarations.val ++ blocks.flatMap (fun b => b.placed.map (·.key)) ∧
  out.display.val = prior.display.val ++ blocks.flatMap (fun b => b.placed.map (·.display)) ∧
  out.generated.val = prior.generated.val ++ blocks.flatMap (fun b => b.placed.map (·.generated)) ∧
  out.arities.val = prior.arities.val ++ blocks.flatMap (fun b => b.placed.map (·.arity)) ∧
  out.blocks.val = prior.blocks.val ++ blocks.flatMap (fun b => b.placed.map (fun _ => b.ordinal)) ∧
  out.addresses.val = prior.addresses.val ++ blocks.flatMap (fun b => b.placed.map (fun p => (p.digest, p.member)))

def DirectoryMembersAligned (blocks : List DirectoryBlockRead) : Prop :=
  ∀ b ∈ blocks, b.members.length = b.size.val ∧
    b.placed.map (fun p => p.member.val) = List.range' 0 b.size.val ∧
    (∀ p ∈ b.placed, p.digest.val.map (fun w => UInt8.ofNat w.val) = b.digest.toArray.toList) ∧
    b.placed.map (·.wire) = b.members

private def directoryReadLoopFields (provenance : parse.artifact.manifest.Provenance) (input : parse.Input)
    (reader : parse.artifact.wire.Reader) (prior : parse.artifact.decls.Directory)
    (rows : parse.artifact.arena.Rows) (imported : Slice parse.artifact.InstalledRows)
    (reserved : ReservedKeys) (first count : Nat) : DirectoryReadLoopReturn → Prop
  | .inl (.Err _, _, _, _) => True
  | .inl (.Ok _, _, _, _) => False
  | .inr (out, output, tail, result) =>
    ∃ blocks : List DirectoryBlockRead,
      reads (readMany count (readDirBlock (provenanceView provenance))) (remainingBytes reader)
        (blocks.map DirectoryBlockRead.record) (remainingBytes tail) ∧
      blocks.map (fun b => b.ordinal.val) = List.range' (first + 1) count ∧
      DirectoryMembersAligned blocks ∧ DirectoryColumns prior out rows result blocks ∧
      DirectoryKeysFresh reserved (blocks.flatMap (fun b => b.placed.map (·.key))) ∧
      (∀ b ∈ blocks, ∀ member ∈ b.placed, DirectoryMemberFields rows imported member) ∧
      result.names = rows.names ∧
      DirectoryReserveFrame input output rows result (blocks.flatMap (fun b => b.placed.map (·.key)))

private theorem directory_blocks_read (imported : Slice parse.artifact.InstalledRows) :
    ∀ input reader rows provenance count directory reserved block returned,
      parse.artifact.decls.read_directory_loop imported input reader rows provenance count directory reserved
        block = Result.ok returned →
      directoryReadLoopFields provenance input reader directory rows imported reserved block.val
        (count.val - block.val) returned := by
  intro input reader rows provenance count directory reserved block returned
  generalize measured : count.val - block.val = remaining
  induction remaining using Nat.strong_induction_on generalizing input reader rows provenance count
      directory reserved block returned with
  | h remaining ih =>
    intro call
    rw [parse.artifact.decls.read_directory_loop] at call
    split at call
    · rename_i more
      simp only [lift, bind_ok] at call
      obtain ⟨number, indexed, call⟩ := bind_eq_ok call
      cases number with
      | Err _ =>
        simp only [bind_ok] at call
        cases Result.ok_injective call
        trivial
      | Ok number =>
        obtain ⟨step, readStep, call⟩ := bind_eq_ok call
        obtain ⟨⟨status, out, middle, nextReader, nextRows, nextReserved⟩, readBlock, readStep⟩ :=
          bind_eq_ok readStep
        cases status with
        | Err _ =>
          cases Result.ok_injective readStep
          cases Result.ok_injective call
          trivial
        | Ok accepted =>
          cases accepted
          cases Result.ok_injective readStep
          let next := block.wrapping_add 1#usize
          have more : block.val < count.val := more
          have advanced : next.val = block.val + 1 := usize_wrapping_succ_val block more (by scalar_tac)
          have shorter : count.val - next.val < remaining := by omega
          have rest := ih _ shorter middle nextReader nextRows provenance count out nextReserved next
            returned rfl call
          cases returned with
          | inl stopped =>
            rcases stopped with ⟨status, _, _, _⟩
            cases status <;> exact rest
          | inr complete =>
            rcases complete with ⟨out, input', tail, rows'⟩
            obtain ⟨blocks, readRest, ordinals, aligned, columns, laterFresh, restFields, namesKept, restFrame⟩ := rest
            obtain ⟨decoded, fields, blockAt, sizeAt, memberOrder, memberHashes, keyWrite, displayWrite,
              genWrite, arityWrite, blockWrite, addressWrite, groupWrite, sizeWrite, wire, headFresh, ownFields, namesStep, headFrame⟩ :=
              directory_block_placement readBlock
            have ordinalAt : decoded.ordinal.val = block.val + 1 :=
              (congrArg UScalar.val blockAt).trans ((index32_value indexed).trans advanced)
            have len : remaining = (count.val - next.val) + 1 := by omega
            obtain ⟨groups, sizes, keys, displays, generations, arities, ords, addresses⟩ := columns
            refine ⟨decoded :: blocks, ?_, ?_, ?_, ?_, ?_, ?_, namesKept.trans namesStep, headFrame.append restFrame⟩
            · simp only [reads] at fields readRest ⊢
              rw [len]
              simp [readMany, List.map_cons, Bind.bind, StateT.bind, Pure.pure, StateT.pure, fields, readRest]
            · rw [List.map_cons, ordinalAt, ordinals, len, List.range'_succ, advanced]
            · intro b member
              rcases List.mem_cons.mp member with rfl | earlier
              · exact ⟨sizeAt, memberOrder, memberHashes, wire⟩
              · exact aligned b earlier
            · simp only [DirectoryColumns, List.map_cons, List.flatMap_cons, groups, sizes, keys, displays,
                generations, arities, ords, addresses, groupWrite, sizeWrite, keyWrite, displayWrite,
                genWrite, arityWrite, blockWrite, addressWrite, List.append_assoc, blockAt, List.singleton_append,
                and_self]
            · exact headFresh.1.append laterFresh headFresh.2.1 headFresh.2.2
            · intro b present member memberAt
              rcases List.mem_cons.mp present with rfl | earlier
              · exact ownFields member memberAt
              · have fields := restFields b earlier member memberAt
                unfold DirectoryMemberFields at fields ⊢
                obtain ⟨generated, arity, ref, same, resolved⟩ := fields
                exact ⟨generated, arity, ref, same, by
                  unfold parse.artifact.arena.resolve at resolved ⊢
                  simpa only [parse.artifact.arena.Rows.table, namesStep] using resolved⟩
    · rename_i done
      cases Result.ok_injective call
      have empty : remaining = 0 := by
        have bound : count.val ≤ block.val := Nat.le_of_not_gt done
        omega
      refine ⟨[], ?_, ?_, by simp [DirectoryMembersAligned], by simp [DirectoryColumns], by simp [DirectoryKeysFresh], by simp, rfl, ⟨⟨DeclarationFrame.refl _, by simp⟩, rfl, rfl, rfl, rfl, rfl⟩⟩
      · rw [empty]; rfl
      · rw [empty]; rfl

def emptyDirectory : parse.artifact.decls.Directory :=
  ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _,
    alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩

/-- A successful directory read parses the same counted block sequence and
leaves the cursor at the first byte of the term table. -/
theorem directory_placement {r tail : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {input output : parse.Input} {rows rows' : parse.artifact.arena.Rows}
    {provenance : parse.artifact.manifest.Provenance} {directory : parse.artifact.decls.Directory}
    (call : parse.artifact.decls.read_directory input r imported rows provenance = Result.ok (.Ok directory, output, tail, rows')) :
    ∃ blocks : List DirectoryBlockRead,
      reads (readVec 37 (readDirBlock (provenanceView provenance))) (remainingBytes r)
        (blocks.map DirectoryBlockRead.record) (remainingBytes tail) ∧
      blocks.map (fun b => b.ordinal.val) = List.range' 1 blocks.length ∧
      DirectoryMembersAligned blocks ∧
      DirectoryColumns emptyDirectory directory rows rows' blocks ∧
      (blocks.flatMap (fun b => b.placed.map (·.key))).Nodup ∧
      (∀ b ∈ blocks, ∀ member ∈ b.placed, DirectoryMemberFields rows imported member) ∧
      DirectoryReserveFrame input output rows rows' (blocks.flatMap (fun b => b.placed.map (·.key))) := by
  unfold parse.artifact.decls.read_directory at call
  obtain ⟨⟨status, afterCount⟩, countCall, call⟩ := bind_eq_ok call
  cases status with
  | Err _ => cases Result.ok_injective call
  | Ok count =>
    obtain ⟨reserved, allocated, call⟩ := bind_eq_ok call
    obtain ⟨result, loop, call⟩ := bind_eq_ok call
    have fields := directory_blocks_read imported input afterCount rows provenance count _ reserved 0#usize result loop
    cases result with
    | inl stopped =>
      cases Result.ok_injective call
      exact fields.elim
    | inr completed =>
      rcases completed with ⟨d, output', tail', rows''⟩
      cases Result.ok_injective call
      obtain ⟨blocks, readBlocks, positions, aligned, columns, fresh, members, _, frame⟩ := fields
      have counted : readCount 37 (remainingBytes r) = some (count.val, remainingBytes afterCount) :=
        reader_count_fields (by decide : 0 < (37#usize).val) countCall
      have zero : (0#usize).val = 0 := rfl
      simp only [reads, zero, Nat.sub_zero] at readBlocks positions
      have len : blocks.length = count.val := by simpa using congrArg List.length positions
      exact ⟨blocks, by simp [reads, readVec, Bind.bind, StateT.bind, counted, readBlocks],
        by simpa only [len] using positions, aligned, columns, fresh.1, members, frame⟩


/-- The directory reserves keys in flattened order while retaining each member's
block ordinal and supplied address. -/
def directoryMembers (blocks : List DirectoryBlockRead) : List (U32 × DirectoryMemberRead) :=
  blocks.flatMap fun b => b.placed.map fun p => (b.ordinal, p)

def localDirectoryMember (sectionId : SectionId) (blocks : List DirectoryBlockRead)
    (address : RowAddress) : Option (U32 × DirectoryMemberRead) :=
  if address.sectionId = sectionId ∧ address.table = .decl then
    (directoryMembers blocks)[address.index]?
  else none

theorem localDirectoryMember.fields {rows : parse.artifact.arena.Rows}
    {imported : Slice parse.artifact.InstalledRows} {sectionId : SectionId}
    {blocks : List DirectoryBlockRead} {address : RowAddress}
    {ordinal : U32} {member : DirectoryMemberRead}
    (fields : ∀ b ∈ blocks, ∀ member ∈ b.placed, DirectoryMemberFields rows imported member)
    (hit : localDirectoryMember sectionId blocks address = some (ordinal, member)) :
    DirectoryMemberFields rows imported member := by
  unfold localDirectoryMember at hit
  split at hit
  · have included := List.mem_of_getElem? hit
    obtain ⟨block, selected, members⟩ := List.mem_flatMap.mp included
    obtain ⟨found, memberAt, equal⟩ := List.mem_map.mp members
    cases equal
    exact fields block selected _ memberAt
  · contradiction

/-- Each local declaration address identifies the row reserved at that flattened index,
its display and generated bit, and its separately supplied digest and member ordinal. -/
theorem DirectoryColumns.localMember {rows result : parse.artifact.arena.Rows}
    {directory : parse.artifact.decls.Directory} {sectionId : SectionId}
    {blocks : List DirectoryBlockRead} {address : RowAddress}
    {ordinal : U32} {member : DirectoryMemberRead}
    (columns : DirectoryColumns emptyDirectory directory rows result blocks)
    (hit : localDirectoryMember sectionId blocks address = some (ordinal, member)) :
    result.declarations.val[rows.declarations.val.length + address.index]? = some member.key ∧
    directory.display.val[address.index]? = some member.display ∧
    directory.generated.val[address.index]? = some member.generated ∧
    directory.arities.val[address.index]? = some member.arity ∧
    directory.blocks.val[address.index]? = some ordinal ∧
    directory.addresses.val[address.index]? = some (member.digest, member.member) := by
  unfold localDirectoryMember at hit
  split at hit
  · obtain ⟨_, _, keys, displays, flags, arities, ordinals, digests⟩ := columns
    have readColumn {α : Type} (f : U32 × DirectoryMemberRead → α) :
        ((directoryMembers blocks).map f)[address.index]? = some (f (ordinal, member)) := by
      simp only [List.getElem?_map, hit, Option.map_some]
    have flattenColumn {α : Type} (f : U32 × DirectoryMemberRead → α) :
        (directoryMembers blocks).map f =
          blocks.flatMap (fun b => b.placed.map fun p => f (b.ordinal, p)) := by
      simp [directoryMembers, List.map_flatMap, List.map_map, Function.comp_def]
    simp only [emptyDirectory, alloc.vec.Vec.new] at displays flags arities ordinals digests
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [keys, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      rw [← flattenColumn (·.2.key)]
      exact readColumn _
    · rw [displays, ← flattenColumn (·.2.display)]
      exact readColumn _
    · rw [flags, ← flattenColumn (·.2.generated)]
      exact readColumn _
    · rw [arities, ← flattenColumn (·.2.arity)]
      exact readColumn _
    · rw [ordinals, ← flattenColumn Prod.fst]
      exact readColumn _
    · rw [digests, ← flattenColumn (fun p => (p.2.digest, p.2.member))]
      exact readColumn _
  · contradiction

/-- The receiver's local declaration address map is injective on the reserved keys. -/
theorem localDirectoryMember_key_injective {sectionId : SectionId}
    {blocks : List DirectoryBlockRead} {left right : RowAddress}
    {leftOrdinal rightOrdinal : U32} {leftMember rightMember : DirectoryMemberRead}
    (fresh : (blocks.flatMap (fun b => b.placed.map (·.key))).Nodup)
    (leftAt : localDirectoryMember sectionId blocks left = some (leftOrdinal, leftMember))
    (rightAt : localDirectoryMember sectionId blocks right = some (rightOrdinal, rightMember))
    (same : leftMember.key = rightMember.key) : left = right := by
  unfold localDirectoryMember at leftAt rightAt
  split at leftAt
  · rename_i leftAddress
    split at rightAt
    · rename_i rightAddress
      let keys := (directoryMembers blocks).map (fun p => p.2.key)
      have distinct : keys.Nodup := by
        simpa [keys, directoryMembers, List.map_flatMap, List.map_map, Function.comp_def] using fresh
      have leftKey : keys[left.index]? = some leftMember.key := by
        simp only [keys, List.getElem?_map, leftAt, Option.map_some]
      have rightKey : keys[right.index]? = some leftMember.key := by
        simp only [keys, List.getElem?_map, rightAt, Option.map_some, same]
      have indices := distinct.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp leftKey).1
        (leftKey.trans rightKey.symm)
      cases left
      cases right
      simp_all
    · contradiction
  · contradiction

/-- A successful directory read parses the same counted block sequence and
leaves the cursor at the first byte of the term table. -/
theorem directory_reads {r tail : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {input output : parse.Input} {rows rows' : parse.artifact.arena.Rows}
    {provenance : parse.artifact.manifest.Provenance} {directory : parse.artifact.decls.Directory}
    (call : parse.artifact.decls.read_directory input r imported rows provenance = Result.ok (.Ok directory, output, tail, rows')) :
    ∃ blocks, reads (readVec 37 (readDirBlock (provenanceView provenance))) (remainingBytes r)
      blocks (remainingBytes tail) := by
  obtain ⟨blocks, readsAt, _⟩ := directory_placement call
  exact ⟨blocks.map DirectoryBlockRead.record, readsAt⟩

/-- The actual acquisition's directory witness identifies the entries in its reserved
declaration array and in the address array handed to registration. -/
theorem ReaderBinds.directory_members {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag) :
    ∃ blocks : List DirectoryBlockRead,
      reads (readVec 37 (readDirBlock (provenanceView tag))) (remainingBytes call.replay.tablesTail)
        (blocks.map DirectoryBlockRead.record) (remainingBytes call.replay.dirTail) ∧
      blocks.map (fun b => b.ordinal.val) = List.range' 1 blocks.length ∧
      DirectoryMembersAligned blocks ∧
      DirectoryColumns emptyDirectory call.replay.directory call.replay.tables call.replay.dirRows blocks ∧
      (blocks.flatMap (fun b => b.placed.map (·.key))).Nodup ∧
      (∀ b ∈ blocks, ∀ member ∈ b.placed, DirectoryMemberFields call.replay.tables call.replay.imported.deref member) ∧
      ∀ sectionId address ordinal member,
        localDirectoryMember sectionId blocks address = some (ordinal, member) →
        call.addresses.val[address.index]? = some (member.digest, member.member) := by
  obtain ⟨blocks, read, ordinals, members, columns, fresh, fields, _⟩ := directory_placement call.replay.readDirectory
  refine ⟨blocks, read, ordinals, members, columns, fresh, fields, ?_⟩
  intro sectionId address ordinal member hit
  rw [call.replay.memberAddresses]
  exact (columns.localMember hit).2.2.2.2.2

/-- Through the declaration directory, the independent decoder reads exactly
the prefix consumed by a successful acquisition. -/
theorem ReaderBinds.directory_prefix {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag) :
    ∃ (manifest : Manifest) (names : List NameRec) (levels : List LevelRec) (layout : List DirectoryBlockRead),
      manifest.tag = provenanceView tag ∧
      reads (do
        let hd ← readManifestPrefix
        let sparse ← readVec 36 readDependency
        let names ← readVec 1 readName
        let levels ← readVec 1 readLevel
        let blocks ← readVec 37 (readDirBlock hd.tag)
        pure ({ hd with sparse }, names, levels, blocks))
        (bytes.val.map fun b => UInt8.ofNat b.val) (manifest, names, levels, layout.map DirectoryBlockRead.record)
        (remainingBytes call.replay.dirTail) ∧
      (layout.map DirectoryBlockRead.record).map (fun b => b.members.length) =
        call.replay.directory.sizes.val.map UScalar.val ∧
      DirectoryMembersAligned layout ∧
      DirectoryColumns emptyDirectory call.replay.directory call.replay.tables call.replay.dirRows layout ∧
      (layout.flatMap (fun b => b.placed.map (·.key))).Nodup ∧
      (∀ b ∈ layout, ∀ member ∈ b.placed,
        DirectoryMemberFields call.replay.tables call.replay.imported.deref member) ∧
      StructuralReadsAt call.replay.initialRows call.replay.tables call.replay.imported.deref names levels ∧
      reads (readVec 37 (readDirBlock (provenanceView tag))) (remainingBytes call.replay.tablesTail)
        (layout.map DirectoryBlockRead.record) (remainingBytes call.replay.dirTail) := by
  obtain ⟨manifest, _, manifestRead, _, _, provenance, _⟩ := call.manifest_fields
  obtain ⟨names, levels, _, namesRead, levelsRead, structural⟩ := read_tables_decoded call.replay.readTables
  obtain ⟨layout, directoryRead, _, aligned, columns, distinct, fields, _⟩ := directory_placement call.replay.readDirectory
  let blocks := layout.map DirectoryBlockRead.record
  have counts : blocks.map (fun b => b.members.length) = call.replay.directory.sizes.val.map UScalar.val := by
    rw [columns.2.1]
    simp only [emptyDirectory, alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append,
      List.map_map, DirectoryBlockRead.record, Function.comp_def, blocks]
    exact List.map_congr_left (fun b present => (aligned b present).1)
  refine ⟨manifest, names, levels, layout, provenance, ?_, counts, aligned, columns, distinct, fields, structural, directoryRead⟩
  let input := bytes.val.map fun b => UInt8.ofNat b.val
  have inputAt : bytes.val.map (fun b => UInt8.ofNat b.val) = input := rfl
  simp only [reads, Bind.bind, StateT.bind, Pure.pure, StateT.pure, inputAt] at manifestRead ⊢
  cases gotHeader : readManifestPrefix input with
  | none => simp [gotHeader] at manifestRead
  | some data =>
    obtain ⟨header, afterHeader⟩ := data
    cases sparse : readVec 36 readDependency afterHeader with
    | none => simp [gotHeader, sparse] at manifestRead
    | some data =>
      obtain ⟨refs, afterRefs⟩ := data
      have parsed : ({ header with sparse := refs }, afterRefs) =
          (manifest, remainingBytes call.replay.refsTail) := by
        simpa [gotHeader, sparse] using manifestRead
      obtain ⟨manifestEq, refsTail⟩ := Prod.mk.inj parsed
      have tagEq : header.tag = provenanceView tag := by
        exact (congrArg Manifest.tag manifestEq).trans provenance
      simp only [reads] at namesRead levelsRead directoryRead
      simp only [sparse, Option.bind_some, refsTail, namesRead, levelsRead, tagEq, directoryRead]
      have rebuilt : { header with sparse := refs, tag := provenanceView tag } = manifest := by
        rw [← tagEq]
        exact manifestEq
      rw [rebuilt]

end Layered.Check.ModuleCodec
