import Layered.Check.ModuleDirectory
import Layered.Check.ModuleRulePayloads

/-! # Declaration payload reads for module artifacts -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement.ModuleWire

namespace Layered.Check.ModuleCodec

open Lean.Parser.Tactic in
local macro "unpack_replay " h:ident : tactic => `(tactic|
  (try dsimp! only at $h:ident
   try simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at $h:ident
   try dsimp! only at $h:ident))

open Lean.Parser.Tactic in
local macro "reject_replay " h:ident : tactic => `(tactic|
  (repeat' first
    | solve | contradiction | cases Result.ok_injective $h:ident
    | (directory_next_bind $h
       obtain ⟨stepValue, stepAt, $h:ident⟩ := bind_eq_ok $h:ident)
    | dsimp! only at $h:ident
    | simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at $h:ident
    | split at $h:ident))

private theorem declaration_loop_not_ok (block : parse.artifact.decls.BlockReader)
    (row : env.Decl) (tail : parse.artifact.wire.Reader) :
    ∀ i input reader group index unsafeFlag partialFlag params tyRef tag ty np ni nm nn k
      induct count rules j s s1 s2 s3 s4 s5 s6 s7 s8 s9 s10,
      block.declaration_loop i input reader group index unsafeFlag partialFlag params tyRef tag
        ty np ni nm nn k induct count rules j s s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 =
        ok (.inl (.Ok row, tail)) → False := by
  partial_induct parse.artifact.decls.BlockReader.declaration_loop
  intro loop ih i input reader group index unsafeFlag partialFlag params tyRef tag ty np ni nm nn k
    induct count rules j s s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 read
  dsimp! only at read
  split at read
  · obtain ⟨⟨ref, _⟩, _, read⟩ := bind_eq_ok read
    cases ref with
    | Err _ =>
      unpack_replay read
      cases Result.ok_injective read
    | Ok _ =>
      unpack_replay read
      obtain ⟨decl, _, read⟩ := bind_eq_ok read
      cases decl with
      | Err _ =>
        unpack_replay read
        cases Result.ok_injective read
      | Ok _ =>
        unpack_replay read
        obtain ⟨⟨count, _⟩, _, read⟩ := bind_eq_ok read
        cases count with
        | Err _ =>
          unpack_replay read
          cases Result.ok_injective read
        | Ok _ =>
          unpack_replay read
          obtain ⟨⟨ref, _⟩, _, read⟩ := bind_eq_ok read
          cases ref with
          | Err _ =>
            unpack_replay read
            cases Result.ok_injective read
          | Ok _ =>
            unpack_replay read
            obtain ⟨term, _, read⟩ := bind_eq_ok read
            cases term with
            | Err _ =>
              unpack_replay read
              cases Result.ok_injective read
            | Ok _ =>
              unpack_replay read
              obtain ⟨_, _, read⟩ := bind_eq_ok read
              exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ read
  · cases Result.ok_injective read

private theorem group_eq_single {g : parse.artifact.decls.Group}
    (h : parse.artifact.decls.Group.Insts.CoreCmpPartialEqGroup.eq g .Single = ok true) :
    g = .Single := by
  have agrees := Result.ok_injective h
  cases g <;> simp [parse.artifact.decls.Group.read_discriminant] at agrees ⊢

open Lean.Parser.Tactic in
local macro "read_payload_field " h:ident " as " val:ident ", " atField:ident : tactic => `(tactic|
  (obtain ⟨⟨field, cursor⟩, $atField:ident, $h:ident⟩ := bind_eq_ok $h:ident
   cases field
   all_goals unpack_replay $h:ident
   all_goals try (solve | cases Result.ok_injective $h:ident)
   rename_i $val:ident))

open Lean.Parser.Tactic in
local macro "resolve_payload_field " h:ident " as " val:ident ", " atField:ident : tactic => `(tactic|
  (obtain ⟨field, $atField:ident, $h:ident⟩ := bind_eq_ok $h:ident
   cases field
   all_goals unpack_replay $h:ident
   all_goals try (solve | cases Result.ok_injective $h:ident)
   rename_i $val:ident))

private theorem payload_wire_tags :
    UInt8.ofNat ((0#8#uscalar : U8)).val = 0 ∧ UInt8.ofNat ((1#8#uscalar : U8)).val = 1 ∧
    UInt8.ofNat ((2#8#uscalar : U8)).val = 2 ∧ UInt8.ofNat ((3#8#uscalar : U8)).val = 3 ∧
    UInt8.ofNat ((4#8#uscalar : U8)).val = 4 ∧
    UInt8.ofNat ((5#8#uscalar : U8)).val = 5 ∧ UInt8.ofNat ((6#8#uscalar : U8)).val = 6 := by decide

private theorem quotient_kind_text
    (text : Str) (valid : (do
      let isType ← Str.Insts.CoreCmpPartialEqStr.eq text (toStr "type")
      if isType then ok true else
        let isCtor ← Str.Insts.CoreCmpPartialEqStr.eq text (toStr "ctor")
        if isCtor then ok true else
          let isLift ← Str.Insts.CoreCmpPartialEqStr.eq text (toStr "lift")
          if isLift then ok true else
            let isInd ← Str.Insts.CoreCmpPartialEqStr.eq text (toStr "ind")
            if isInd then ok true else ok false) = ok true) :
    text = toStr "type" ∨ text = toStr "ctor" ∨ text = toStr "lift" ∨ text = toStr "ind" := by
  simp only [Leap.Refinement.Models.str_partialEq_spec, bind_ok] at valid
  by_cases ty : text = toStr "type"
  · exact .inl ty
  by_cases ctor : text = toStr "ctor"
  · exact .inr (.inl ctor)
  by_cases liftName : text = toStr "lift"
  · exact .inr (.inr (.inl liftName))
  exact .inr (.inr (.inr (by simpa [ty, ctor, liftName] using valid)))

private theorem native_text {s : String} (h : s.toByteArray.size ≤ U32.max) :
    Leap.EndStatement.strToUTF8? (toStr s) = String.fromUTF8? s.toByteArray := by
  simp only [toStr, h, ↓reduceDIte]
  unfold Leap.EndStatement.strToUTF8? toStrOfLe
  congr 1
  apply ByteArray.ext
  apply Array.ext'
  simp only [Slice.from, Slice.val, Data.ListN.ListN.from_to_inverse, Array.toList_map, List.map_map]
  rw [Leap.Refinement.Terms.byteArray_toList_eq_data_toList]
  conv_rhs => rw [← List.map_id s.toByteArray.data.toList]
  apply List.map_congr_left
  intro b _
  change UInt8.ofNat b.toNat = b
  exact UInt8.ofNat_toNat

theorem quotient_wire_strings :
    Leap.EndStatement.strToUTF8? (toStr "type") = some "type" ∧
    Leap.EndStatement.strToUTF8? (toStr "ctor") = some "ctor" ∧
    Leap.EndStatement.strToUTF8? (toStr "lift") = some "lift" ∧
    Leap.EndStatement.strToUTF8? (toStr "ind") = some "ind" := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals rw [native_text (by rw [U32.max_eq]; decide +kernel)]
  all_goals decide +kernel

private theorem stringOfStr_eq_of_strToUTF8 {s : Str} {text : String}
    (h : Leap.EndStatement.strToUTF8? s = some text) :
    core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str s = ok text := by
  change StdModel.stringOfStr s = ok text
  unfold Leap.EndStatement.strToUTF8? at h
  have hba :
      ByteArray.mk (s.val.map fun b => UInt8.ofNat b.val).toArray =
      ByteArray.mk (s.val.toArray.map fun b => b.val.toUInt8) := by
    congr 1
    simp [Nat.toUInt8]
  simp only [StdModel.stringOfStr, hba, h]

private theorem cast_u32_to_usize_val (n : U32) : (UScalar.cast .Usize n).val = n.val := by
  scalar_tac

/-- Resolve a decoded wire row against the section's local tables and imported
dependency tables. -/
def WireRefResolves (rows : parse.artifact.arena.Rows) (imported : Slice parse.artifact.InstalledRows)
    (table : parse.artifact.arena.Table) (wire : WireRow) (key : U32) : Prop :=
  ∃ ref : parse.artifact.wire.Row,
    wire = wireRow ref ∧ parse.artifact.arena.resolve ref rows imported table = ok (.Ok key)

/-- A recursor rule's decoded constructor, field count and right-hand side match
the installed rule's resolved handles. -/
def PayloadRuleRead (rows : parse.artifact.arena.Rows) (imported : Slice parse.artifact.InstalledRows)
    (wire : RuleRec) (rule : env.Rule) : Prop :=
  WireRefResolves rows imported .Declarations wire.ctor rule.ctor ∧
  wire.fields = rule.nfields.val ∧
  WireRefResolves rows imported .Terms wire.rhs rule.rhs

/-- A definition hint decoded from the wire matches the installed `env.Hints`. -/
def PayloadHintRead : DefHint → env.Hints → Prop
  | .opaque, .Opaque => True
  | .abbrev, .Abbrev => True
  | .regular priority, .Regular stored => priority = stored.val
  | _, _ => False

/-- A quotient kind decoded from the wire matches the installed string tag. -/
def PayloadQuotKindRead : QuotKind → String → Prop
  | .type, s => s = "type"
  | .ctor, s => s = "ctor"
  | .lift, s => s = "lift"
  | .ind, s => s = "ind"

/-- Every constructor and operand of a decoded `KindRec` matches the installed `env.Kind`. -/
def PayloadKindRead (rows : parse.artifact.arena.Rows) (imported : Slice parse.artifact.InstalledRows) :
    KindRec → env.Kind → Prop
  | .axiom, .Axiom => True
  | .definition body hint, .Definition value hints =>
    WireRefResolves rows imported .Terms body value ∧ PayloadHintRead hint hints
  | .opaque, .Opaque => True
  | .inductive params indices ctors recursive reflexive nested all resultLevel indexLevel,
      .Inductive p i cs rec refl n a res idx =>
    params = p.val ∧ indices = i.val ∧ recursive = rec ∧ reflexive = refl ∧ nested = n.val ∧
    List.Forall₂ (WireRefResolves rows imported .Declarations) ctors cs.val ∧
    List.Forall₂ (WireRefResolves rows imported .Declarations) all a.val ∧
    WireRefResolves rows imported .Levels resultLevel res ∧
    WireRefResolves rows imported .Levels indexLevel idx
  | .ctor owner params fields, .Constructor induct p f =>
    WireRefResolves rows imported .Declarations owner induct ∧ params = p.val ∧ fields = f.val
  | .recursor params indices motives minors k owner rules, .Recursor p i m n rs hasK induct =>
    params = p.val ∧ indices = i.val ∧ motives = m.val ∧ minors = n.val ∧ k = hasK ∧
    WireRefResolves rows imported .Declarations owner induct ∧
    List.Forall₂ (PayloadRuleRead rows imported) rules rs.val
  | .quotient q, .Quot s => PayloadQuotKindRead q s
  | _, _ => False

/-- Every constructor and operand of a decoded `IdentityRec` matches the installed `env.Identity`. -/
def PayloadIdentityRead (rows : parse.artifact.arena.Rows) (imported : Slice parse.artifact.InstalledRows) :
    IdentityRec → Option (alloc.sync.Arc env.Identity) → Prop
  | .absent, none => True
  | .opaqueBody body, some id =>
    ∃ value, alloc.sync.Arc.deref id = .Body value false ∧ WireRefResolves rows imported .Terms body value
  | .theoremFingerprint fp, some id =>
    ∃ raw, alloc.sync.Arc.deref id = .Theorem raw ∧ fp = raw.val
  | .former params indices ctors all nested recursive reflexive unsafeFlag, some id =>
    ∃ p i cs a n rec refl u, alloc.sync.Arc.deref id = .Inductive p i cs a n rec refl u ∧
      params = p.val ∧ indices = i.val ∧ nested = n.val ∧ recursive = rec ∧
      reflexive = refl ∧ unsafeFlag = u ∧
      List.Forall₂ (WireRefResolves rows imported .Declarations) ctors cs.val ∧
      List.Forall₂ (WireRefResolves rows imported .Declarations) all a.val
  | .ctor parent params fields unsafeFlag, some id =>
    ∃ induct p f u, alloc.sync.Arc.deref id = .Constructor induct p f u ∧
      WireRefResolves rows imported .Declarations parent induct ∧
      params = p.val ∧ fields = f.val ∧ unsafeFlag = u
  | _, _ => False

/-- Every field of a decoded `PayloadRec` matches the corresponding field of the installed `env.Decl`,
with all row operands resolved against the section's local and imported tables. -/
def PayloadFieldsRead (rows : parse.artifact.arena.Rows) (imported : Slice parse.artifact.InstalledRows)
    (record : PayloadRec) (row : env.Decl) : Prop :=
  record.unsafeFlag = row.unsafe_ ∧
  record.partialFlag = row.«partial» ∧
  List.Forall₂ (WireRefResolves rows imported .Names) record.params row.params.val ∧
  WireRefResolves rows imported .Terms record.ty row.ty ∧
  PayloadKindRead rows imported record.kind row.kind ∧
  PayloadIdentityRead rows imported record.identity row.identity

private theorem forall2_wireRefResolves_of_payloadNames {block : parse.artifact.decls.BlockReader}
    {declarations : Bool} {operands : List (parse.artifact.wire.Row × U32)}
    (h : ∀ op ∈ operands, PayloadNameAt block declarations op.1 op.2) :
    List.Forall₂
      (WireRefResolves block.rows block.imported (if declarations then .Declarations else .Names))
      (operands.map (wireRow ∘ Prod.fst)) (operands.map Prod.snd) := by
  induction operands with
  | nil => exact .nil
  | cons op rest ih =>
    refine .cons ?_ (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
    have hop := h op (List.mem_cons_self ..)
    cases declarations
    · exact ⟨op.1, rfl, hop⟩
    · exact ⟨op.1, rfl, (block_decl_fields hop).1⟩

private theorem forall2_payloadRuleRead {block : parse.artifact.decls.BlockReader}
    {input : parse.Input} {records : List (RuleRec × env.Rule)}
    (h : ∀ r ∈ records, RuleReadAt block input r.1 r.2) :
    List.Forall₂ (PayloadRuleRead block.rows block.imported)
      (records.map Prod.fst) (records.map Prod.snd) := by
  induction records with
  | nil => exact .nil
  | cons r rest ih =>
    refine .cons ?_ (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
    obtain ⟨ctor, rhs, hCtor, hRhs, hFields, hDecl, hTerm⟩ := h r (List.mem_cons_self ..)
    exact ⟨⟨ctor, hCtor, (block_decl_fields hDecl).1⟩, hFields, ⟨rhs, hRhs, (block_term_fields hTerm).1⟩⟩

private theorem option_map_arc_identity {o : Option env.Identity}
    {mapped : Option (alloc.sync.Arc env.Identity)}
    (h : core.option.Option.map
      parse.artifact.decls.BlockReader.declaration.closure_1.Insts.CoreOpsFunctionFnOnceTupleIdentityArcIdentity
      o () = ok mapped) :
    mapped = o.map alloc.sync.Arc.new := by
  unfold core.option.Option.map at h
  cases o with
  | none => exact (Result.ok_injective h).symm
  | some x =>
    simp [parse.artifact.decls.BlockReader.declaration.closure_1.Insts.CoreOpsFunctionFnOnceTupleIdentityArcIdentity.call_once] at h
    exact h.symm

/-- The two flags, level-parameter vector and type reference at the start of
each accepted declaration payload. -/
def readPayloadHeader : Leap.EndStatement.ModuleWire.Field (Bool × Bool × List WireRow × WireRow) := do
  pure (← readFlag, ← readFlag, ← readVec 8 readRow, ← readRow)

/-- The three independently parsed payload segments form one declaration. -/
theorem read_payload_of_fields {before kindStart identityStart tail : WireBytes}
    {unsafeFlag partialFlag : Bool} {params : List WireRow} {ty : WireRow}
    {kind : KindRec} {identity : IdentityRec}
    (header : reads readPayloadHeader before (unsafeFlag, partialFlag, params, ty) kindStart)
    (kindAt : reads readKind kindStart kind identityStart)
    (identityAt : reads readIdentity identityStart identity tail) :
    reads readPayload before ⟨unsafeFlag, partialFlag, params, ty, kind, identity⟩ tail := by
  have splitPayload : readPayload = (do
      let (u, p, ps, t) ← readPayloadHeader
      let k ← readKind
      let i ← readIdentity
      pure ⟨u, p, ps, t, k, i⟩) := by
    simp [readPayload, readPayloadHeader, bind_assoc]
  simp only [reads] at header kindAt identityAt ⊢
  simp [splitPayload, Bind.bind, StateT.bind, Pure.pure, StateT.pure, header, kindAt, identityAt]

set_option maxHeartbeats 1400000 in
-- The decoder inverts the nested acceptance, kind and identity results.
theorem declaration_payload_header {block : parse.artifact.decls.BlockReader}
    {input : parse.Input} {reader tail : parse.artifact.wire.Reader}
    {group : parse.artifact.decls.Group} {index : Usize} {row : env.Decl}
    (call : block.declaration input reader group index = ok (.Ok row, tail)) :
    ∃ (unsafeFlag partialFlag : Bool) (params : alloc.vec.Vec U32)
      (operands : List (parse.artifact.wire.Row × U32)) (typeRef : parse.artifact.wire.Row)
      (kindStart kindBody : parse.artifact.wire.Reader) (kindTag : U8) (allowOwnBlock : Bool) (ty : U32),
      reads readPayloadHeader (remainingBytes reader)
        (unsafeFlag, partialFlag, operands.map (wireRow ∘ Prod.fst), wireRow typeRef)
        (remainingBytes kindStart) ∧
      kindStart.byte = ok (.Ok kindTag, kindBody) ∧
      (∀ op ∈ operands, PayloadNameAt block false op.1 op.2) ∧
      params.val = operands.map Prod.snd ∧
      block.term input typeRef allowOwnBlock = ok (.Ok ty) ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) block.rows.declarations index =
        ok row.name ∧ row.params = params ∧ row.ty = ty ∧ row.unsafe_ = unsafeFlag ∧
      row.«partial» = partialFlag ∧
      (row.«partial» = true → ∃ value hints, row.kind = .Definition value hints) ∧
      ∃ (identityStart : parse.artifact.wire.Reader) (kind : KindRec) (identity : IdentityRec),
        reads readKind (remainingBytes kindStart) kind (remainingBytes identityStart) ∧
        reads readIdentity (remainingBytes identityStart) identity (remainingBytes tail) ∧
        PayloadKindRead block.rows block.imported kind row.kind ∧
        PayloadIdentityRead block.rows block.imported identity row.identity := by
  unfold parse.artifact.decls.BlockReader.declaration at call
  obtain ⟨⟨flag, afterUnsafe⟩, unsafeAt, call⟩ := bind_eq_ok call
  cases flag with
  | Err err => cases Result.ok_injective call
  | Ok unsafeFlag =>
    unpack_replay call
    obtain ⟨⟨flag, afterPartial⟩, partialAt, call⟩ := bind_eq_ok call
    cases flag with
    | Err err => cases Result.ok_injective call
    | Ok partialFlag =>
      unpack_replay call
      obtain ⟨safety, safetyAt, call⟩ := bind_eq_ok call
      cases safety with
      | inr stopped =>
        cases Result.ok_injective call
        reject_replay safetyAt
      | inl namesStart =>
        have same : namesStart = afterPartial := by
          split at safetyAt
          · split at safetyAt
            · obtain ⟨_, _, safetyAt⟩ := bind_eq_ok safetyAt
              cases Result.ok_injective safetyAt
            · cases Result.ok_injective safetyAt
              rfl
          · cases Result.ok_injective safetyAt
            rfl
        subst namesStart
        unpack_replay call
        obtain ⟨⟨params, afterParams⟩, paramsAt, call⟩ := bind_eq_ok call
        cases params with
        | Err err => cases Result.ok_injective call
        | Ok params =>
          unpack_replay call
          obtain ⟨arity, _, call⟩ := bind_eq_ok call
          split at call
          · reject_replay call
          · obtain ⟨dup, _, call⟩ := bind_eq_ok call
            split at call
            · reject_replay call
            · obtain ⟨⟨typeRef, kindStart⟩, typeAt, call⟩ := bind_eq_ok call
              cases typeRef with
              | Err err => cases Result.ok_injective call
              | Ok typeRef =>
                unpack_replay call
                obtain ⟨⟨kindTag, kindBody⟩, kindAt, call⟩ := bind_eq_ok call
                cases kindTag with
                | Err err => cases Result.ok_injective call
                | Ok kindTag =>
                  unpack_replay call
                  obtain ⟨generated, _, call⟩ := bind_eq_ok call
                  split at call
                  · reject_replay call
                  · obtain ⟨_, _, call⟩ := bind_eq_ok call
                    obtain ⟨_, _, call⟩ := bind_eq_ok call
                    obtain ⟨allowOwnBlock, _, call⟩ := bind_eq_ok call
                    obtain ⟨ty, tyAt, call⟩ := bind_eq_ok call
                    cases ty with
                    | Err err => cases Result.ok_injective call
                    | Ok ty =>
                      obtain ⟨operands, paramsWire, paramReads, handles⟩ := read_payload_names paramsAt
                      have unsafeWire := reader_flag_fields unsafeAt
                      have partialWire := reader_flag_fields partialAt
                      have typeWire := readRow_of_raw (reader_row_fields typeAt)
                      simp only [reads] at unsafeWire partialWire paramsWire typeWire
                      refine ⟨unsafeFlag, partialFlag, params, operands, typeRef, kindStart, kindBody,
                        kindTag, allowOwnBlock, ty, ?_, kindAt, paramReads, handles, tyAt, ?_⟩
                      · simp [reads, readPayloadHeader, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
                          unsafeWire, partialWire, paramsWire, typeWire]
                      · unpack_replay call
                        obtain ⟨readKind, readKindAt, call⟩ := bind_eq_ok call
                        cases readKind with
                        | inr stopped =>
                          cases Result.ok_injective call
                          reject_replay readKindAt
                          all_goals
                            cases Result.ok_injective readKindAt
                            exact (declaration_loop_not_ok block row tail _ _ _ _ _ _ _ _ _ _ _
                            _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)).elim
                        | inl tagged =>
                          rcases tagged with ⟨identityStart, physicalKind⟩
                          have kindRead : ∃ rec, reads readKind (remainingBytes kindStart) rec
                              (remainingBytes identityStart) ∧
                              PayloadKindRead block.rows block.imported rec physicalKind := by
                            have tagWire := reader_byte_fields kindAt
                            simp only [reads] at tagWire
                            split at readKindAt
                            · cases Result.ok_injective readKindAt
                              exact ⟨.axiom, by simp [reads, readKind, Bind.bind, StateT.bind,
                                Pure.pure, StateT.pure, payload_wire_tags, tagWire], trivial⟩
                            · read_payload_field readKindAt as body, bodyAt
                              obtain ⟨permitted, _, readKindAt⟩ := bind_eq_ok readKindAt
                              resolve_payload_field readKindAt as value, valueAt
                              read_payload_field readKindAt as hint, hintAt
                              have bodyWire := readRow_of_raw (reader_row_fields bodyAt)
                              have hintWire := reader_byte_fields hintAt
                              have bodyResolved : WireRefResolves block.rows block.imported .Terms (wireRow body) value :=
                                ⟨body, rfl, (block_term_fields valueAt).1⟩
                              simp only [reads] at hintWire
                              split at readKindAt
                              · cases Result.ok_injective readKindAt
                                exact ⟨.definition (wireRow body) .opaque,
                                  by simp [reads, readKind, readHint, Bind.bind, StateT.bind, Pure.pure,
                                    StateT.pure, payload_wire_tags, tagWire, bodyWire, hintWire],
                                  ⟨bodyResolved, trivial⟩⟩
                              · cases Result.ok_injective readKindAt
                                exact ⟨.definition (wireRow body) .abbrev,
                                  by simp [reads, readKind, readHint, Bind.bind, StateT.bind, Pure.pure,
                                    StateT.pure, payload_wire_tags, tagWire, bodyWire, hintWire],
                                  ⟨bodyResolved, trivial⟩⟩
                              · read_payload_field readKindAt as priority, priorityAt
                                cases Result.ok_injective readKindAt
                                have priorityWire := reader_u32_fields priorityAt
                                simp only [reads] at priorityWire
                                exact ⟨.definition (wireRow body) (.regular priority.val),
                                  by simp [reads, readKind, readHint, Bind.bind, StateT.bind, Pure.pure,
                                    StateT.pure, payload_wire_tags, tagWire, bodyWire, hintWire, priorityWire],
                                  ⟨bodyResolved, rfl⟩⟩
                              · obtain ⟨_, _, readKindAt⟩ := bind_eq_ok readKindAt
                                cases Result.ok_injective readKindAt
                            · cases Result.ok_injective readKindAt
                              exact ⟨.opaque, by simp [reads, readKind, Bind.bind, StateT.bind,
                                Pure.pure, StateT.pure, payload_wire_tags, tagWire], trivial⟩
                            · read_payload_field readKindAt as params, paramsAt
                              read_payload_field readKindAt as indices, indicesAt
                              read_payload_field readKindAt as ctors, ctorsAt
                              read_payload_field readKindAt as recursive, recursiveAt
                              read_payload_field readKindAt as reflexive, reflexiveAt
                              read_payload_field readKindAt as nested, nestedAt
                              read_payload_field readKindAt as all, allAt
                              read_payload_field readKindAt as resultRef, resultAt
                              resolve_payload_field readKindAt as result, resultResolved
                              read_payload_field readKindAt as indexRef, indexAt
                              resolve_payload_field readKindAt as indexLevel, indexResolved
                              cases Result.ok_injective readKindAt
                              obtain ⟨ctorRefs, ctorWire, ctorReads, ctorVals⟩ := read_payload_names ctorsAt
                              obtain ⟨allRefs, allWire, allReads, allVals⟩ := read_payload_names allAt
                              have paramsWire := reader_u32_fields paramsAt
                              have indicesWire := reader_u32_fields indicesAt
                              have nestedWire := reader_u32_fields nestedAt
                              have recursiveWire := reader_flag_fields recursiveAt
                              have reflexiveWire := reader_flag_fields reflexiveAt
                              have resultWire := readRow_of_raw (reader_row_fields resultAt)
                              have indexWire := readRow_of_raw (reader_row_fields indexAt)
                              simp only [reads] at paramsWire indicesWire ctorWire recursiveWire reflexiveWire nestedWire allWire
                              refine ⟨.inductive params.val indices.val (ctorRefs.map (wireRow ∘ Prod.fst))
                                recursive reflexive nested.val (allRefs.map (wireRow ∘ Prod.fst))
                                (wireRow resultRef) (wireRow indexRef), ?_, ?_⟩
                              · simp [reads, readKind, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
                                  payload_wire_tags, tagWire, paramsWire, indicesWire, ctorWire, recursiveWire,
                                  reflexiveWire, nestedWire, allWire, resultWire, indexWire]
                              · refine ⟨(cast_u32_to_usize_val params).symm, (cast_u32_to_usize_val indices).symm,
                                  rfl, rfl, (cast_u32_to_usize_val nested).symm, ?_, ?_,
                                  ⟨resultRef, rfl, resultResolved⟩, ⟨indexRef, rfl, indexResolved⟩⟩
                                · rw [ctorVals]
                                  exact forall2_wireRefResolves_of_payloadNames ctorReads
                                · rw [allVals]
                                  exact forall2_wireRefResolves_of_payloadNames allReads
                            · read_payload_field readKindAt as owner, ownerAt
                              resolve_payload_field readKindAt as ownerKey, ownerResolved
                              read_payload_field readKindAt as params, paramsAt
                              read_payload_field readKindAt as fields, fieldsAt
                              cases Result.ok_injective readKindAt
                              have ownerWire := readRow_of_raw (reader_row_fields ownerAt)
                              have paramsWire := reader_u32_fields paramsAt
                              have fieldsWire := reader_u32_fields fieldsAt
                              simp only [reads] at paramsWire fieldsWire
                              refine ⟨.ctor (wireRow owner) params.val fields.val, ?_, ?_⟩
                              · simp [reads, readKind, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
                                  payload_wire_tags, tagWire, ownerWire, paramsWire, fieldsWire]
                              · exact ⟨⟨owner, rfl, (block_decl_fields ownerResolved).1⟩,
                                  (cast_u32_to_usize_val params).symm, (cast_u32_to_usize_val fields).symm⟩
                            · read_payload_field readKindAt as params, paramsAt
                              read_payload_field readKindAt as indices, indicesAt
                              read_payload_field readKindAt as motives, motivesAt
                              read_payload_field readKindAt as minors, minorsAt
                              read_payload_field readKindAt as k, kAt
                              read_payload_field readKindAt as owner, ownerAt
                              resolve_payload_field readKindAt as ownerKey, ownerResolved
                              read_payload_field readKindAt as count, countAt
                              obtain ⟨rules, rulesAt, readKindAt⟩ := bind_eq_ok readKindAt
                              cases rules with
                              | inl stopped => cases Result.ok_injective readKindAt
                              | inr completed =>
                                rcases completed with ⟨_, _, _, _, _, _, _, _⟩
                                cases Result.ok_injective readKindAt
                                obtain ⟨hnp, hni, hnm, hnn, hk, hind, records, len, ruleWire, ruleReads, ruleVals⟩ :=
                                  read_rule_payloads_header rulesAt
                                have counted := reader_count_fields (by decide : 0 < (20#usize).val) countAt
                                have paramsWire := reader_u32_fields paramsAt
                                have indicesWire := reader_u32_fields indicesAt
                                have motivesWire := reader_u32_fields motivesAt
                                have minorsWire := reader_u32_fields minorsAt
                                have kWire := reader_flag_fields kAt
                                have ownerWire := readRow_of_raw (reader_row_fields ownerAt)
                                simp only [reads] at paramsWire indicesWire motivesWire minorsWire kWire counted ruleWire
                                simp only [show (0#usize).val = 0 from rfl, Nat.sub_zero] at len
                                change readCount 20 _ = _ at counted
                                refine ⟨.recursor params.val indices.val motives.val minors.val k (wireRow owner)
                                  (records.map Prod.fst), ?_, ?_⟩
                                · simp [reads, readKind, readVec, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
                                    payload_wire_tags, tagWire, paramsWire, indicesWire, motivesWire, minorsWire,
                                    kWire, ownerWire, counted, ← len, ruleWire]
                                · refine ⟨by rw [hnp]; exact (cast_u32_to_usize_val params).symm,
                                    by rw [hni]; exact (cast_u32_to_usize_val indices).symm,
                                    by rw [hnm]; exact (cast_u32_to_usize_val motives).symm,
                                    by rw [hnn]; exact (cast_u32_to_usize_val minors).symm, hk.symm,
                                    ⟨owner, rfl, hind ▸ (block_decl_fields ownerResolved).1⟩, ?_⟩
                                  rw [ruleVals]
                                  simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append]
                                  exact forall2_payloadRuleRead ruleReads
                            · read_payload_field readKindAt as quotientKind, quotientAt
                              obtain ⟨isType, tested, readKindAt⟩ := bind_eq_ok readKindAt
                              obtain ⟨accepted, alternatives, readKindAt⟩ := bind_eq_ok readKindAt
                              simp only [Leap.Refinement.Models.str_partialEq_spec] at tested
                              rw [← Result.ok_injective tested] at alternatives
                              split at readKindAt
                              · have okKind : accepted = true := by assumption
                                rw [okKind] at alternatives
                                have shape := quotient_kind_text quotientKind (by
                                  simpa only [Leap.Refinement.Models.str_partialEq_spec, bind_ok] using alternatives)
                                obtain ⟨strVal, strAt, readKindAt⟩ := bind_eq_ok readKindAt
                                cases Result.ok_injective readKindAt
                                rcases shape with rfl | rfl | rfl | rfl
                                · obtain ⟨spelling, text, bytes⟩ := reader_text_fields quotientAt
                                  simp only [quotient_wire_strings, Option.some.injEq] at text
                                  subst spelling
                                  simp only [reads] at bytes
                                  have hStr : strVal = "type" := Result.ok_injective
                                    (strAt.symm.trans (stringOfStr_eq_of_strToUTF8 quotient_wire_strings.1))
                                  exact ⟨.quotient .type, by simp [reads, readKind, readQuotKind, Bind.bind,
                                    StateT.bind, Pure.pure, StateT.pure, payload_wire_tags, tagWire, bytes], hStr⟩
                                · obtain ⟨spelling, text, bytes⟩ := reader_text_fields quotientAt
                                  simp only [quotient_wire_strings, Option.some.injEq] at text
                                  subst spelling
                                  simp only [reads] at bytes
                                  have hStr : strVal = "ctor" := Result.ok_injective
                                    (strAt.symm.trans (stringOfStr_eq_of_strToUTF8 quotient_wire_strings.2.1))
                                  exact ⟨.quotient .ctor, by simp [reads, readKind, readQuotKind, Bind.bind,
                                    StateT.bind, Pure.pure, StateT.pure, payload_wire_tags, tagWire, bytes], hStr⟩
                                · obtain ⟨spelling, text, bytes⟩ := reader_text_fields quotientAt
                                  simp only [quotient_wire_strings, Option.some.injEq] at text
                                  subst spelling
                                  simp only [reads] at bytes
                                  have hStr : strVal = "lift" := Result.ok_injective
                                    (strAt.symm.trans (stringOfStr_eq_of_strToUTF8 quotient_wire_strings.2.2.1))
                                  exact ⟨.quotient .lift, by simp [reads, readKind, readQuotKind, Bind.bind,
                                    StateT.bind, Pure.pure, StateT.pure, payload_wire_tags, tagWire, bytes], hStr⟩
                                · obtain ⟨spelling, text, bytes⟩ := reader_text_fields quotientAt
                                  simp only [quotient_wire_strings, Option.some.injEq] at text
                                  subst spelling
                                  simp only [reads] at bytes
                                  have hStr : strVal = "ind" := Result.ok_injective
                                    (strAt.symm.trans (stringOfStr_eq_of_strToUTF8 quotient_wire_strings.2.2.2))
                                  exact ⟨.quotient .ind, by simp [reads, readKind, readQuotKind, Bind.bind,
                                    StateT.bind, Pure.pure, StateT.pure, payload_wire_tags, tagWire, bytes], hStr⟩
                              · obtain ⟨_, _, readKindAt⟩ := bind_eq_ok readKindAt
                                cases Result.ok_injective readKindAt
                            · obtain ⟨_, _, readKindAt⟩ := bind_eq_ok readKindAt
                              cases Result.ok_injective readKindAt
                          unpack_replay call
                          obtain ⟨⟨identityTag, identityBody⟩, tagAt, call⟩ := bind_eq_ok call
                          cases identityTag with
                          | Err err => cases Result.ok_injective call
                          | Ok identityTag =>
                            unpack_replay call
                            obtain ⟨readId, readIdAt, call⟩ := bind_eq_ok call
                            cases readId with
                            | inr stopped =>
                              cases Result.ok_injective call
                              reject_replay readIdAt
                            | inl found =>
                              rcases found with ⟨identityEnd, identity⟩
                              have identityRead : ∃ rec,
                                  reads readIdentity (remainingBytes identityStart) rec (remainingBytes identityEnd) ∧
                                  PayloadIdentityRead block.rows block.imported rec (identity.map alloc.sync.Arc.new) := by
                                have tagWire := reader_byte_fields tagAt
                                simp only [reads] at tagWire
                                split at readIdAt
                                · cases Result.ok_injective readIdAt
                                  exact ⟨.absent, by simp [reads, readIdentity, Bind.bind, StateT.bind,
                                    Pure.pure, StateT.pure, payload_wire_tags, tagWire], trivial⟩
                                · read_payload_field readIdAt as body, bodyAt
                                  resolve_payload_field readIdAt as term, termAt
                                  cases Result.ok_injective readIdAt
                                  have bodyWire := readRow_of_raw (reader_row_fields bodyAt)
                                  exact ⟨.opaqueBody (wireRow body), by simp [reads, readIdentity, Bind.bind,
                                    StateT.bind, Pure.pure, StateT.pure, payload_wire_tags, tagWire, bodyWire],
                                    ⟨term, rfl, ⟨body, rfl, (block_term_fields termAt).1⟩⟩⟩
                                · read_payload_field readIdAt as bytes, bytesAt
                                  obtain ⟨array, arrayAt, readIdAt⟩ := bind_eq_ok readIdAt
                                  obtain ⟨converted, convertedAt, readIdAt⟩ := bind_eq_ok readIdAt
                                  cases converted with
                                  | Err _ =>
                                    unpack_replay readIdAt
                                    obtain ⟨_, _, readIdAt⟩ := bind_eq_ok readIdAt
                                    cases Result.ok_injective readIdAt
                                  | Ok native =>
                                    unpack_replay readIdAt
                                    cases Result.ok_injective readIdAt
                                    have fingerprint := reader_bytes_fields bytesAt
                                    change takeBytes 16 (remainingBytes identityBody) =
                                      some (bytes.val.map (fun b => UInt8.ofNat b.val), remainingBytes identityEnd)
                                      at fingerprint
                                    have hArrayOk : array = .Ok native := by
                                      unfold core.result.Result.map_err at convertedAt
                                      cases array with
                                      | Ok v =>
                                        cases Result.ok_injective convertedAt
                                        rfl
                                      | Err e =>
                                        obtain ⟨_, _, hErr⟩ := bind_eq_ok convertedAt
                                        cases Result.ok_injective hErr
                                    subst hArrayOk
                                    have hNativeVal : native.val = bytes.val := by
                                      unfold core.array.TryFromArrayCopySlice.try_from at arrayAt
                                      split at arrayAt
                                      · cases core.result.Result.Ok.inj (Result.ok_injective arrayAt)
                                        exact Array.from_val _ _
                                      · cases Result.ok_injective arrayAt
                                    exact ⟨.theoremFingerprint (leValue (bytes.val.map fun b => UInt8.ofNat b.val)),
                                      by simp [reads, readIdentity, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
                                        payload_wire_tags, tagWire, fingerprint],
                                      ⟨core.num.U128.from_le_bytes native, rfl,
                                        by rw [u128_from_le_bytes_val, hNativeVal]⟩⟩
                                · read_payload_field readIdAt as params, paramsAt
                                  read_payload_field readIdAt as indices, indicesAt
                                  read_payload_field readIdAt as ctors, ctorsAt
                                  read_payload_field readIdAt as all, allAt
                                  read_payload_field readIdAt as nested, nestedAt
                                  read_payload_field readIdAt as recursive, recursiveAt
                                  read_payload_field readIdAt as reflexive, reflexiveAt
                                  read_payload_field readIdAt as unsafeFlag, unsafeAt
                                  cases Result.ok_injective readIdAt
                                  obtain ⟨ctorRefs, ctorWire, ctorReads, ctorVals⟩ := read_payload_names ctorsAt
                                  obtain ⟨allRefs, allWire, allReads, allVals⟩ := read_payload_names allAt
                                  have paramsWire := reader_u32_fields paramsAt
                                  have indicesWire := reader_u32_fields indicesAt
                                  have nestedWire := reader_u32_fields nestedAt
                                  have recursiveWire := reader_flag_fields recursiveAt
                                  have reflexiveWire := reader_flag_fields reflexiveAt
                                  have unsafeWire := reader_flag_fields unsafeAt
                                  simp only [reads] at ctorWire allWire paramsWire indicesWire nestedWire recursiveWire reflexiveWire unsafeWire
                                  refine ⟨.former params.val indices.val (ctorRefs.map (wireRow ∘ Prod.fst))
                                    (allRefs.map (wireRow ∘ Prod.fst)) nested.val recursive reflexive unsafeFlag, ?_, ?_⟩
                                  · simp [reads, readIdentity, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
                                      payload_wire_tags, tagWire, paramsWire, indicesWire, ctorWire, allWire, nestedWire,
                                      recursiveWire, reflexiveWire, unsafeWire]
                                  · refine ⟨_, _, _, _, _, _, _, _, rfl,
                                      (cast_u32_to_usize_val params).symm, (cast_u32_to_usize_val indices).symm,
                                      (cast_u32_to_usize_val nested).symm, rfl, rfl, rfl, ?_, ?_⟩
                                    · rw [ctorVals]
                                      exact forall2_wireRefResolves_of_payloadNames ctorReads
                                    · rw [allVals]
                                      exact forall2_wireRefResolves_of_payloadNames allReads
                                · read_payload_field readIdAt as parent, parentAt
                                  resolve_payload_field readIdAt as member, memberAt
                                  read_payload_field readIdAt as params, paramsAt
                                  read_payload_field readIdAt as fields, fieldsAt
                                  read_payload_field readIdAt as unsafeFlag, unsafeAt
                                  cases Result.ok_injective readIdAt
                                  have parentWire := readRow_of_raw (reader_row_fields parentAt)
                                  have paramsWire := reader_u32_fields paramsAt
                                  have fieldsWire := reader_u32_fields fieldsAt
                                  have unsafeWire := reader_flag_fields unsafeAt
                                  simp only [reads] at parentWire paramsWire fieldsWire unsafeWire
                                  refine ⟨.ctor (wireRow parent) params.val fields.val unsafeFlag, ?_, ?_⟩
                                  · simp [reads, readIdentity, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
                                      payload_wire_tags, tagWire, parentWire, paramsWire, fieldsWire, unsafeWire]
                                  · exact ⟨member, _, _, unsafeFlag, rfl,
                                      ⟨parent, rfl, (block_decl_fields memberAt).1⟩,
                                      (cast_u32_to_usize_val params).symm, (cast_u32_to_usize_val fields).symm, rfl⟩
                                · obtain ⟨_, _, readIdAt⟩ := bind_eq_ok readIdAt
                                  cases Result.ok_injective readIdAt
                              unpack_replay call
                              obtain ⟨_, _, call⟩ := bind_eq_ok call
                              obtain ⟨accepted, acceptedAt, call⟩ := bind_eq_ok call
                              cases accepted with
                              | inl _ => unpack_replay call; reject_replay call
                              | inr approved =>
                                rcases approved with ⟨storedKind, allowed⟩
                                have kindEq : storedKind = physicalKind := by
                                  cases physicalKind <;> unwind acceptedAt
                                  all_goals cases Result.ok_injective acceptedAt
                                  all_goals rfl
                                have definition (isPartial : partialFlag = true) (admitted : allowed = true) :
                                    ∃ value hints, storedKind = .Definition value hints := by
                                  subst partialFlag
                                  cases physicalKind <;>
                                    simp only [↓reduceIte, not_true_eq_false, decide_false] at acceptedAt <;>
                                    unwind acceptedAt
                                  all_goals cases Result.ok_injective acceptedAt
                                  all_goals first | exact ⟨_, _, rfl⟩ | contradiction
                                unpack_replay call
                                split at call
                                · have permitted : allowed = true := by assumption
                                  obtain ⟨_, _, call⟩ := bind_eq_ok call
                                  obtain ⟨_, _, call⟩ := bind_eq_ok call
                                  split at call
                                  · obtain ⟨key, keyAt, call⟩ := bind_eq_ok call
                                    obtain ⟨mappedId, mappedIdAt, call⟩ := bind_eq_ok call
                                    cases Result.ok_injective call
                                    obtain ⟨kind, kindWire, kindFields⟩ := kindRead
                                    obtain ⟨identityRec, identityWire, identityFields⟩ := identityRead
                                    have idEq := option_map_arc_identity mappedIdAt
                                    exact ⟨keyAt, rfl, rfl, rfl, rfl, fun isPartial => definition isPartial permitted,
                                      identityStart, kind, identityRec, kindWire, identityWire,
                                      kindEq ▸ kindFields, idEq ▸ identityFields⟩
                                  · reject_replay call
                                · reject_replay call

/-- The independent payload parser consumes the complete row accepted by
the artifact reader and matches every decoded field to the installed declaration. -/
theorem declaration_payload_decoded {block : parse.artifact.decls.BlockReader}
    {input : parse.Input} {reader tail : parse.artifact.wire.Reader}
    {group : parse.artifact.decls.Group} {index : Usize} {row : env.Decl}
    (call : block.declaration input reader group index = ok (.Ok row, tail)) :
    ∃ record : PayloadRec,
      reads readPayload (remainingBytes reader) record (remainingBytes tail) ∧
      PayloadFieldsRead block.rows block.imported record row := by
  obtain ⟨unsafeFlag, partialFlag, params, operands, typeRef, _, _, _, _, ty, header, _,
    paramReads, paramVals, tyAt, _, paramsEq, tyEq, unsafeAt, partialAt, _, _, kind, identity,
    kindRead, identityRead, kindFields, identityFields⟩ :=
    declaration_payload_header call
  refine ⟨⟨unsafeFlag, partialFlag, operands.map (wireRow ∘ Prod.fst), wireRow typeRef, kind, identity⟩,
    read_payload_of_fields header kindRead identityRead, unsafeAt.symm, partialAt.symm, ?_, ?_,
    kindFields, identityFields⟩
  · rw [paramsEq, paramVals]
    exact forall2_wireRefResolves_of_payloadNames paramReads
  · exact ⟨typeRef, rfl, tyEq ▸ (block_term_fields tyAt).1⟩

set_option maxHeartbeats 600000 in
-- The extracted declaration reader puts its early returns in nested result sums.
/-- The artifact reader returns a quotient declaration only in a single group, with both safety
flags clear and no identity. -/
theorem replayed_quotient_row_shape {block : parse.artifact.decls.BlockReader}
    {input : parse.Input} {reader tail : parse.artifact.wire.Reader}
    {group : parse.artifact.decls.Group} {index : Usize} {row : env.Decl} {tag : String}
    (read : block.declaration input reader group index = ok (.Ok row, tail))
    (kind : row.kind = .Quot tag) :
    group = .Single ∧ row.unsafe_ = false ∧ row.«partial» = false ∧ row.identity = none := by
  unfold parse.artifact.decls.BlockReader.declaration at read
  obtain ⟨⟨flag, _⟩, _, read⟩ := bind_eq_ok read
  cases flag with
  | Err err => cases Result.ok_injective read
  | Ok unsafeFlag =>
    unpack_replay read
    obtain ⟨⟨flag, _⟩, _, read⟩ := bind_eq_ok read
    cases flag with
    | Err err => cases Result.ok_injective read
    | Ok partialFlag =>
      unpack_replay read
      obtain ⟨safety, safetyAt, read⟩ := bind_eq_ok read
      cases safety with
      | inr stopped =>
        cases Result.ok_injective read
        reject_replay safetyAt
      | inl namesStart =>
        unpack_replay read
        obtain ⟨⟨params, _⟩, _, read⟩ := bind_eq_ok read
        cases params with
        | Err err => cases Result.ok_injective read
        | Ok params =>
          unpack_replay read
          obtain ⟨arity, _, read⟩ := bind_eq_ok read
          split at read
          · reject_replay read
          · obtain ⟨duplicate, _, read⟩ := bind_eq_ok read
            split at read
            · reject_replay read
            · obtain ⟨⟨ty, _⟩, _, read⟩ := bind_eq_ok read
              cases ty with
              | Err err => cases Result.ok_injective read
              | Ok ty =>
                unpack_replay read
                obtain ⟨⟨kindByte, _⟩, _, read⟩ := bind_eq_ok read
                cases kindByte with
                | Err err => cases Result.ok_injective read
                | Ok kindByte =>
                  unpack_replay read
                  obtain ⟨generated, _, read⟩ := bind_eq_ok read
                  split at read
                  · reject_replay read
                  · obtain ⟨_, _, read⟩ := bind_eq_ok read
                    obtain ⟨_, _, read⟩ := bind_eq_ok read
                    obtain ⟨_, _, read⟩ := bind_eq_ok read
                    obtain ⟨ty, _, read⟩ := bind_eq_ok read
                    cases ty with
                    | Err err => cases Result.ok_injective read
                    | Ok ty =>
                      unpack_replay read
                      obtain ⟨readKind, readKindAt, read⟩ := bind_eq_ok read
                      cases readKind with
                      | inr stopped =>
                        cases Result.ok_injective read
                        reject_replay readKindAt
                        all_goals
                          cases Result.ok_injective readKindAt
                          exact (declaration_loop_not_ok block row tail _ _ _ _ _ _ _ _ _ _ _
                            _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)).elim
                      | inl tagged =>
                        rcases tagged with ⟨_, physicalKind⟩
                        unpack_replay read
                        obtain ⟨⟨identityTag, _⟩, _, read⟩ := bind_eq_ok read
                        cases identityTag with
                        | Err err => cases Result.ok_injective read
                        | Ok identityTag =>
                          unpack_replay read
                          obtain ⟨readId, readIdAt, read⟩ := bind_eq_ok read
                          cases readId with
                          | inr stopped =>
                            cases Result.ok_injective read
                            reject_replay readIdAt
                          | inl found =>
                            rcases found with ⟨_, identity⟩
                            unpack_replay read
                            obtain ⟨idRef, idRefAt, read⟩ := bind_eq_ok read
                            obtain ⟨accepted, acceptedAt, read⟩ := bind_eq_ok read
                            cases accepted with
                            | inl _ => unpack_replay read; reject_replay read
                            | inr approved =>
                              rcases approved with ⟨storedKind, allowed⟩
                              unpack_replay read
                              split at read
                              · rename_i permitted
                                obtain ⟨_, _, read⟩ := bind_eq_ok read
                                obtain ⟨_, _, read⟩ := bind_eq_ok read
                                split at read
                                · obtain ⟨_, _, read⟩ := bind_eq_ok read
                                  obtain ⟨storedId, storedIdAt, read⟩ := bind_eq_ok read
                                  cases Result.ok_injective read
                                  dsimp only at kind ⊢
                                  rw [kind] at acceptedAt
                                  cases physicalKind
                                  all_goals try (dsimp! only at acceptedAt)
                                  all_goals try (solve | reject_replay acceptedAt)
                                  case Axiom =>
                                    clear readKindAt readIdAt
                                    cases idRef with
                                    | none =>
                                      unpack_replay acceptedAt
                                      obtain ⟨bootstrap, _, acceptedAt⟩ := bind_eq_ok acceptedAt
                                      cases bootstrap <;> cases unsafeFlag <;>
                                        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at acceptedAt
                                      all_goals try (solve | cases Result.ok_injective acceptedAt)
                                      all_goals
                                        unpack_replay acceptedAt
                                        obtain ⟨single, _, acceptedAt⟩ := bind_eq_ok acceptedAt
                                        cases single <;>
                                          simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at acceptedAt <;>
                                          cases Result.ok_injective acceptedAt
                                    | some i =>
                                      cases i <;> unpack_replay acceptedAt
                                      all_goals try (solve | cases Result.ok_injective acceptedAt)
                                      all_goals
                                        split at acceptedAt <;> unpack_replay acceptedAt
                                        all_goals try (solve | cases Result.ok_injective acceptedAt)
                                        obtain ⟨bootstrap, _, acceptedAt⟩ := bind_eq_ok acceptedAt
                                        cases bootstrap <;> cases unsafeFlag <;>
                                          simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at acceptedAt <;>
                                          cases Result.ok_injective acceptedAt
                                  case Quot text =>
                                    cases idRef with
                                    | some _ => cases Result.ok_injective acceptedAt
                                    | none =>
                                      unpack_replay acceptedAt
                                      obtain ⟨single, singleAt, acceptedAt⟩ := bind_eq_ok acceptedAt
                                      cases single <;> cases partialFlag <;> cases unsafeFlag <;>
                                        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, decide_true, decide_false,
                                          not_true_eq_false, not_false_eq_true] at acceptedAt <;>
                                        try (cases Result.ok_injective acceptedAt; contradiction)
                                      have singleGroup := group_eq_single singleAt
                                      have absent : identity = none := Result.ok_injective idRefAt
                                      subst identity
                                      have outputId : storedId = none := (Result.ok_injective storedIdAt).symm
                                      exact ⟨singleGroup, rfl, rfl, outputId⟩
                                · reject_replay read
                              · reject_replay read

theorem usize_wrapping_add_zero (n : Usize) : n.wrapping_add 0#usize = n := by
  apply UScalar.eq_of_val_eq
  rw [Usize.wrapping_add_val_eq]
  change (n.val + 0) % _ = n.val
  simpa only [Nat.add_zero] using Nat.mod_eq_of_lt n.hSize

private theorem wrapping_zero_add_one : (0#usize : Usize).wrapping_add 1#usize = 1#usize := by
  apply UScalar.eq_of_val_eq
  exact (Usize.wrapping_add_val_eq 0#usize 1#usize).trans (Nat.mod_eq_of_lt (1#usize : Usize).hSize)

private theorem singleton_insert {dir : parse.artifact.decls.Directory}
    {rows : alloc.vec.Vec env.Decl} {row : env.Decl} {before : parse.Input}
    {reader : parse.artifact.wire.Reader} {start : Usize}
    {out : (parse.Input × parse.artifact.wire.Reader) ⊕
      (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × parse.artifact.wire.Reader)}
    (onlyRow : rows.val = [row])
    (call : parse.artifact.decls.BlockReader.read_block_loop0_loop1 dir rows before reader start
      0#usize = ok out) :
    match out with
    | .inl (after, tail) =>
      tail = reader ∧ ∃ env' display,
        env.Environment.insert before.env row = ok (core.result.Result.Ok (), env') ∧
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) dir.display start = ok display ∧
        parse.views.Input.register_artifact_declaration { before with env := env' }
          row.name display = ok after
    | .inr (.Err _, _, _) => True
    | .inr (.Ok _, _, _) => False := by
  rw [parse.artifact.decls.BlockReader.read_block_loop0_loop1] at call
  obtain ⟨⟨found, remaining⟩, popped, call⟩ := bind_eq_ok call
  have poppedOnly : found = some row ∧ remaining.val = [] := by
    unfold alloc.vec.Vec.pop at popped
    simp only [onlyRow] at popped
    cases Result.ok_injective popped
    exact ⟨rfl, rfl⟩
  obtain ⟨rfl, empty⟩ := poppedOnly
  dsimp! only at call
  obtain ⟨⟨status, env'⟩, inserted, call⟩ := bind_eq_ok call
  cases status with
  | Err err => cases Result.ok_injective call; trivial
  | Ok _ =>
    dsimp! only at call
    obtain ⟨index, added, call⟩ := bind_eq_ok call
    obtain ⟨display, displayAt, call⟩ := bind_eq_ok call
    obtain ⟨registered, registeredAt, call⟩ := bind_eq_ok call
    obtain ⟨next, _, call⟩ := bind_eq_ok call
    rw [parse.artifact.decls.BlockReader.read_block_loop0_loop1] at call
    obtain ⟨⟨found, _⟩, popped, call⟩ := bind_eq_ok call
    have nothing : found = none := by
      unfold alloc.vec.Vec.pop at popped
      simp only [empty] at popped
      exact ((Prod.mk.inj (Result.ok_injective popped)).1).symm
    subst found
    cases Result.ok_injective call
    have indexAt : index = start := by
      simp only [lift, usize_wrapping_add_zero] at added
      exact (Result.ok_injective added).symm
    subst index
    exact ⟨rfl, env', display, inserted, displayAt, registeredAt⟩

set_option maxHeartbeats 600000 in
-- The single-member specialization eliminates the other generated group branches.
/-- Replay reads the member once, validates a quotient with the directory display slot
and inserts and registers that same row. -/
theorem single_block_calls {block : parse.artifact.decls.BlockReader} {before after : parse.Input}
    {reader tail : parse.artifact.wire.Reader} {start : Usize}
    (call : block.read_block before reader .Single 1#usize start = ok (.Ok (), after, tail)) :
    ∃ row checked count env' display,
      block.declaration before reader .Single start = ok (.Ok row, tail) ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) block.directory.display start = ok display ∧
      (∀ tag, row.kind = .Quot tag →
        row.unsafe_ = false ∧ row.«partial» = false ∧ row.identity = none ∧
        quotient.check_replayed before row display = ok (.Ok (), checked)) ∧
      env.Environment.insert checked.env row = ok (core.result.Result.Ok (), env') ∧
      parse.views.Input.register_artifact_declaration { checked with count, env := env' }
        row.name display = ok after := by
  unfold parse.artifact.decls.BlockReader.read_block at call
  rw [parse.artifact.decls.BlockReader.read_block_loop0] at call <;>
      try (intro impossible; cases impossible)
  have one : (0#usize : Usize) < 1#usize := by decide
  simp only [one, ↓reduceIte] at call
  obtain ⟨index, added, call⟩ := bind_eq_ok call
  have sameIndex : index = start := by
    simp only [lift, usize_wrapping_add_zero] at added
    exact (Result.ok_injective added).symm
  subst index
  obtain ⟨⟨status, payloadTail⟩, decoded, call⟩ := bind_eq_ok call
  cases status with
  | Err err => cases Result.ok_injective call
  | Ok row =>
    dsimp! only at call
    obtain ⟨rows, pushed, call⟩ := bind_eq_ok call
    obtain ⟨next, nextAt, call⟩ := bind_eq_ok call
    have nextOne : next = 1#usize := by
      have added := (Result.ok_injective nextAt).symm
      exact added.trans wrapping_zero_add_one
    subst next
    rw [parse.artifact.decls.BlockReader.read_block_loop0] at call <;>
      try (intro impossible; cases impossible)
    simp only [lt_irrefl, ↓reduceIte] at call
    simp [parse.artifact.decls.Group.Insts.CoreCmpPartialEqGroup.eq,
      parse.artifact.decls.Group.read_discriminant, lift, bind_ok] at call
    have singleRow : rows.val = [row] := by
      simp [alloc.vec.Vec.push, alloc.vec.Vec.new] at pushed
      split at pushed
      · cases Result.ok_injective pushed
        rfl
      · simp at pushed
    obtain ⟨first, firstAt, call⟩ := bind_eq_ok call
    have actual : first = row := by
      simp [alloc.vec.Vec.index_usize, singleRow] at firstAt
      exact firstAt.symm
    subst first
    obtain ⟨isQuot, tested, call⟩ := bind_eq_ok call
    obtain ⟨stage, checkedAt, call⟩ := bind_eq_ok call
    have ready : ∃ checked, stage = .inl (block.directory, checked) ∧
        ∀ tag, row.kind = .Quot tag → ∃ display,
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) block.directory.display start = ok display ∧
          quotient.check_replayed before row display = ok (.Ok (), checked) := by
      cases round : row.kind <;> rw [round] at tested <;> cases Result.ok_injective tested
      all_goals try (solve | exact ⟨before, (Result.ok_injective checkedAt).symm, by simp⟩)
      simp only [↓reduceIte, firstAt, bind_ok] at checkedAt
      obtain ⟨display, displayAt, checkedAt⟩ := bind_eq_ok checkedAt
      obtain ⟨⟨status, checked⟩, primitive, checkedAt⟩ := bind_eq_ok checkedAt
      cases status with
      | Ok _ =>
        exact ⟨checked, (Result.ok_injective checkedAt).symm, fun _ _ => ⟨display, displayAt, primitive⟩⟩
      | Err _ =>
        cases Result.ok_injective checkedAt
        simp only [bind_ok] at call
        cases Result.ok_injective call
    obtain ⟨checked, rfl, checkQuot⟩ := ready
    simp only [bind_ok] at call
    obtain ⟨status, _, call⟩ := bind_eq_ok call
    cases status with
    | Err _ =>
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
    | Ok count =>
      dsimp! only at call
      obtain ⟨inserted, installedAt, call⟩ := bind_eq_ok call
      have onlyRow :
          ((alloc.vec.Vec.deref_mut rows).2 (core.slice.Slice.reverse (alloc.vec.Vec.deref_mut rows).1)).val =
          [row] := by
        simp only [alloc.vec.Vec.deref_mut, alloc.vec.Vec.val, core.slice.Slice.reverse,
          Slice.from_val]
        simpa [alloc.vec.Vec.val] using singleRow
      have installed := singleton_insert onlyRow installedAt
      cases inserted with
      | inr stopped =>
        cases Result.ok_injective call
        exact installed.elim
      | inl success =>
        rcases success with ⟨out, rest⟩
        cases Result.ok_injective call
        obtain ⟨rfl, env', display, inserted, displayAt, registered⟩ := installed
        refine ⟨row, checked, count, env', display, decoded, displayAt, ?_, inserted, registered⟩
        intro tag tagged
        obtain ⟨other, otherAt, checked⟩ := checkQuot tag tagged
        rw [displayAt] at otherAt
        cases Result.ok_injective otherAt
        obtain ⟨_, safe, total, noIdentity⟩ := replayed_quotient_row_shape decoded tagged
        exact ⟨safe, total, noIdentity, checked⟩

end Layered.Check.ModuleCodec
