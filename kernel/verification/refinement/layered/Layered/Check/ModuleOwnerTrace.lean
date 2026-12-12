import Layered.Terms.MetaExact
import Layered.Check.ModuleRegistration
import Layered.Check.ModuleNameFrame

/-! # Declaration ownership at native registration -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (hashMap_insert_spec hashMap_get_spec eqSpec_u32 vec_push_val)

namespace Layered.Check.ModuleCodec

/-- The append-only body of owner registration updates one key and leaves the
mapped backing and other lookups fixed. -/
theorem owner_entry_insert {before after : storage.packed.OwnerMap}
    {key : U32} {value : U32 × U32}
    (call : storage.packed.OwnerMap.insert before key value = Result.ok after) :
    ∀ n, storage.packed.OwnerMap.lookup_entry after n =
      if n = key then Result.ok (some value) else storage.packed.OwnerMap.lookup_entry before n := by
  unfold storage.packed.OwnerMap.insert at call
  have update : ∃ old,
      std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher before.local key value = Result.ok (old, after.local) ∧
      after.base = before.base := by
    obtain ⟨route, routed, call⟩ := bind_eq_ok call
    cases route with
    | inr out =>
      cases Result.ok_injective call
      split at routed
      · dsimp only at routed
        split at routed
        · obtain ⟨⟨old, entries⟩, inserted, routed⟩ := bind_eq_ok routed
          cases Result.ok_injective routed
          exact ⟨old, inserted, rfl⟩
        · cases Result.ok_injective routed
      · cases Result.ok_injective routed
    | inl _ =>
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨⟨old, entries⟩, inserted, call⟩ := bind_eq_ok call
      split at call
      · cases Result.ok_injective call
        exact ⟨old, inserted, rfl⟩
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact ⟨old, inserted, rfl⟩
  obtain ⟨old, inserted, backing⟩ := update
  obtain ⟨_, selected, other⟩ := hashMap_insert_spec _ _ _ eqSpec_u32 _ _ _ _ old inserted
  intro n
  have lookup (om : storage.packed.OwnerMap) :
      std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
        (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 om.local n =
      Result.ok (om.local.contents.lookup n) :=
    hashMap_get_spec _ _ _ eqSpec_u32 om.local n
  unfold storage.packed.OwnerMap.lookup_entry
  rw [lookup after, lookup before]
  by_cases same : n = key
  · subst n
    simp only [selected, bind_ok, eq_self, ↓reduceIte]
  · simp only [other n same, backing, same, ↓reduceIte]

private theorem owner_lookup_frame {before after : storage.packed.OwnerMap}
    (localAt : after.local = before.local) (baseAt : after.base = before.base) (key : U32) :
    storage.packed.OwnerMap.lookup_entry after key = storage.packed.OwnerMap.lookup_entry before key := by
  unfold storage.packed.OwnerMap.lookup_entry
  rw [localAt, baseAt]

theorem owner_begin_lookup {before after : storage.packed.OwnerMap}
    (call : before.begin = Result.ok after) (key : U32) :
    storage.packed.OwnerMap.lookup_entry after key = storage.packed.OwnerMap.lookup_entry before key := by
  unfold storage.packed.OwnerMap.begin at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact owner_lookup_frame rfl rfl key

theorem owner_commit_lookup {before after : storage.packed.OwnerMap}
    (call : before.commit = Result.ok after) (key : U32) :
    storage.packed.OwnerMap.lookup_entry after key = storage.packed.OwnerMap.lookup_entry before key := by
  unfold storage.packed.OwnerMap.commit at call
  split at call
  · exact (vis_not_ok call).elim
  · iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
    split at call <;> cases Result.ok_injective call <;> exact owner_lookup_frame rfl rfl key

/-- At an active artifact view, registering the actual declaration writes the
current ordinal and consumes its current row index. -/
theorem register_view_owner {before after : parse.views.ModuleViews} {environment : env.Environment}
    {n display current : U32}
    {identity : alloc.sync.Arc Str} {flag : Bool} (active : before.current = some current)
    (native : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord before.identities
      (UScalar.cast .Usize current) = Result.ok (some identity))
    (call : before.register n display environment = Result.ok (flag, after)) :
    after.current = before.current ∧ after.identities = before.identities ∧
    after.next_row.val = before.next_row.val + 1 ∧
    after.installed_blocks = before.installed_blocks ∧
    ∀ key, storage.packed.OwnerMap.lookup_entry after.owners key =
      if key = n then Result.ok (some (current, before.next_row))
      else storage.packed.OwnerMap.lookup_entry before.owners key := by
  have registered := call
  unfold parse.views.ModuleViews.register at registered
  simp only [active, lift, bind_ok, native, core.option.Option.is_some, Option.isSome, ↓reduceIte] at registered
  obtain ⟨checked, guarded, registered⟩ := bind_eq_ok registered
  cases checked
  have available := Layered.Terms.massert_ok guarded
  have room : before.next_row.val < U32.max := by
    refine Nat.lt_of_le_of_ne (by scalar_tac) (fun full => ?_)
    have maxValue : storage.packed.NO_DECLARATION_ROW.val = U32.max := by
      simp [storage.packed.NO_DECLARATION_ROW, core.num.U32.MAX, U32.max, U32.numBits, U32.rMax]
    have sentinel : before.next_row = storage.packed.NO_DECLARATION_ROW :=
      UScalar.eq_of_val_eq (full.trans maxValue.symm)
    simp [sentinel] at available
  have succ : (before.next_row.wrapping_add 1#u32).val = before.next_row.val + 1 := by
    rw [U32.wrapping_add_val_eq]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  obtain ⟨om, inserted, registered⟩ := bind_eq_ok registered
  have owner := owner_entry_insert inserted
  split at registered
  · obtain ⟨found, _, registered⟩ := bind_eq_ok registered
    cases found with
    | none =>
      cases Result.ok_injective registered
      exact ⟨active.symm, rfl, succ, rfl, owner⟩
    | some copies =>
      obtain ⟨_, _, registered⟩ := bind_eq_ok registered
      obtain ⟨_, _, registered⟩ := bind_eq_ok registered
      split at registered
      · cases Result.ok_injective registered
        exact ⟨active.symm, rfl, succ, rfl, owner⟩
      · iterate 2 obtain ⟨_, _, registered⟩ := bind_eq_ok registered
        cases Result.ok_injective registered
        exact ⟨active.symm, rfl, succ, rfl, owner⟩
  · iterate 7 obtain ⟨_, _, registered⟩ := bind_eq_ok registered
    split at registered
    · iterate 2 obtain ⟨_, _, registered⟩ := bind_eq_ok registered
      cases Result.ok_injective registered
      exact ⟨active.symm, rfl, succ, rfl, owner⟩
    · cases Result.ok_injective registered
      exact ⟨active.symm, rfl, succ, rfl, owner⟩

/-- The order of actual registrations, including the display supplied
to the owner map at each call. -/
inductive OwnerRegistrations : List U32 → parse.views.ModuleViews → parse.views.ModuleViews → Prop where
  | nil {views} : OwnerRegistrations ([] : List _) views views
  | cons {key display rest before middle after environment flag}
      (write : before.register key display environment = Result.ok (flag, middle))
      (remaining : OwnerRegistrations rest middle after) :
      OwnerRegistrations (key :: rest) before after

theorem OwnerRegistrations.artifact_cons {before middle : parse.Input} {after : parse.views.ModuleViews}
    {key display : U32} {rest : List U32}
    (write : parse.views.Input.register_artifact_declaration before key display = Result.ok middle)
    (remaining : OwnerRegistrations rest middle.views after) :
    OwnerRegistrations (key :: rest) before.views after := by
  unfold parse.views.Input.register_artifact_declaration at write
  obtain ⟨⟨flag, views⟩, registered, write⟩ := bind_eq_ok write
  try simp only [Aeneas.Std.uncurry_apply_pair] at write
  have hviews : middle.views = views := by
    split at write
    · rw [(refresh_context_progress write).1]
    · cases Result.ok_injective write; rfl
  rw [hviews] at remaining
  exact .cons registered remaining

theorem OwnerRegistrations.append {left right : List U32} {before middle after : parse.views.ModuleViews}
    (first : OwnerRegistrations left before middle) (rest : OwnerRegistrations right middle after) :
    OwnerRegistrations (left ++ right) before after := by
  induction first with
  | nil => exact rest
  | cons write _ ih => exact .cons write (ih rest)

/-- The state used to associate a public module ID with its internal ordinal. -/
abbrev moduleIdentityFields (views : parse.views.ModuleViews) :=
  (views.closures, views.modules, views.native_modules, views.native_indices)

theorem register_view_fields {views after : parse.views.ModuleViews}
    {key display : U32} {environment : env.Environment} {flag : Bool}
    (call : views.register key display environment = Result.ok (flag, after)) :
    moduleViewFields after = moduleViewFields views ∧
      moduleIdentityFields after = moduleIdentityFields views := by
  unfold parse.views.ModuleViews.register at call
  unwind call
  all_goals cases Result.ok_injective call; exact ⟨rfl, rfl⟩

theorem OwnerRegistrations.viewFields {keys : List U32} {before after : parse.views.ModuleViews}
    (trace : OwnerRegistrations keys before after) :
    moduleViewFields after = moduleViewFields before ∧
      moduleIdentityFields after = moduleIdentityFields before := by
  induction trace with
  | nil => exact ⟨rfl, rfl⟩
  | cons write _ ih =>
    obtain ⟨views, identities⟩ := register_view_fields write
    exact ⟨ih.1.trans views, ih.2.trans identities⟩

theorem OwnerRegistrations.moduleIdentity {keys : List U32} {before after : parse.views.ModuleViews}
    (trace : OwnerRegistrations keys before after) :
    moduleIdentityFields after = moduleIdentityFields before := trace.viewFields.2

/-- Registration inside a native view assigns consecutive row indices.
Every key outside the registered vector keeps its previous owner. -/
theorem OwnerRegistrations.native_rows {keys : List U32} {before after : parse.views.ModuleViews}
    (trace : OwnerRegistrations keys before after) (distinct : keys.Nodup)
    {current : U32} {identity : alloc.sync.Arc Str} (active : before.current = some current)
    (native : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord before.identities
      (UScalar.cast .Usize current) = Result.ok (some identity)) :
    after.current = before.current ∧ after.identities = before.identities ∧
    after.next_row.val = before.next_row.val + keys.length ∧ after.installed_blocks = before.installed_blocks ∧
    (∀ i key, keys[i]? = some key →
      ∃ slot : U32, storage.packed.OwnerMap.lookup_entry after.owners key = Result.ok (some (current, slot)) ∧
        slot.val = before.next_row.val + i ∧ slot.val < U32.max) ∧
    (∀ key ∉ keys, storage.packed.OwnerMap.lookup_entry after.owners key =
      storage.packed.OwnerMap.lookup_entry before.owners key) := by
  induction trace with
  | nil =>
    refine ⟨rfl, rfl, by simp, rfl, ?_, fun _ _ => rfl⟩
    intro i key found
    simp at found
  | @cons key display rest before middle after environment flag write _ ih =>
    obtain ⟨notRepeated, distinct⟩ := List.nodup_cons.mp distinct
    obtain ⟨currentAt, identityAt, advance, pending, owns⟩ := register_view_owner active native write
    obtain ⟨outCurrent, outIdentity, outIndex, outPending, outOwner, outside⟩ :=
      ih distinct (currentAt.trans active) (identityAt.symm ▸ native)
    refine ⟨outCurrent.trans currentAt, outIdentity.trans identityAt, ?_, outPending.trans pending, ?_, ?_⟩
    · simp only [outIndex, advance, List.length_cons]
      omega
    · intro i n found
      cases i with
      | zero =>
        have same : n = key := by simpa using found.symm
        subst n
        refine ⟨before.next_row, ?_, by simp, ?_⟩
        · rw [outside key notRepeated, owns]
          simp only [eq_self, ↓reduceIte]
        · have bound : middle.next_row.val ≤ U32.max := by scalar_tac
          omega
      | succ i =>
        obtain ⟨slot, reads, index, bound⟩ := outOwner i n (by simpa using found)
        refine ⟨slot, reads, ?_, bound⟩
        simp only [index, advance]
        omega
    · intro n outsideAll
      have absent : n ∉ rest := fun h => outsideAll (List.mem_cons_of_mem _ h)
      have different : n ≠ key := by
        intro same
        subst n
        exact outsideAll List.mem_cons_self
      rw [outside n absent, owns, ite_eq_right different]

/-- Reading a display before native registration changes the name arena,
and the owner update uses the same view that entered that read. -/
theorem owner_registrations_of_block {keys : List U32} {before after : parse.Input}
    (trace : RegisterBlockRows keys before after) : OwnerRegistrations keys before.views after.views := by
  induction trace with
  | nil => exact .nil
  | @cons key display rest input named changed views after displayed written _ ih =>
    rw [(display_name_frame displayed).2.1] at written
    exact .cons written ih

private theorem PrimaryRecursorNames.views {parents keys : List U32} {before after : parse.Input}
    (trace : Layered.Check.PrimaryRecursorNames parents before keys after) : after.views = before.views := by
  induction trace with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem AuxiliaryRecursorNames.views {parent : U32} {start : Nat} {keys : List U32}
    {before after : parse.Input}
    (trace : Layered.Check.AuxiliaryRecursorNames parent start before keys after) : after.views = before.views := by
  induction trace with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => exact ih

private abbrev RegistrationFrame (before after : parse.Input) :=
  Layered.Check.DeclsKept before.env after.env ∧
    DecoderNameSteps before.env after.env ∧ after.t = before.t

private theorem RegistrationFrame.trans {a b c : parse.Input}
    (first : RegistrationFrame a b) (second : RegistrationFrame b c) : RegistrationFrame a c :=
  ⟨first.1.trans second.1, first.2.1.trans second.2.1, second.2.2.trans first.2.2⟩

private theorem registration_str_name {before : parse.Input} {after : env.Environment}
    {parent key : U32} {text : Str}
    (call : before.env.str_name parent text = Result.ok (key, after))
    (decoded : ∃ spelling, Leap.EndStatement.strToUTF8? text = some spelling) :
    RegistrationFrame before { before with env := after } :=
  ⟨str_name_decl_frame call, .str (.refl _) (.decoded decoded.choose_spec) call, rfl⟩

private theorem registration_text {s : String} {text : Str}
    (read : StdModel.strOfString s = Result.ok text) : Leap.EndStatement.strToUTF8? text = some s := by
  unfold StdModel.strOfString at read
  dsimp only at read
  split at read
  · cases Result.ok_injective read
    unfold Leap.EndStatement.strToUTF8?
    have bytes : ByteArray.mk ((Slice.from _ (by assumption) : Slice U8).val.toArray.map
        (fun b => b.val.toUInt8)) = s.toByteArray := by
      apply ByteArray.ext
      apply Array.ext'
      simp only [Slice.from_val, Array.toList_map, List.toList_toArray, List.map_map]
      rw [Leap.Refinement.Terms.byteArray_toList_eq_data_toList]
      simp [Function.comp_def]
    rw [bytes]
    simp [String.fromUTF8?, s.isValidUTF8]
  · exact (vis_not_ok read).elim

private theorem PrimaryRecursorNames.registrationFrame {parents keys : List U32} {before after : parse.Input}
    (trace : Layered.Check.PrimaryRecursorNames parents before keys after) : RegistrationFrame before after := by
  induction trace with
  | nil => exact ⟨.refl _, .refl _, rfl⟩
  | cons allocated _ ih =>
    exact (registration_str_name allocated ⟨"rec", registration_text (Layered.Check.strOfString_toStr (by rw [U32.max_eq]; decide +kernel))⟩).trans ih

private theorem AuxiliaryRecursorNames.registrationFrame {parent : U32} {start : Nat}
    {keys : List U32} {before after : parse.Input}
    (trace : Layered.Check.AuxiliaryRecursorNames parent start before keys after) :
    RegistrationFrame before after := by
  induction trace with
  | nil => exact ⟨.refl _, .refl _, rfl⟩
  | cons _ _ _ deref allocated _ ih =>
    exact (registration_str_name allocated ⟨_, registration_text deref⟩).trans ih

private theorem RegisterBlockRows.registrationFrame {keys : List U32} {before after : parse.Input}
    (trace : RegisterBlockRows keys before after) : RegistrationFrame before after := by
  induction trace with
  | nil => exact ⟨.refl _, .refl _, rfl⟩
  | cons displayed _ _ ih =>
    obtain ⟨frame, _, terms⟩ := display_name_frame displayed
    exact ⟨frame.1.trans ih.1, frame.2.2.2.2.trans ih.2.1, ih.2.2.trans terms⟩

/-- The writing vector is exactly the vector registered in the active native view. -/
theorem register_installed_native {before after : parse.Input} {names types : Slice U32}
    {current : U32} {identity : alloc.sync.Arc Str} (active : before.views.current = some current)
    (native : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord before.views.identities
      (UScalar.cast .Usize current) = Result.ok (some identity))
    (call : parse.views.Input.register_installed before names types = Result.ok after) :
    ∃ (installed : alloc.vec.Vec U32) (registered : parse.views.ModuleViews),
      OwnerRegistrations installed.val before.views registered ∧
      after.views = { registered with installed_blocks := after.views.installed_blocks } ∧
      after.views.installed_blocks.val = registered.installed_blocks.val ++ [installed] ∧
      Layered.Check.DeclsKept before.env after.env ∧
      DecoderNameSteps before.env after.env ∧ after.t = before.t ∧
      (types.val = [] → installed.val = names.val) := by
  unfold parse.views.Input.register_installed at call
  obtain ⟨initial, copied, call⟩ := bind_eq_ok call
  obtain ⟨⟨primary, primaryKeys, endIdx⟩, primaries, call⟩ := bind_eq_ok call
  obtain ⟨first, firstAt, call⟩ := bind_eq_ok call
  obtain ⟨⟨prepared, installed⟩, auxiliaries, call⟩ := bind_eq_ok call
  obtain ⟨⟨registered, changed⟩, rows, call⟩ := bind_eq_ok call
  try simp only [Aeneas.Std.uncurry_apply_pair] at call
  obtain ⟨self4, refreshed, call⟩ := bind_eq_ok call
  have hs4 : self4.views = registered.views ∧ self4.env = registered.env ∧ self4.t = registered.t := by
    split at refreshed
    · rw [(refresh_context_progress refreshed).1]; exact ⟨rfl, rfl, rfl⟩
    · cases Result.ok_injective refreshed; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨generated, primaryVector, _, primaryTrace⟩ :=
    Layered.Check.register_primary_recursors _ _ _ _ _ _ _ primaries
  have nonInductive (noTypes : types.val = []) : installed.val = names.val := by
    have noFirst : core.slice.Slice.first types = Result.ok none := by
      unfold core.slice.Slice.first
      simp only [noTypes]
      rfl
    have noFirstAt := Result.ok_injective (firstAt.symm.trans noFirst)
    rw [noFirstAt] at auxiliaries
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective auxiliaries)
    have noGenerated : generated = [] := by
      rw [noTypes, List.drop_nil] at primaryTrace
      cases primaryTrace
      rfl
    have cloneSpec := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 names (fun _ _ => rfl)
    rw [copied, WP.spec_ok] at cloneSpec
    simpa only [primaryVector, noGenerated, List.append_nil] using! congrArg Slice.val cloneSpec.symm
  have preparedAt : prepared.views = before.views ∧ RegistrationFrame before prepared := by
    split at auxiliaries
    · cases Result.ok_injective auxiliaries
      exact ⟨PrimaryRecursorNames.views primaryTrace, PrimaryRecursorNames.registrationFrame primaryTrace⟩
    · rename_i first
      obtain ⟨found, _, auxiliaries⟩ := bind_eq_ok auxiliaries
      cases found with
      | Err _ => exact (vis_not_ok (show Result.fail .panic = _ from auxiliaries)).elim
      | Ok row =>
        cases kind : row.kind <;> simp only [kind] at auxiliaries <;> try exact (vis_not_ok auxiliaries).elim
        case Inductive =>
          obtain ⟨_, _, _, auxTrace⟩ := Layered.Check.register_auxiliary_recursors _ _ _ _ _ _ _ _ _ auxiliaries
          exact ⟨(AuxiliaryRecursorNames.views auxTrace).trans (PrimaryRecursorNames.views primaryTrace),
            (PrimaryRecursorNames.registrationFrame primaryTrace).trans
              (AuxiliaryRecursorNames.registrationFrame auxTrace)⟩
  have writes := Layered.Check.register_installed_rows installed _ _ _ _ _ rows
  have trace := owner_registrations_of_block writes
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero, preparedAt.1] at trace
  have physical := preparedAt.2.trans (RegisterBlockRows.registrationFrame writes)
  have nativeAt : ∀ {keys : List U32} {a b : parse.views.ModuleViews}, OwnerRegistrations keys a b →
      a.current = some current →
      storage.Base.Insts.CoreOpsIndexIndexUsizeT.index core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord a.identities
        (UScalar.cast .Usize current) = Result.ok (some identity) →
      b.current = some current ∧ storage.Base.Insts.CoreOpsIndexIndexUsizeT.index core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord b.identities
        (UScalar.cast .Usize current) = Result.ok (some identity) := by
    intro keys a b trace
    induction trace with
    | nil => exact fun hc hi => ⟨hc, hi⟩
    | cons write _ ih =>
      intro hc hi
      obtain ⟨hst, hid, _, _, _⟩ := register_view_owner hc hi write
      exact ih (hst.trans hc) (hid.symm ▸ hi)
  obtain ⟨reported, test, call⟩ := bind_eq_ok call
  obtain ⟨regActive, regNative⟩ := nativeAt trace active native
  have taker : reported = true := by
    rw [hs4.1] at test
    simp only [regActive, core.option.Option.is_some_and, lift, bind_ok,
      parse.views.Input.register_installed.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once,
      regNative, core.option.Option.is_some, Option.isSome] at test
    exact (Result.ok_injective test).symm
  subst reported
  simp only [↓reduceIte] at call
  obtain ⟨blocks, appended, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  refine ⟨installed, registered.views, trace, by rw [hs4.1], (vec_push_val appended).trans (by rw [hs4.1]), ?_, ?_, ?_,
    nonInductive⟩
  · show Layered.Check.DeclsKept before.env self4.env
    rw [hs4.2.1]; exact physical.1
  · show DecoderNameSteps before.env self4.env
    rw [hs4.2.1]; exact physical.2.1
  · show self4.t = before.t
    rw [hs4.2.2]; exact physical.2.2

/-- The active writer's flattened block vector determines its numbered rows. -/
def PendingOwnerRows (views : parse.views.ModuleViews) : Prop :=
  let keys := views.installed_blocks.val.flatMap (·.val)
  views.next_row.val = keys.length ∧
  ∀ ordinal, views.current = some ordinal → ∀ i key, keys[i]? = some key →
    ∃ slot : U32, storage.packed.OwnerMap.lookup_entry views.owners key = Result.ok (some (ordinal, slot)) ∧
      slot.val = i ∧ slot.val < U32.max

theorem PendingOwnerRows.empty {views : parse.views.ModuleViews} (zero : views.next_row.val = 0)
    (blocks : views.installed_blocks.val = []) : PendingOwnerRows views := by
  simp [PendingOwnerRows, zero, blocks]

/-- Appending a typed block keeps all prior numbered rows and increases the
counter by the length of the actual appended vector. -/
theorem PendingOwnerRows.append_installed {before after : parse.views.ModuleViews}
    {installed : alloc.vec.Vec U32} {registered : parse.views.ModuleViews}
    (prior : PendingOwnerRows before) (trace : OwnerRegistrations installed.val before registered)
    (output : after = { registered with installed_blocks := after.installed_blocks })
    (vector : after.installed_blocks.val = registered.installed_blocks.val ++ [installed])
    {ordinal : U32} {identity : alloc.sync.Arc Str} (active : before.current = some ordinal)
    (native : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord before.identities
      (UScalar.cast .Usize ordinal) = Result.ok (some identity))
    (distinct : installed.val.Nodup)
    (fresh : ∀ key ∈ before.installed_blocks.val.flatMap (·.val), key ∉ installed.val) : PendingOwnerRows after := by
  obtain ⟨current, _, count, unchanged, assigned, untouched⟩ := trace.native_rows distinct active native
  let keys := before.installed_blocks.val.flatMap (·.val)
  have content : after.installed_blocks.val.flatMap (·.val) = keys ++ installed.val := by
    simp [vector, unchanged, keys]
  have nextRow : after.next_row = registered.next_row := by rw [output]
  have activeAfter : after.current = some ordinal := by rw [output, current, active]
  have owners : after.owners = registered.owners := by rw [output]
  unfold PendingOwnerRows
  rw [content, nextRow, count, prior.1]
  dsimp only
  refine ⟨by rw [List.length_append], ?_⟩
  intro cur curAt i key found
  have same := Option.some.inj (curAt.symm.trans activeAfter)
  subst cur
  by_cases earlier : i < keys.length
  · rw [List.getElem?_append_left earlier] at found
    have contained : key ∈ keys := List.mem_of_getElem? found
    obtain ⟨slot, reads, index, room⟩ := prior.2 ordinal active i key found
    rw [owners, untouched key (fresh key contained)]
    exact ⟨slot, reads, index, room⟩
  · rw [List.getElem?_append_right (Nat.le_of_not_gt earlier)] at found
    obtain ⟨slot, reads, index, room⟩ := assigned (i - keys.length) key found
    rw [owners]
    refine ⟨slot, reads, ?_, room⟩
    change slot.val = before.next_row.val + (i - keys.length) at index
    have offset : before.next_row.val = keys.length := prior.1
    omega

end Layered.Check.ModuleCodec
