import Layered.Check.SavedBatch
import Layered.Check.InputBuilders
import Layered.Session.DeclsCut
import Layered.Check.Iter

/-! Reader obligations for literal admission on inputs constructed by the raw trace. -/
set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Layered.Nbe Layered.Nbe.Physical
open Leap.Refinement.Terms Layered.Session
namespace Layered.Check

/-- The empty input starts with keyed verdicts, a resolved context and closed dependencies. -/
theorem raw_new_readers {threads inp} (call : parse.Input.new threads = Result.ok inp) :
    inp.context.live = false ∧ inp.recording_deps = false ∧
    HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2 ∧
    KnownResolutions inp.env inp.context inp.context.known ∧ DeclsClosed inp.t inp.env ∧
    Layered.Session.LiteralAdmission inp ∧ DepClosed inp := by
  unfold parse.Input.new at call
  obtain ⟨t, ht, call⟩ := bind_eq_ok call
  obtain ⟨ev, he, call⟩ := bind_eq_ok call
  iterate 5 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨hm, defaultMap, call⟩ := bind_eq_ok call
  obtain ⟨ctx, capture, call⟩ := bind_eq_ok call
  simp only [lift, alloc.sync.Arc.new, node_memo.NodeMemo.Insts.CoreDefaultDefault.default, bind_ok] at call
  iterate 4 obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  have empty := (env_new_invariants (t := t) he).1.table
  have missing {n d} (row : lookupDeclInMap ev.decls n = Result.ok (some d)) : False := by
    cases Result.ok_injective ((empty.map n).symm.trans row)
  have noNodes := (terms_new_invariants ht).2.2.2.1
  obtain ⟨_, actual, entries, _⟩ := Leap.Refinement.Models.hashMap_default_spec (K := U32) (V := Bool)
    Kernel.rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault (s0 := ()) rfl
  have emptyBase := Result.ok_injective (actual.symm.trans defaultMap)
  refine ⟨(knownOK_of_context_new (ev := ev) capture).1, rfl, ?_, knownResolutions_of_context_new capture, ?_, ?_, ?_⟩
  · intro _ _ n hit
    change (n, true) ∈ hm.contents.entries at hit
    rw [← emptyBase, entries] at hit
    cases hit
  · exact ⟨fun _ _ h => (missing h).elim, fun _ _ h => (missing h).elim, fun _ _ h => (missing h).elim,
      fun _ _ h => (missing h).elim, fun _ _ h => (missing h).elim⟩
  · constructor
    · intro h; cases h
    · rintro _ _ _ ⟨e, _, ⟨⟨k, hit⟩, _⟩ | ⟨⟨x, hit⟩, _⟩⟩ <;> rw [noNodes] at hit <;> cases hit
  · refine ⟨fun _ _ h => ?_, fun _ h => ?_, fun _ _ => ?_⟩ <;> simp [MarkedB, memoFlag] at *

theorem knownResolutions_of_slots {ev ctx k} (slots : KnownOK ev ctx k)
    (eager : synthetic.resolve ev ctx nbe.EAGER_REDUCE_NAME = Result.ok k.eager_reduce)
    (and_ : synthetic.resolve ev ctx (toStr "And") = Result.ok k.and) : KnownResolutions ev ctx k := by
  intro i text v ht hv
  unfold nbe.EAGER_REDUCE_NAME at eager
  have hi : i < 14 := by
    have := (List.getElem?_eq_some_iff.mp ht).1
    simpa [knownTexts] using this
  have cases_ : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases cases_ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [knownTexts, knownOptions, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at ht hv <;>
    subst_vars <;> first | exact eager | exact and_ | exact slots _ _ (by simp [knownSlots])

theorem Spelled.intern {ev ev' : env.Environment} {nm}
    (tables : NameTablesOK ev) (tables' : NameTablesOK ev') (rows : ev'.decls = ev.decls)
    (names : ArenaExtends ev.names ev'.names) (keys : ArenaExtends ev.name_keys ev'.name_keys)
    (grow : NamesGrow ev ev') (fixed_ : nm ∈ fixedSpellings) (spelled : Spelled ev nm) : Spelled ev' nm := by
  obtain ⟨n, d, get, den, row⟩ := spelled
  have den' : NameKeyDenotes (arenaCell ev'.name_keys) n nm := by
    clear fixed_ get row
    induction den with
    | root hk => exact .root (keys _ _ hk)
    | str hk hu _ ih => exact .str (keys _ _ hk) hu ih
    | num hk _ ih => exact .num (keys _ _ hk) ih
  refine ⟨n, d, ?_, den', rows ▸ row⟩
  rcases grow.2 tables'.1.bounded (toStr (nm.toStringWithSep "." false)) with eq | ⟨m, hm, _⟩
  · exact eq.trans get
  · have eq := Layered.Session.spelling_of_mapped tables' fixed_ den' (names _ _ (tables.2.2.2.2.2.1 _ _ get)) hm
    exact eq ▸ hm

private theorem spelling_row {input : parse.Input} {text n} (run : parse.views.Input.spelling input text = Result.ok (some n)) :
    nameGet input.env text = Result.ok (some n) ∧ ∃ d, lookupDeclInMap input.env.decls n = Result.ok (some d) := by
  unfold parse.views.Input.spelling at run
  simp only [env.Environment.impl.name_map, bind_ok] at run
  obtain ⟨o, lookup, run⟩ := bind_eq_ok run
  cases o with
  | none => cases Result.ok_injective run
  | some m =>
    obtain ⟨vis, _, run⟩ := bind_eq_ok run
    split at run
    · simp only [env.Environment.impl.decls, storage.Map.contains_key, bind_ok, alloc.sync.Arc.deref,
        Aeneas.Std.bind_assoc] at run
      obtain ⟨decl, row, run⟩ := bind_eq_ok run
      cases decl with
      | none => cases Result.ok_injective run
      | some d =>
        obtain ⟨v, _, run⟩ := bind_eq_ok run
        cases v <;> simp [core.bool.Bool.then_some] at run
        subst n
        exact ⟨lookup, d, row⟩
    · cases Result.ok_injective run

private theorem literal_loop_spells (input : parse.Input) :
    ∀ it, parse.Input.literal_dependencies_loop it input = Result.ok (.Ok ()) →
      ∀ text ∈ sliceRest it, ∃ n, parse.views.Input.spelling input text = Result.ok (some n) := by
  partial_induct parse.Input.literal_dependencies_loop
  intro loop ih it run
  obtain ⟨⟨o, it'⟩, next, run⟩ := bind_eq_ok run
  obtain ⟨head, tail⟩ := slice_next_rest next
  cases hs : sliceRest it with
  | nil => simp
  | cons x xs =>
    rw [hs] at head tail
    cases head
    obtain ⟨o, spells, run⟩ := bind_eq_ok run
    cases o with
    | none =>
      simp only [core.option.Option.is_none] at run
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨r, _, run⟩ := bind_eq_ok run
      cases r with
      | Err _ =>
        obtain ⟨_, _, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
      | Ok n =>
        obtain ⟨r, _, run⟩ := bind_eq_ok run
        cases r with
        | Err _ => cases Result.ok_injective run
        | Ok _ =>
          obtain ⟨_, _, run⟩ := bind_eq_ok run
          cases Result.ok_injective run
    | some n =>
      intro text member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨n, spells⟩
      · simp [core.option.Option.is_none] at run
        exact ih _ run _ (tail ▸ member)

theorem literal_dependencies_spelled {input : parse.Input} {names : Slice Str} {nm}
    (tables : NameTablesOK input.env) (literal : nm ∈ strLitNames)
    (member : toStr (nm.toStringWithSep "." false) ∈ names.val)
    (run : parse.Input.literal_dependencies input names = Result.ok (.Ok ())) : Spelled input.env nm := by
  unfold parse.Input.literal_dependencies at run
  obtain ⟨it, iter, run⟩ := bind_eq_ok run
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at iter
  cases Result.ok_injective iter
  obtain ⟨n, spells⟩ := literal_loop_spells input _ run _ (by simpa [sliceRest] using member)
  obtain ⟨lookup, d, row⟩ := spelling_row spells
  obtain ⟨plain, nonempty⟩ := fixed_plain _ (strLit_fixed _ literal)
  exact ⟨n, d, lookup, display_denotes tables plain nonempty (tables.2.2.2.2.2.1 _ _ lookup) (bv_strLit literal), row⟩

private theorem nat_text {nm : Lean.Name} (member : nm ∈ natLitNames) :
    toStr (nm.toStringWithSep "." false) ∈ (Array.to_slice term.NAT_LITERAL_NAMES).val := by
  have eq : (Array.to_slice term.NAT_LITERAL_NAMES).val = natLitNames.map (fun n => toStr (n.toStringWithSep "." false)) := by
    unfold term.NAT_LITERAL_NAMES
    rfl
  exact eq ▸ List.mem_map_of_mem member

private theorem str_text {nm : Lean.Name} (member : nm ∈ strLitNames) :
    toStr (nm.toStringWithSep "." false) ∈ (Array.to_slice term.STRING_LITERAL_NAMES).val := by
  have eq : (Array.to_slice term.STRING_LITERAL_NAMES).val = strLitNames.map (fun n => toStr (n.toStringWithSep "." false)) := by
    unfold term.STRING_LITERAL_NAMES
    rfl
  exact eq ▸ List.mem_map_of_mem member

theorem nat_dependencies_spelled {input : parse.Input} (tables : NameTablesOK input.env)
    (run : parse.Input.literal_dependencies input (Array.to_slice term.NAT_LITERAL_NAMES) = Result.ok (.Ok ())) :
    ∀ nm ∈ natLitNames, Spelled input.env nm := by
  intro nm member
  exact literal_dependencies_spelled tables (List.mem_append_right _ member) (nat_text member) run

theorem string_support_spelled {input out : parse.Input} (tables : NameTablesOK input.env)
    (cached : input.string_package = true → ∀ nm ∈ strLitNames, Spelled input.env nm)
    (run : parse.Input.string_literal_support input = Result.ok (.Ok (), out)) :
    ∀ nm ∈ strLitNames, Spelled input.env nm := by
  unfold parse.Input.string_literal_support at run
  split at run
  · exact cached ‹_›
  · simp only [lift, bind_ok] at run
    obtain ⟨r, checked, run⟩ := bind_eq_ok run
    cases r with
    | Err e => cases Result.ok_injective run
    | Ok u =>
      cases u
      exact fun nm mem => literal_dependencies_spelled tables mem (str_text mem) checked

private def LiteralNames (ev : env.Environment) : expr_ast.Node → Prop
  | .Nat _ => ∀ nm ∈ natLitNames, Spelled ev nm
  | .Str _ => ∀ nm ∈ strLitNames, Spelled ev nm
  | _ => True

private def PendingLiterals (input : parse.Input) (todo : List U32) : Prop :=
  (input.string_package = true → ∀ nm ∈ strLitNames, Spelled input.env nm) ∧
  ∀ e nd, MarkedB input.dependencies e → arenaCell input.t.scope.nodes e.val = some nd →
    e ∉ todo → LiteralNames input.env nd

private theorem walk_literal_names {a b nd} (tables : NameTablesOK a.env)
    (cached : a.string_package = true → ∀ nm ∈ strLitNames, Spelled a.env nm)
    (step : WalkLiteral a b nd) :
    LiteralNames a.env nd ∧ (b.string_package = true → ∀ nm ∈ strLitNames, Spelled a.env nm) := by
  cases nd with
  | Nat _ => exact ⟨nat_dependencies_spelled tables step.2, step.1 ▸ cached⟩
  | Str _ =>
    obtain ⟨c, call, _⟩ := step
    have result := string_support_spelled tables cached call
    exact ⟨result, fun _ => result⟩
  | _ => exact ⟨trivial, step ▸ cached⟩

private theorem walk_pending_literals {todo self out}
    (call : parse.Input.check_dependencies_loop_loop todo self = Result.ok out) (accepted : out.1 = .Ok ())
    (wf : InMemoryArenaWF self.t.scope.nodes) (tables : NameTablesOK self.env)
    (ready : PendingLiterals self todo.val) {root} (marked : MarkedB self.dependencies root) :
    PendingLiterals out.2.1 List.nil ∧ MarkedB out.2.1.dependencies root := by
  let P := fun (a : parse.Input) (xs : List U32) => NameTablesOK a.env → PendingLiterals a xs →
    MarkedB a.dependencies root → PendingLiterals out.2.1 List.nil ∧ MarkedB out.2.1.dependencies root
  refine depB_loop_induct P ?_ ?_ todo self call accepted wf tables ready marked
  · intro a eq _ ok_ old
    exact eq ▸ ⟨ok_, old⟩
  · intro a b tail next e nd cell ht he _ _ _ lit marks _ _ _ ih tables ready old
    obtain ⟨checked, flag⟩ := walk_literal_names tables ready.1 lit
    apply ih (he ▸ tables) _ (marks.1 root old)
    refine ⟨he ▸ flag, ?_⟩
    intro x node marked read done_
    rw [ht] at read
    rw [he]
    rcases marks.2.1 x marked with old | pending
    · by_cases eq : x = e
      · subst x
        cases Option.some.inj (read.symm.trans cell)
        exact checked
      · exact ready.2 x node old read (by simpa [eq] using (fun h => done_ (marks.2.2.1 x h) : x ∉ tail))
    · exact (done_ pending).elim

private theorem pending_of_admission {inp : parse.Input} (lit : LiteralAdmission inp)
    (plain : inp.recording_deps = false) : PendingLiterals inp List.nil := by
  refine ⟨lit.cached, fun e nd marked cell _ => ?_⟩
  have dep : DepMarked inp e := by simpa [DepMarked, plain] using marked
  cases nd with
  | Nat k => exact fun nm mem => lit.memo e nm dep ⟨e, .root, .inl ⟨⟨k, cell⟩, mem⟩⟩
  | Str x => exact fun nm mem => lit.memo e nm dep ⟨e, .root, .inr ⟨⟨x, cell⟩, mem⟩⟩
  | _ => trivial

private theorem literalAdmission_of_pending {inp : parse.Input} (ready : PendingLiterals inp List.nil)
    (plain : inp.recording_deps = false) (closed : DepClosed inp) : LiteralAdmission inp := by
  simp only [DepClosed, plain, Bool.false_eq_true, ↓reduceIte] at closed
  refine ⟨ready.1, ?_⟩
  intro root nm marked literal
  simp only [DepMarked, plain, Bool.false_eq_true, ↓reduceIte] at marked
  obtain ⟨e, below, needs⟩ := literal
  have hit : MarkedB inp.dependencies e := by
    clear needs
    induction below with
    | root => exact marked
    | child _ cell mem ih => exact ((closed.closed _ _ ih cell).resolve_left List.not_mem_nil).2 _ mem
  rcases needs with ⟨⟨k, cell⟩, mem⟩ | ⟨⟨x, cell⟩, mem⟩
  · exact ready.2 e _ hit cell List.not_mem_nil nm mem
  · exact ready.2 e _ hit cell List.not_mem_nil nm mem

/-- A raw builder preserves both literal receipts when existing cells, marks and literal spellings survive. -/
theorem raw_literals_grow {a b : parse.Input}
    (plain : a.recording_deps = false) (plain' : b.recording_deps = false)
    (closed : DepClosed a) (closed' : DepClosed b) (lit : LiteralAdmission a)
    (nodes : ArenaExtends a.t.scope.nodes b.t.scope.nodes) (deps : b.dependencies = a.dependencies)
    (flag : b.string_package = a.string_package)
    (spell : ∀ nm ∈ strLitNames, Spelled a.env nm → Spelled b.env nm) : LiteralAdmission b := by
  have ready := pending_of_admission lit plain
  apply literalAdmission_of_pending _ plain' closed'
  refine ⟨fun h nm mem => spell nm mem (ready.1 (flag ▸ h) nm mem), ?_⟩
  intro e nd marked cell _
  rw [deps] at marked
  simp only [DepClosed, plain, Bool.false_eq_true, ↓reduceIte] at closed
  obtain ⟨old, oldCell⟩ := (closed.present e marked).resolve_left List.not_mem_nil
  cases Option.some.inj ((nodes _ _ oldCell).symm.trans cell)
  have receipt := ready.2 e nd marked oldCell List.not_mem_nil
  cases nd with
  | Nat _ => exact fun nm mem => spell nm (List.mem_append_right _ mem) (receipt nm mem)
  | Str _ => exact fun nm mem => spell nm mem (receipt nm mem)
  | _ => trivial

private theorem mark_dependency_fields {a b e flag} (call : parse.Input.mark_dependency a e = Result.ok (flag, b)) :
    b.string_package = a.string_package ∧ b.base_verdicts = a.base_verdicts := by
  unfold parse.Input.mark_dependency at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨old, _⟩, _, call⟩ := bind_eq_ok call
  cases old <;> dsimp only at call
  · split at call
    · iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call; exact ⟨rfl, rfl⟩
    · cases Result.ok_injective call; exact ⟨rfl, rfl⟩
  · cases Result.ok_injective call; exact ⟨rfl, rfl⟩

/-- On a raw input the plain dependency walk checks newly reached literals and reuses the spelling receipts on the nodes it had already marked. -/
theorem plain_dependencies_literals {a b : parse.Input} {root : U32}
    (plain : a.recording_deps = false) (tables : NameTablesOK a.env) (wf : InMemoryArenaWF a.t.scope.nodes)
    (closed : DepClosed a) (lit : LiteralAdmission a)
    (call : parse.Input.check_dependencies a root = Result.ok (.Ok (), b)) :
    b.base_verdicts = a.base_verdicts ∧ LiteralAdmission b ∧ ∀ nm, LiteralAt (arenaCell a.t.scope.nodes) root nm → Spelled a.env nm := by
  have ready := pending_of_admission lit plain
  obtain ⟨terms, envEq, _, recorded, closed', _⟩ := dep_ok wf closed call
  have endPlain := recorded.trans plain
  suffices post : b.base_verdicts = a.base_verdicts ∧ PendingLiterals b List.nil ∧ MarkedB b.dependencies root by
    have ok_ := literalAdmission_of_pending post.2.1 endPlain closed'
    exact ⟨post.1, ok_, fun nm needs => envEq ▸ ok_.memo root nm (by simpa [DepMarked, endPlain] using post.2.2) (terms ▸ needs)⟩
  unfold parse.Input.check_dependencies at call
  simp only [plain, Bool.false_eq_true, ↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨deps, cover, call⟩ := bind_eq_ok call
  obtain ⟨⟨old, marked⟩, mark, call⟩ := bind_eq_ok call
  obtain ⟨ht, he, _, _, prev, markedAt, _⟩ := mark_dependency_ok mark
  have ⟨flag, sameBase⟩ := mark_dependency_fields mark
  change marked.string_package = a.string_package at flag
  change marked.env = a.env at he
  change marked.t = a.t at ht
  have markEq (u) : MarkedB marked.dependencies u ↔ u = root ∨ MarkedB a.dependencies u := by
    rw [markedAt]
    simp only [MarkedB, memo_cover_flag cover]
  have atRoot := (markEq root).2 (.inl rfl)
  have oldCells {x nd} (m : MarkedB a.dependencies x) (c : arenaCell marked.t.scope.nodes x.val = some nd) :
      LiteralNames marked.env nd := he ▸ ready.2 x nd m (ht ▸ c) List.not_mem_nil
  have cache : marked.string_package = true → ∀ nm ∈ strLitNames, Spelled marked.env nm := he ▸ flag ▸ ready.1
  cases old with
  | true =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    have rootOld : MarkedB a.dependencies root := by
      change memoFlag deps root.val = true at prev
      rwa [memo_cover_flag cover] at prev
    exact ⟨sameBase, ⟨cache, fun u nd hit cell _ => oldCells (((markEq u).1 hit).elim (fun eq => eq ▸ rootOld) id) cell⟩, atRoot⟩
  | false =>
    obtain ⟨⟨_, v⟩, _, call⟩ := bind_eq_ok call
    obtain ⟨cleared, clear_, call⟩ := bind_eq_ok call
    obtain ⟨todo, pushed, call⟩ := bind_eq_ok call
    have empty : cleared.val = [] := by unfold alloc.vec.Vec.clear at clear_; cases Result.ok_injective clear_; rfl
    have one : todo.val = [root] := by
      unfold alloc.vec.Vec.push at pushed
      dsimp only at pushed
      split at pushed
      · cases Result.ok_injective pushed; simp [empty]
      · simp at pushed
    obtain ⟨⟨r, visited, rest⟩, walk, call⟩ := bind_eq_ok call
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    have base := depB_loop_induct (out := (.Ok (), visited, rest)) (fun inp _ => visited.base_verdicts = inp.base_verdicts)
      (fun _ eq => congrArg parse.Input.base_verdicts eq)
      (fun _ _ _ _ _ _ _ _ _ _ _ hb _ _ _ _ _ ih => ih.trans hb) todo _ walk rfl (ht ▸ wf)
    exact ⟨base.trans sameBase, walk_pending_literals (self := { marked with dep_todo := v }) walk rfl (ht ▸ wf) (he ▸ tables)
      ⟨cache, fun u nd m c skip => oldCells (((markEq u).1 m).resolve_left (by simpa [one] using skip)) c⟩ atRoot⟩

end Layered.Check
