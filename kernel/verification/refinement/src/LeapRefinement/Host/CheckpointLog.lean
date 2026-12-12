module

public import LeapRefinement.Host.Checkpoint
public import LeapRefinement.Host.Instructions

/-! The projection of the process log onto checkpoint instructions. A linearization can
survive at the end of a prefix before its instruction has returned. -/

@[expose] public section

open Aeneas.Std Kernel

namespace Leap.Host

/-- The checkpoint counter's read-modify-write (`next_checkpoint`'s `fetch_update`). -/
abbrev DrawSite := Generated.Site.atomicUpdate

/-- The counter read an owner draw denotes: owner `n` was drawn by reading `n - 1` and writing `n`; at exhaustion the
update fails on the full counter. -/
def drawReply : Option UInt64 → Generated.Reply DrawSite
  | some x => .Ok ⟨(x - 1).toBitVec⟩
  | none => .Err ⟨(18446744073709551615 : UInt64).toBitVec⟩

/-- The owner a counter update draws: one past the value it read, and none when it fails. -/
def replyDraw : Generated.Reply DrawSite → Option UInt64
  | .Ok v => some (⟨v.bv⟩ + 1)
  | .Err _ => none

structure DrawCall (p : Nat) where
  lane : ResourceId p .lane
  parent : ResourceId p .invocation
  ticket : ResourceId p .invocation
  arg : Generated.Arg DrawSite

structure DrawRecord (p : Nat) where
  call : DrawCall p
  answer : Option UInt64

def DrawRecord.reply {p} (r : DrawRecord p) : ReplyAt Generated.signature :=
  ⟨DrawSite, r.call.arg, drawReply r.answer, r.call.ticket.serial⟩

inductive DrawEvent (p : Nat) where
  | linearize (record : DrawRecord p)
  | returned (record : DrawRecord p)

structure DrawState (p : Nat) where
  counter : UInt64
  /-- Entries persist after return, so an instruction ticket cannot be used twice. -/
  issued : ResourceId p .invocation → Option (DrawRecord p × Bool)

def DrawState.initial (p : Nat) : DrawState p := ⟨0, fun _ => none⟩

def DrawState.mark {p} (s : DrawState p) (r : DrawRecord p) (returned : Bool) :=
  fun id => if id = r.call.ticket then some (r, returned) else s.issued id

inductive DrawStep {p} : DrawState p → DrawEvent p → DrawState p → Prop where
  | linearize {s r next} (counterArg : parse.transaction.CHECKPOINTS = .ok r.call.arg.1)
      (fresh : s.issued r.call.ticket = none)
      (update : drawCheckpoint s.counter = (r.answer, next)) :
      DrawStep s (.linearize r) ⟨next, s.mark r false⟩
  | returned {s r} (pending : s.issued r.call.ticket = some (r, false)) :
      DrawStep s (.returned r) { s with issued := s.mark r true }

/-- An ordinary process event has no draw transition. Its position still counts. -/
inductive DrawReplay {p} : DrawState p → List (Option (DrawEvent p)) → DrawState p → Prop where
  | nil (s) : DrawReplay s [] s
  | skip {s xs t} : DrawReplay s xs t → DrawReplay s (none :: xs) t
  | cons {s e mid xs t} : DrawStep s e mid → DrawReplay mid xs t →
      DrawReplay s (some e :: xs) t

def drawProjection {p} (start : Nat) : List (Option (DrawEvent p)) → List CheckpointDraw
  | [] => []
  | some (.linearize r) :: xs => ⟨start, r.answer⟩ :: drawProjection (start + 1) xs
  | _ :: xs => drawProjection (start + 1) xs

theorem DrawReplay.checkpointDraws {p} {s t : DrawState p} {xs}
    (h : DrawReplay s xs t) (start : Nat) :
    CheckpointDraws s.counter (drawProjection start xs) t.counter := by
  induction h generalizing start with
  | nil => exact .nil _
  | skip _ ih => exact ih (start + 1)
  | cons step _ ih =>
    cases step with
    | linearize _ _ update => exact .cons update (ih (start + 1))
    | returned _ => exact ih (start + 1)

/-- A returned reply was pending at the left endpoint or linearized at a
strictly earlier position in this log. -/
theorem DrawReplay.returned_pending_or_earlier {p : Nat} {s t : DrawState p}
    {log : List (Option (DrawEvent p))} (run : DrawReplay s log t) :
    ∀ {index : Nat} {record : DrawRecord p}, log[index]? = some (some (.returned record)) →
      s.issued record.call.ticket = some (record, false) ∨
      ∃ earlier < index, log[earlier]? = some (some (.linearize record)) := by
  induction run with
  | nil => simp
  | @skip s log t _ ih =>
    intro index record atReturn
    cases index with
    | zero => simp at atReturn
    | succ index =>
      rcases ih atReturn with pending | ⟨prior, earlier, atDraw⟩
      · exact .inl pending
      · exact .inr ⟨prior + 1, Nat.succ_lt_succ earlier, atDraw⟩
  | @cons s event mid log t step _ ih =>
    cases step with
    | @linearize issued next _ _ _ =>
      intro index record atReturn
      cases index with
      | zero => simp at atReturn
      | succ index =>
        rcases ih atReturn with pending | ⟨prior, earlier, atDraw⟩
        · by_cases same : record.call.ticket = issued.call.ticket
          · simp only [DrawState.mark, same, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true] at pending
            cases pending
            exact .inr ⟨0, Nat.zero_lt_succ index, rfl⟩
          · exact .inl (by simpa only [DrawState.mark, same, ↓reduceIte] using pending)
        · exact .inr ⟨prior + 1, Nat.succ_lt_succ earlier, atDraw⟩
    | @returned observed pending =>
      intro index record atReturn
      cases index with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, DrawEvent.returned.injEq] at atReturn
        exact .inl (atReturn ▸ pending)
      | succ index =>
        rcases ih atReturn with earlierPending | ⟨prior, earlier, atDraw⟩
        · by_cases same : record.call.ticket = observed.call.ticket
          · simp [DrawState.mark, same] at earlierPending
          · exact .inl (by simpa only [DrawState.mark, same, ↓reduceIte] using earlierPending)
        · exact .inr ⟨prior + 1, Nat.succ_lt_succ earlier, atDraw⟩

theorem DrawReplay.returned_has_linearization {p : Nat} {s : DrawState p}
    {log : List (Option (DrawEvent p))} (run : DrawReplay (DrawState.initial p) log s)
    {index : Nat} {record : DrawRecord p} (atReturn : log[index]? = some (some (.returned record))) :
    ∃ earlier < index, log[earlier]? = some (some (.linearize record)) := by
  rcases run.returned_pending_or_earlier atReturn with pending | found
  · simp [DrawState.initial] at pending
  · exact found

theorem drawProjection_mem {p : Nat} {log : List (Option (DrawEvent p))}
    {index : Nat} {record : DrawRecord p} (atDraw : log[index]? = some (some (.linearize record)))
    (start : Nat) : ⟨start + index, record.answer⟩ ∈ drawProjection start log := by
  induction log generalizing index start with
  | nil => simp at atDraw
  | cons event log ih =>
    cases index with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atDraw
      subst event
      simp [drawProjection]
    | succ index =>
      have later := ih atDraw (start + 1)
      rw [show start + 1 + index = start + (index + 1) by omega] at later
      cases event with
      | none => exact later
      | some event =>
        cases event with
        | linearize _ => exact List.mem_cons_of_mem _ later
        | returned _ => exact later

/-- Different instruction tickets with returned draws cannot have the same owner. -/
theorem DrawReplay.returned_owners_ne {p : Nat} {s : DrawState p}
    {log : List (Option (DrawEvent p))} (run : DrawReplay (DrawState.initial p) log s)
    {i j : Nat} {left right : DrawRecord p}
    (retLeft : log[i]? = some (some (.returned left)))
    (retRight : log[j]? = some (some (.returned right)))
    (different : left.call.ticket ≠ right.call.ticket)
    {a b : UInt64} (ownerLeft : left.answer = some a) (ownerRight : right.answer = some b) :
    a ≠ b := by
  intro same
  subst b
  obtain ⟨x, _, drawLeft⟩ := run.returned_has_linearization retLeft
  obtain ⟨y, _, drawRight⟩ := run.returned_has_linearization retRight
  have position := congrArg CheckpointDraw.position
    ((run.checkpointDraws 0).same_draw (drawProjection_mem drawLeft 0) (drawProjection_mem drawRight 0)
      ownerLeft ownerRight)
  simp only [Nat.zero_add] at position
  subst y
  have records := DrawEvent.linearize.inj (Option.some.inj (Option.some.inj (drawLeft.symm.trans drawRight)))
  exact different (congrArg (·.call.ticket) records)

private theorem DrawReplay.no_second_return {p : Nat} {s t : DrawState p}
    {log : List (Option (DrawEvent p))} (run : DrawReplay s log t)
    {record : DrawRecord p} (used : s.issued record.call.ticket = some (record, true)) :
    ∀ {i : Nat} {next : DrawRecord p}, log[i]? = some (some (.returned next)) → next.call.ticket ≠ record.call.ticket := by
  induction run with
  | nil => simp
  | @skip s log t _ ih =>
    intro i next atReturn
    cases i with
    | zero => simp at atReturn
    | succ i => exact ih used atReturn
  | @cons s event mid log t step _ ih =>
    cases step with
    | @linearize issued next _ fresh _ =>
      have other : record.call.ticket ≠ issued.call.ticket := by
        intro same
        rw [← same, used] at fresh
        cases fresh
      have remains : (s.mark issued false) record.call.ticket = some (record, true) := by
        simpa [DrawState.mark, other] using used
      intro i next atReturn
      cases i with
      | zero => simp at atReturn
      | succ i => exact ih remains atReturn
    | @returned observed pending =>
      have other : record.call.ticket ≠ observed.call.ticket := by
        intro same
        rw [← same, used] at pending
        simp at pending
      have remains : (s.mark observed true) record.call.ticket = some (record, true) := by
        simpa [DrawState.mark, other] using used
      intro i next atReturn
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, DrawEvent.returned.injEq] at atReturn
        exact atReturn ▸ Ne.symm other
      | succ i => exact ih remains atReturn

theorem DrawReplay.return_positions_distinct {p : Nat} {s t : DrawState p}
    {log : List (Option (DrawEvent p))} (run : DrawReplay s log t)
    {i j : Nat} {left right : DrawRecord p} (order : i < j)
    (retLeft : log[i]? = some (some (.returned left)))
    (retRight : log[j]? = some (some (.returned right))) :
    left.call.ticket ≠ right.call.ticket := by
  induction run generalizing i j with
  | nil => simp at retLeft
  | @skip s log t _ ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => simp at retLeft
      | succ i => exact ih (Nat.lt_of_succ_lt_succ order) retLeft retRight
  | @cons s event mid log t step tail ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | succ i => exact ih (Nat.lt_of_succ_lt_succ order) retLeft retRight
      | zero =>
        cases step with
        | linearize => simp at retLeft
        | @returned observed _ =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, DrawEvent.returned.injEq] at retLeft
          subst observed
          exact Ne.symm (tail.no_second_return (by simp [DrawState.mark]) retRight)

theorem DrawReplay.ordered_return_owners_ne {p : Nat} {s : DrawState p}
    {log : List (Option (DrawEvent p))} (run : DrawReplay (DrawState.initial p) log s)
    {i j : Nat} {left right : DrawRecord p} (order : i < j)
    (retLeft : log[i]? = some (some (.returned left)))
    (retRight : log[j]? = some (some (.returned right)))
    {a b : UInt64} (ownerLeft : left.answer = some a) (ownerRight : right.answer = some b) :
    a ≠ b :=
  run.returned_owners_ne retLeft retRight (run.return_positions_distinct order retLeft retRight)
    ownerLeft ownerRight

end Leap.Host
