module

public import LeapRefinement.Host.BodyPrefix

/-! Composition of finite body frames and their consuming equations. -/

@[expose] public section

open Aeneas Aeneas.Std Result Leap.Refinement.Fixpoint

namespace Leap.Host.Occurrence

abbrev Body.lift {α : Type} (value : Result α) : Body α where
  Frame := Unit
  entry := ()
  next := fun _ =>
    match value.match with
    | .ok out => .done out
    | .vis (.fail error) _ => .fail error
    | .div => .diverge

abbrev Body.read (k : Generated.Site) (arg : Generated.Arg k) : Body (Generated.Reply k) where
  Frame := Option (Generated.Reply k)
  entry := none
  next
    | none => .read k arg some
    | some value => .done value

def Next.translate {F G α β : Type} (frame : F → G) (value : α → Next G β) :
    Next F α → Next G β
  | .reduce next => .reduce (frame next)
  | .read k arg resume => .read k arg (frame ∘ resume)
  | .done out => value out
  | .fail error => .fail error
  | .diverge => .diverge
  | .unwind error => .unwind error
  | .abort error => .abort error

def Body.bind {α β : Type} (first : Body α) (next : α → Body β) : Body β where
  Frame := Sum first.Frame ((value : α) × (next value).Frame)
  entry := .inl first.entry
  next
    | .inl frame => (first.next frame).translate .inl (fun value => .reduce (.inr ⟨value, (next value).entry⟩))
    | .inr ⟨value, frame⟩ => ((next value).next frame).translate (fun step => .inr ⟨value, step⟩) .done

theorem Body.lift_eval {α : Type} (value : Result α) :
    (Body.lift value).eval () = liftCore (σ := Generated.signature) value := by
  funext q
  cases value using Result.cases with
  | ret out =>
    change repeatCore (Body.lift (ok out)).step () q = _
    rw [repeatCore.eq_def]
    simp [Body.lift, Body.step, pureCore, liftCore, bind_ok]
  | vis event continuation =>
    cases event with
    | fail error =>
      have same : continuation = PEmpty.elim := by
        funext bad
        exact bad.elim
      subst continuation
      change (Body.lift (Result.fail error)).eval () q = _
      change repeatCore (Body.lift (Result.fail error : Result α)).step () q =
        liftCore (Result.fail error) q
      rw [repeatCore.eq_def]
      simp [Body.lift, Body.step, bind_fail, liftCore]
  | div =>
    change repeatCore (Body.lift (Result.div : Result α)).step () q = _
    rw [repeatCore.eq_def]
    simp [Body.lift, Body.step, bind_div, liftCore]

theorem Body.read_eval (k : Generated.Site) (arg : Generated.Arg k) :
    (Body.read k arg).eval none = takeReply (σ := Generated.signature) k arg := by
  funext q
  change repeatCore (Body.read k arg).step none q = _
  rw [repeatCore.eq_def]
  change Std.bind (Std.bind (takeReply (σ := Generated.signature) k arg q) _) _ = _
  rw [Std.bind_assoc]
  calc
    _ = Std.bind (takeReply (σ := Generated.signature) k arg q) Result.ok := by
      apply congrArg (Std.bind (takeReply (σ := Generated.signature) k arg q))
      funext ⟨reply, rest⟩
      change Std.bind (ok ((.inr (some reply) : Sum (Generated.Reply k) (Option (Generated.Reply k))), rest)) _ = _
      rw [bind_ok]
      change repeatCore (Body.read k arg).step (some reply) rest = _
      rw [repeatCore.eq_def]
      simp [Body.read, Body.step, pureCore, bind_ok]
    _ = _ := Aeneas.Std.bind_pure _

private abbrev BindFrame {α β : Type} (b : Body α) (g : α → Body β) := (b.bind g).Frame

private def moveFirst {α β : Type} {b : Body α} (g : α → Body β) :
    Sum α b.Frame → BindFrame b g
  | .inl a => .inr ⟨a, (g a).entry⟩
  | .inr f => .inl f

private def moveNext {α β : Type} {b : Body α} (g : α → Body β) (a : α) :
    Sum β (g a).Frame → Sum β (BindFrame b g)
  | .inl value => .inl value
  | .inr frame => .inr (.inr ⟨a, frame⟩)

private theorem bind_step_first {α β : Type} (b : Body α) (g : α → Body β) (frame : b.Frame)
    (q : Cursor Generated.signature) :
    (b.bind g).step (.inl frame) q = (do
      let (op, rest) ← b.step frame q
      ok (.inr (moveFirst g op), rest)) := by
  unfold Body.step Body.bind
  dsimp only
  cases b.next frame <;> simp [Next.translate, moveFirst, pureCore, bindCore, bind_ok, Function.comp_def]
  case read k arg resume =>
    apply congrArg (Std.bind (takeReply (σ := Generated.signature) k arg q))
    funext ⟨reply, rest⟩
    dsimp only [BindFrame, Body.bind]
    change _ = Std.bind (ok _) _
    rw [bind_ok]
    rfl

private theorem bind_step_next {α β : Type} (b : Body α) (g : α → Body β) (a : α) (frame : (g a).Frame)
    (q : Cursor Generated.signature) :
    (b.bind g).step (.inr ⟨a, frame⟩) q = (do
      let (op, rest) ← (g a).step frame q
      ok (moveNext g a op, rest)) := by
  unfold Body.step Body.bind
  dsimp only
  cases (g a).next frame <;>
    (simp [Next.translate, moveNext, pureCore, bindCore, bind_ok, Function.comp_def]; try rfl)
  case read k arg resume =>
    apply congrArg (Std.bind (takeReply (σ := Generated.signature) k arg q))
    funext ⟨reply, rest⟩
    dsimp only [BindFrame, Body.bind]
    change _ = Std.bind (ok _) _
    rw [bind_ok]
    rfl

private inductive Returns {α : Type} (b : Body α) :
    b.Frame → Cursor Generated.signature → α → Cursor Generated.signature → Prop where
  | done {frame q a rest} (step : b.step frame q = ok (.inl a, rest)) : Returns b frame q a rest
  | more {frame next q mid a rest} (step : b.step frame q = ok (.inr next, mid))
      (later : Returns b next mid a rest) : Returns b frame q a rest

private theorem Returns.eval {α : Type} {b : Body α} {frame : b.Frame}
    {q rest : Cursor Generated.signature} {a : α}
    (run : Returns b frame q a rest) : b.eval frame q = ok (a, rest) := by
  induction run with
  | done step => unfold Body.eval; rw [repeatCore, step, bind_ok]; rfl
  | more step _ ih => unfold Body.eval; rw [repeatCore, step, bind_ok]; exact ih

private theorem eval_returns {α : Type} (b : Body α) :
    ∀ frame q a rest, b.eval frame q = ok (a, rest) → Returns b frame q a rest := by
  unfold Body.eval
  partial_induct repeatCore
  intro loop ih frame q a rest run
  obtain ⟨⟨op, mid⟩, step, run⟩ := bind_eq_ok run
  cases op with
  | inl out => cases Result.ok_injective run; exact .done step
  | inr next => exact .more step (ih next mid a rest run)

/-- The entry and return of each consumed instruction, in cursor order. -/
def cursorEvents (q : Cursor Generated.signature) : List BindEvent :=
  q.flatMap fun r => [.enter r.ticket r.site r.arg, .leave r]

private theorem Returns.to_prefix {α : Type} {b : Body α} {frame : b.Frame}
    {q rest : Cursor Generated.signature} {value : α} (run : Returns b frame q value rest) :
    ∃ used last, q = used ++ rest ∧
      BodyPrefix b (.running frame) (cursorEvents used) (.running last) ∧ b.next last = .done value := by
  induction run with
  | @done frame q value rest step =>
    cases shape : b.next frame with
    | reduce _ => simp [Body.step, shape, pureCore] at step
    | read site arg resume =>
      simp only [Body.step, shape] at step
      obtain ⟨_, _, out⟩ := bind_eq_ok step
      cases Result.ok_injective out
    | done a =>
      simp only [Body.step, shape, pureCore] at step
      obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
      cases Sum.inl.inj same
      exact ⟨[], frame, rfl, .stop _, shape⟩
    | fail _ | diverge | unwind _ | abort _ => simp [Body.step, shape] at step
  | @more frame next q mid value rest step tail ih =>
    obtain ⟨used, last, span, after, finish⟩ := ih
    cases shape : b.next frame with
    | reduce moved =>
      simp only [Body.step, shape, pureCore] at step
      obtain ⟨moved, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
      cases Sum.inr.inj moved
      exact ⟨used, last, span, .reduce shape after, finish⟩
    | read site arg resume =>
      simp only [Body.step, shape] at step
      obtain ⟨⟨reply, remaining⟩, read, out⟩ := bind_eq_ok step
      obtain ⟨moved, rfl⟩ := Prod.mk.inj (Result.ok_injective out)
      cases Sum.inr.inj moved
      obtain ⟨ticket, rfl⟩ := (takeReply_ok_iff ..).mp read
      exact ⟨_ :: used, last, congrArg (List.cons _) span, .enter shape (.leave shape after), finish⟩
    | done _ => simp [Body.step, shape, pureCore] at step
    | fail _ | diverge | unwind _ | abort _ => simp [Body.step, shape] at step

theorem Body.finished_of_eval {α : Type} {b : Body α} {q : Cursor Generated.signature}
    {value : α} (run : b.eval b.entry q = Result.ok (value, [])) :
    b.finished (cursorEvents q) value := by
  obtain ⟨used, last, span, prefixRun, final⟩ := (eval_returns b _ _ _ _ run).to_prefix
  rw [span, List.append_nil]
  exact ⟨last, prefixRun, final⟩

private theorem Returns.in_next {α β : Type} {b : Body α} {g : α → Body β} {a : α}
    {frame : (g a).Frame} {q rest : Cursor Generated.signature} {value : β}
    (run : Returns (g a) frame q value rest) :
    Returns (b.bind g) (.inr ⟨a, frame⟩) q value rest := by
  induction run with
  | done step => exact .done (by rw [bind_step_next, step, bind_ok]; rfl)
  | more step _ ih => exact .more (by rw [bind_step_next, step, bind_ok]; rfl) ih

private theorem Returns.in_first {α β : Type} {b : Body α} {g : α → Body β} {frame : b.Frame}
    {q mid rest : Cursor Generated.signature} {a : α} {value : β}
    (left : Returns b frame q a mid) (right : Returns (g a) (g a).entry mid value rest) :
    Returns (b.bind g) (.inl frame) q value rest := by
  induction left with
  | done step => exact .more (by rw [bind_step_first, step, bind_ok]; rfl) right.in_next
  | more step _ ih => exact .more (by rw [bind_step_first, step, bind_ok]; rfl) (ih right)

private theorem Returns.split_bind {α β : Type} {b : Body α} {g : α → Body β}
    {frame : BindFrame b g} {q rest : Cursor Generated.signature} {value : β}
    (run : Returns (b.bind g) frame q value rest) :
    match frame with
    | .inl f => ∃ a mid, Returns b f q a mid ∧ Returns (g a) (g a).entry mid value rest
    | .inr ⟨a, f⟩ => Returns (g a) f q value rest := by
  induction run with
  | @done frame q value rest step =>
    cases frame with
    | inl f =>
      rw [bind_step_first] at step
      obtain ⟨⟨op, mid⟩, _, final⟩ := bind_eq_ok step
      cases Result.ok_injective final
    | inr pair =>
      obtain ⟨a, f⟩ := pair
      rw [bind_step_next] at step
      obtain ⟨⟨op, mid⟩, current, final⟩ := bind_eq_ok step
      cases op with
      | inl out => cases Result.ok_injective final; exact .done current
      | inr next => cases Result.ok_injective final
  | @more frame next q mid value rest step later ih =>
    cases frame with
    | inl f =>
      rw [bind_step_first] at step
      obtain ⟨⟨op, cursor⟩, current, final⟩ := bind_eq_ok step
      cases op with
      | inl a =>
        cases Result.ok_injective final
        exact ⟨a, _, .done current, ih⟩
      | inr f' =>
        cases Result.ok_injective final
        obtain ⟨a, nextCursor, first, second⟩ := ih
        exact ⟨a, nextCursor, .more current first, second⟩
    | inr pair =>
      obtain ⟨a, f⟩ := pair
      rw [bind_step_next] at step
      obtain ⟨⟨op, cursor⟩, current, final⟩ := bind_eq_ok step
      cases op with
      | inl out => cases Result.ok_injective final
      | inr f' =>
        cases Result.ok_injective final
        exact .more current ih

/-- Returning a composed body agrees with the consuming core bind, including
the intermediate cursor and the exact unused suffix. -/
theorem Body.bind_eval_ok_iff {α β : Type} (b : Body α) (g : α → Body β)
    {q rest : Cursor Generated.signature} {value : β} :
    (b.bind g).eval (b.bind g).entry q = ok (value, rest) ↔
      bindCore (b.eval b.entry) (fun a => (g a).eval (g a).entry) q = ok (value, rest) := by
  constructor
  · intro evaluated
    obtain ⟨_, _, first, second⟩ := (eval_returns _ _ _ _ _ evaluated).split_bind
    rw [bindCore, first.eval, bind_ok]
    exact second.eval
  · intro evaluated
    obtain ⟨⟨a, mid⟩, first, second⟩ := bind_eq_ok evaluated
    exact ((eval_returns _ _ _ _ _ first).in_first (eval_returns (g a) _ _ _ _ second)).eval

/-- The typed body and consuming equation return the same value and suffix
on each successful execution. -/
def Body.MatchesCore {α : Type} (b : Body α) (core : Core Generated.signature α) : Prop :=
  ∀ q value rest, b.eval b.entry q = ok (value, rest) ↔ core q = ok (value, rest)

theorem Body.MatchesCore.lift {α : Type} (value : Result α) :
    (Body.lift value).MatchesCore (liftCore value) := by
  intro q out rest
  rw [Body.lift_eval]

theorem Body.MatchesCore.read (k : Generated.Site) (arg : Generated.Arg k) :
    (Body.read k arg).MatchesCore (takeReply (σ := Generated.signature) k arg) := by
  intro q out rest
  rw [Body.read_eval]

theorem Body.MatchesCore.bind {α β : Type} {first : Body α} {next : α → Body β}
    {left : Core Generated.signature α} {right : α → Core Generated.signature β}
    (firstCore : first.MatchesCore left) (nextCore : ∀ a, (next a).MatchesCore (right a)) :
    (first.bind next).MatchesCore (bindCore left right) := by
  intro q value rest
  rw [Body.bind_eval_ok_iff]
  constructor
  · intro run
    obtain ⟨⟨a, mid⟩, front, tail⟩ := bind_eq_ok run
    rw [bindCore, (firstCore q a mid).mp front, bind_ok]
    exact (nextCore a mid value rest).mp tail
  · intro run
    obtain ⟨⟨a, mid⟩, front, tail⟩ := bind_eq_ok run
    rw [bindCore, (firstCore q a mid).mpr front, bind_ok]
    exact (nextCore a mid value rest).mpr tail

/-- Each iteration retains the state it started from and the current frame of that round. -/
def Body.iterate {S R : Type} (round : S → Body (Sum R S)) (start : S) : Body R where
  Frame := (s : S) × (round s).Frame
  entry := ⟨start, (round start).entry⟩
  next := fun ⟨s, f⟩ =>
    ((round s).next f).translate (fun frame => ⟨s, frame⟩) fun
      | .inl out => .done out
      | .inr next => .reduce ⟨next, (round next).entry⟩

private def iterMove {S R : Type} (round : S → Body (Sum R S)) (s : S) :
    Sum (Sum R S) (round s).Frame → Sum R ((t : S) × (round t).Frame)
  | .inl (.inl out) => .inl out
  | .inl (.inr next) => .inr ⟨next, (round next).entry⟩
  | .inr f => .inr ⟨s, f⟩

private theorem iterate_step {S R : Type} (round : S → Body (Sum R S)) (start s : S)
    (f : (round s).Frame) (q : Cursor Generated.signature) :
    (Body.iterate round start).step ⟨s, f⟩ q = (do
      let (op, rest) ← (round s).step f q
      ok (iterMove round s op, rest)) := by
  unfold Body.step Body.iterate
  dsimp only
  cases (round s).next f <;> simp [Next.translate, iterMove, pureCore, bindCore, bind_ok, Function.comp_def]
  case read k arg resume =>
    apply congrArg (Std.bind (takeReply (σ := Generated.signature) k arg q))
    funext ⟨v, rest⟩
    change _ = Std.bind (ok _) _
    rw [bind_ok]
    rfl
  case done action => cases action <;> rfl

private theorem Returns.iterate_round {S R : Type} (round : S → Body (Sum R S)) (start s : S)
    {f : (round s).Frame} {q mid rest} {action : Sum R S} {out : R}
    (first : Returns (round s) f q action mid)
    (later : match action with
      | .inl value => value = out ∧ mid = rest
      | .inr next => Returns (Body.iterate round start) ⟨next, (round next).entry⟩ mid out rest) :
    Returns (Body.iterate round start) ⟨s, f⟩ q out rest := by
  induction first with
  | done step =>
    rename_i f q action mid
    cases action with
    | inl value =>
      obtain ⟨rfl, rfl⟩ := later
      exact .done (by rw [iterate_step, step, bind_ok]; rfl)
    | inr next => exact .more (by rw [iterate_step, step, bind_ok]; rfl) later
  | @more f next q mid action tail step _ ih =>
    apply Returns.more (by rw [iterate_step, step, bind_ok]; rfl)
    cases action <;> exact ih later

private theorem Returns.iterate_split {S R : Type} (round : S → Body (Sum R S)) (start : S)
    (core : S → Core Generated.signature (Sum R S)) (agrees : ∀ s, (round s).MatchesCore (core s))
    {pair : (Body.iterate round start).Frame} {q out rest}
    (run : Returns (Body.iterate round start) pair q out rest) :
    ∃ action mid, Returns (round pair.1) pair.2 q action mid ∧
      (match action with
      | .inl value => ok (value, mid)
      | .inr next => repeatCore core next mid) = ok (out, rest) := by
  induction run with
  | @done pair q out rest step =>
    obtain ⟨s, f⟩ := pair
    rw [iterate_step] at step
    obtain ⟨⟨op, cursor⟩, front, last⟩ := bind_eq_ok step
    cases op with
    | inr f => cases Result.ok_injective last
    | inl action =>
      cases action with
      | inr next => cases Result.ok_injective last
      | inl value =>
        cases Result.ok_injective last
        exact ⟨_, _, .done front, rfl⟩
  | @more pair next q mid out rest step _ ih =>
    obtain ⟨s, f⟩ := pair
    rw [iterate_step] at step
    obtain ⟨⟨op, cursor⟩, front, last⟩ := bind_eq_ok step
    cases op with
    | inr frame =>
      cases Result.ok_injective last
      obtain ⟨action, tail, later, finish⟩ := ih
      exact ⟨_, _, .more front later, finish⟩
    | inl action =>
      cases action with
      | inl value => cases Result.ok_injective last
      | inr state =>
        cases Result.ok_injective last
        obtain ⟨a, tail, later, finish⟩ := ih
        refine ⟨_, _, .done front, ?_⟩
        change repeatCore core state _ = _
        rw [repeatCore, (agrees state _ _ _).1 later.eval, bind_ok]
        exact finish

theorem Body.MatchesCore.iterate {S R : Type} {round : S → Body (Sum R S)}
    {core : S → Core Generated.signature (Sum R S)} (agrees : ∀ s, (round s).MatchesCore (core s))
    (start : S) : (Body.iterate round start).MatchesCore (repeatCore core start) := by
  intro q out rest
  constructor
  · intro run
    obtain ⟨action, mid, front, later⟩ := (eval_returns _ _ _ _ _ run).iterate_split round start core agrees
    rw [repeatCore, (agrees start _ _ _).1 front.eval, bind_ok]
    exact later
  · suffices back : ∀ s q out rest, repeatCore core s q = ok (out, rest) →
        Returns (Body.iterate round start) ⟨s, (round s).entry⟩ q out rest by
      exact fun run => (back start q out rest run).eval
    partial_induct repeatCore
    intro loop ih s q out rest run
    obtain ⟨⟨action, mid⟩, front, later⟩ := bind_eq_ok run
    refine Returns.iterate_round round start s (eval_returns _ _ _ _ _ ((agrees s _ _ _).2 front)) ?_
    cases action with
    | inl value => cases Result.ok_injective later; exact ⟨rfl, rfl⟩
    | inr next => exact ih next mid out rest later

/-- The same compiled source expression supplies a consuming equation and
a typed program that retains its suspended frames. -/
structure BodyImplementation {α : Type} (original : Result α) where
  implementation : Implementation (σ := Generated.signature) Generated.sourceCall original
  body : Body α
  agrees : body.MatchesCore implementation.core

noncomputable def BodyImplementation.lift {α : Type} (original : Result α) : BodyImplementation original :=
  ⟨Implementation.lift original, Body.lift original, .lift original⟩

noncomputable def BodyImplementation.read (site : Generated.Site) (arg : Generated.Arg site) :
    BodyImplementation (Generated.sourceCall site arg) :=
  ⟨Implementation.read (σ := Generated.signature) (call := Generated.sourceCall) site arg,
    Body.read site arg, .read site arg⟩

noncomputable def BodyImplementation.bind {α β : Type} {first : Result α} {next : α → Result β}
    (f : BodyImplementation first) (g : ∀ a, BodyImplementation (next a)) :
    BodyImplementation (first >>= next) :=
  ⟨f.implementation.bind (fun a => (g a).implementation),
    f.body.bind (fun a => (g a).body), f.agrees.bind (fun a => (g a).agrees)⟩

/-- Compile repeated rounds when the extracted loop and the rounds have the same returns. -/
noncomputable def BodyImplementation.iterate {S R : Type} {step : S → Result (Sum R S)}
    (round : ∀ s, BodyImplementation (step s)) (start : S) {original : Result R}
    (returns : ∀ out, original = ok out ↔ repeatSource step start = ok out) :
    BodyImplementation original := by
  let body := Body.iterate (fun s => (round s).body) start
  have fact := repeat_factors (fun s => (round s).implementation.factors) start
  refine ⟨⟨_, ⟨fun out h => fact.replay out ((returns out).1 h), ?_⟩⟩,
    body, Body.MatchesCore.iterate (fun s => (round s).agrees) start⟩
  intro q out rest h
  obtain ⟨used, consumed, recover⟩ := fact.recover q out rest h
  exact ⟨used, consumed, fun m => (returns out).2 (recover m)⟩

end Leap.Host.Occurrence
