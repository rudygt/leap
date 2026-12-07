module

public import LeapRefinement.Host.ResourceReplay

/-! Typed runtime snapshots and per-activation bind histories at a public boundary. -/

@[expose] public section

namespace Leap.Host.Occurrence

/-- An activation retains its entry operands. The instruction ticket is distinct
from the public or worker activation to which its return is projected. -/
inductive Entry (A : ABI) where
  | abi (call : A.Call) (args : A.Args call)
  | site (k : Generated.Site) (arg : Generated.Arg k)
  | work (capture : WorkerClosure)

def Entry.Return {A} : Entry A → Type
  | .abi c args => (ret : A.Return c) × A.Writeback c args ret
  | .site k _ => Generated.Reply k
  | .work _ => WorkerValue × Bool

/-- Per-entry code is fixed by the extraction and the ABI specialization. An
observed ABI return is packed with its writeback into the generated result. -/
structure EntryCode {A : ABI} (e : Entry A) where
  Output : Type
  body : Body Output
  pack : e.Return → Output

abbrev CodeTable (A : ABI) := (e : Entry A) → EntryCode e

inductive Bracket (A : ABI) (p : Nat) where
  | callerDrop
  | enter (call : A.Call) (args : A.Args call)
  | leave (call : A.Call) (args : A.Args call) (ret : A.Return call)
      (out : A.Writeback call args ret)
  | beginSite (ticket : ResourceId p .invocation) (site : Generated.Site) (arg : Generated.Arg site)
  | returnSite (reply : ReplyAt Generated.signature)
  | draw (ticket : ResourceId p .invocation) (arg : Generated.Arg DrawSite) (answer : Option UInt64)

def Label.bracket {A p} (l : Label A p) : Option (Bracket A p) :=
  match l.observation with
  | .dropPublic _ => some .callerDrop
  | .enterABI c a => some (.enter c a)
  | .leaveABI c a r out => some (.leave c a r out)
  | .beginSite t k a => some (.beginSite t k a)
  | .returnSite r => some (.returnSite r)
  | .draw t a answer => some (.draw t a answer)
  | .worker .. | .pushScope .. | .popScope .. | .bindPool .. | .flagWrite .. | .poll .. => none

/-- The typed input consumed by the draw leaf at its atomic operation. These are the
body interpreter's read and resume for one physical label. -/
def drawInputs {p} (t : ResourceId p .invocation) (arg : Generated.Arg DrawSite) (answer : Option UInt64) :
    List BindEvent :=
  [.enter t.serial DrawSite arg, .leave ⟨DrawSite, arg, answer.map (fun x => ⟨x.toBitVec⟩), t.serial⟩]

def isResourceSite : Generated.Site → Bool
  | .draw_parse_transaction_Input_checkpoint | .declaring_parse_Input_install
  | .pass_check_check_declaration_loop => true
  | _ => false

def Entry.resourceLeaf {A} : Entry A → Bool
  | .site k _ => isResourceSite k
  | _ => false

/-- At their return, declaring reads the lane's limits and pass selects the initial
token for an attempt. A draw has already consumed its counter observation. -/
def returnInputs (r : ReplyAt Generated.signature) : List BindEvent :=
  match r.site with
  | .declaring_parse_Input_install | .pass_check_check_declaration_loop => [.enter r.ticket r.site r.arg, .leave r]
  | _ => []

def bracketInputs {A p} (leaf : Bool) (who emitter : Activation p) : Option (Bracket A p) → List BindEvent
  | some (.beginSite t k a) => if emitter = who then [.enter t.serial k a] else []
  | some (.returnSite r) =>
    if emitter = who then [.leave r]
    else if leaf && decide (⟨emitter.lane, ⟨r.ticket⟩⟩ = who) then returnInputs r else []
  | some (.draw t a v) => if leaf && decide (⟨emitter.lane, t⟩ = who) then drawInputs t a v else []
  | _ => []

/-- Generated entries consume their children's binds. A resource leaf consumes its own
physical observations, addressed to its lane and ticket. -/
def Entry.events {A p} (e : Entry A) (who : Activation p) (labels : List (Label A p)) : List BindEvent :=
  if e.resourceLeaf then labels.flatMap (fun l => bracketInputs true who l.activation l.bracket)
  else bindEvents who labels

def Entry.cursor {A p} (e : Entry A) (who : Activation p) (labels : List (Label A p)) :
    Cursor Generated.signature :=
  if e.resourceLeaf then (e.events who labels).filterMap BindEvent.reply else cursorFor who labels

structure Saved {A : ABI} (code : CodeTable A) (p : Nat) where
  activation : Activation p
  parent : Option (Activation p)
  entry : Entry A
  frame : CursorState (code entry).body.Frame

structure Resources {A : ABI} (code : CodeTable A) (p : Nat) where
  «public» : A.State
  cells : CellState p
  /-- The most recent live activation is first on its lane. -/
  stack : ResourceId p .lane → List (Saved code p)
  nextTicket : Nat

structure Runtime {A : ABI} (code : CodeTable A) (p : Nat) where
  base : Resources code p
  now : Resources code p
  log : List (Label A p)
  atom : AtomicExecution p

/-- A completed body's raw return is checked at the actual entry, on the full
instruction projection for its lane and ticket. -/
def FinishedAt {A p} (code : CodeTable A) (owner : Activation p) (e : Entry A)
    (r : e.Return) (inner : List (Label A p)) : Prop :=
  (code e).body.finished (e.events owner inner) ((code e).pack r)

def SuspendedAt {A p} {code : CodeTable A} (saved : Saved code p) (inner : List (Label A p)) : Prop :=
  BodyPrefix (code saved.entry).body (.running (code saved.entry).body.entry)
    (saved.entry.events saved.activation inner) saved.frame

theorem FinishedAt.eval {A p} {code : CodeTable A} {owner : Activation p}
    {e : Entry A} {r : e.Return} {inner : List (Label A p)}
    (h : FinishedAt code owner e r inner) (suffix : Cursor Generated.signature) :
    (code e).body.eval (code e).body.entry (e.cursor owner inner ++ suffix) =
      .ok ((code e).pack r, suffix) := by
  have run := Body.finished_eval h suffix
  cases leaf : e.resourceLeaf <;> simpa [Entry.cursor, Entry.events, leaf, bindEvents_replies] using run

end Leap.Host.Occurrence
