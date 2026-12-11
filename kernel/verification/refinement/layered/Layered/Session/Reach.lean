import Layered.Session.Views
import Layered.Check.InputPrefix
import Layered.Check.StorePool
import Layered.Check.EntryPhysCore
import Layered.Check.VerdictProvenance
import Layered.Check.WorkerCalls
import Layered.Check.CheckSoundness
import Layered.Check.TermStep
import Layered.Check.DeclDerivesCert
import Layered.Check.NdjsonDeps
import Layered.Check.Transaction
import LeapRefinement.Session.Invariant

/-!
# The cut, frames and job records of a session input

The per-call shapes the stateful layer reuses: the dependency closure of a cut (`RowsClosed`), a check's readiness against a cut (`Ready`), the reading of a cut at an input (`CutReach`), a saved frame (`SavedFrame`), and a queued or joined job's record (`JobOf`, `JoinedOK`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.SessionTheory Leap.Refinement.Terms
open Layered.Check Layered.Nbe Layered.Nbe.Physical Layered.Terms Leap.Refinement.Levels

namespace Layered.Session

/-! ### Dependency closure of a cut -/

section Closure

variable {H : Type} (index : H → Nat)

def NodeView.children : NodeView H → List H
  | .app f a => [f, a]
  | .lam d b => [d, b]
  | .pi d b => [d, b]
  | .letE t v b => [t, v, b]
  | .proj _ _ x => [x]
  | _ => []

/-- Node slot `e` is `root` or lies below it in `c`. -/
inductive Below (c : Cells H) (root : H) : H → Prop
  | root : Below c root root
  | child {e : H} {nd : NodeView H} {x : H} :
      Below c root e → c.node (index e) = some nd → x ∈ NodeView.children nd → Below c root x

/-- The term slots of a row that a check can enter: its type; its body when it is a definition; each rule's right-hand side when it is a recursor. -/
def RowView.termRoots (r : RowView H) : List H :=
  r.ty :: match r.kind with
    | .definition v _ => [v]
    | .recursor _ _ _ _ rules _ _ => rules.map (·.rhs)
    | _ => []

/-- The name slots a row mentions, read in `c`: the constants and projection owners below its term slots, and its block metadata. -/
def RowView.mentions (c : Cells H) (r : RowView H) (s : H) : Prop :=
  (∃ root ∈ RowView.termRoots r, ∃ e, Below index c root e ∧
    ((∃ ls, c.node (index e) = some (.const s ls)) ∨ (∃ i x, c.node (index e) = some (.proj s i x)))) ∨
  (match r.kind with
   | .former _ _ ctors _ _ _ all _ _ => s ∈ ctors ∨ s ∈ all
   | .ctor parent _ _ => s = parent
   | .recursor _ _ _ _ rules _ parent => s = parent ∨ ∃ ru ∈ rules, s = ru.ctor
   | _ => False)

/-- Every node slot below the row's term slots is occupied in `c`. -/
def RowView.treeIn (c : Cells H) (r : RowView H) : Prop :=
  ∀ root ∈ RowView.termRoots r, ∀ e, Below index c root e → ∃ nd, c.node (index e) = some nd

def RowView.hasNatLit (c : Cells H) (r : RowView H) : Prop :=
  ∃ root ∈ RowView.termRoots r, ∃ e k, Below index c root e ∧ c.node (index e) = some (.natLit k)

def RowView.hasStrLit (c : Cells H) (r : RowView H) : Prop :=
  ∃ root ∈ RowView.termRoots r, ∃ e text, Below index c root e ∧ c.node (index e) = some (.strLit text)

/-- Every row's terms lie in its own cells, mention only names of rows of the cut, and a row with a literal has the literal's support rows in the cut. -/
def RowsClosed (h : Cut H) : Prop :=
  ∀ r ∈ h.rows index, RowView.treeIn index r.cells r.row ∧
    (∀ s, RowView.mentions index r.cells r.row s → ∃ r' ∈ h.rows index, decodeName index r.cells s = some r'.name) ∧
    (RowView.hasNatLit index r.cells r.row → ∀ nm ∈ natLitNames, ∃ r' ∈ h.rows index, r'.name = nm) ∧
    (RowView.hasStrLit index r.cells r.row → ∀ nm ∈ strLitNames, ∃ r' ∈ h.rows index, r'.name = nm)

end Closure

/-! ### Rows of the physical world against rows of a cut -/

/-- The four fields a check reads of a row. -/
structure InfoView where
  params : List U32
  ty : U32
  kind : KindView U32
  unsafeFlag : Bool
  partialFlag : Bool

def viewRow (d : DeclInfo) : InfoView := ⟨d.params, d.ty, kindV d.kind, d.unsafe_, d.partial_⟩

def RowView.toInfo (r : RowView U32) : InfoView := ⟨r.params, r.ty, r.kind, r.unsafeFlag, r.partialFlag⟩

/-- The cells a check reads. -/
noncomputable def captureCheck (t : term.Terms) (ev : env.Environment) : CapturedArenas :=
  ⟨arenaLen ev.name_keys, arenaLen t.u.levels, termLen t.scope,
    arenaCell ev.name_keys, arenaCell t.u.levels, termCell t.scope⟩

/-- A check of a physical world against a cut: the cut's rows are the physical rows at their names, the check reaches only the cut's safe rows, and the context's spellings name the cut's rows. -/
structure Ready (h : Cut U32) (a : CapturedArenas) (Wp : Layered.Nbe.World) (g : GenContextC) (K : U32 → Prop) :
    Prop where
  cellsLe : ∀ r ∈ h.rows index, CellsLe r.cells (av a)
  canon : ∀ s s' nm, decodeName index (av a) s = some nm → decodeName index (av a) s' = some nm → s = s'
  nodeEq : ∀ e nd, Wp.node e = some nd ↔ a.nodes e.val = some nd
  srcLevel : ∀ l u, Wp.srcLevel l = some u → a.levels l.val = some u
  levelEval : ∀ l v, Wp.level l = some v → Layered.Nbe.RawUnivEval a.levels l v
  rowAt : ∀ r ∈ h.rows index, ∀ s, decodeName index (av a) s = some r.name →
    ∃ d, Wp.decl s = some d ∧ viewRow d = RowView.toInfo r.row
  footIn : ∀ n d, CFootprint Wp g K n → Wp.decl n = some d → d.Safe →
    ∃ r ∈ h.rows index, r.safeRecord = true ∧ decodeName index (av a) n = some r.name
  spellName : ∀ sp ∈ fixedSpellings, ∀ n, g.resolve sp = some n → (∃ d, Wp.decl n = some d) →
    decodeName index (av a) n = some sp
  spellIn : ∀ sp ∈ fixedSpellings, ∀ n, g.resolve sp = some n → (∃ d, Wp.decl n = some d) →
    ∃ r ∈ h.rows index, decodeName index (av a) n = some r.name
  spellAll : ∀ sp ∈ fixedSpellings, ∀ r ∈ h.rows index, r.name = sp → r.safeRecord = true →
    ∃ n, g.resolve sp = some n ∧ decodeName index (av a) n = some sp
  known : GenKnownMatch Wp g

/-! ### Cuts, frames and queues -/

/-- The cut of an input whose catalogue is exactly its rows. -/
structure CutReach (H : HistoryCut) (Q : List SubmittedRecord) (inp : parse.Input) : Prop where
  wf : CutWF index (v (H.appendSubmitted Q))
  closed : ∀ pre tail, Q = pre ++ tail → RowsClosed index (v (H.appendSubmitted pre))
  /-- Every row's own cells are cells of the input. -/
  cells : ∀ r ∈ (v (H.appendSubmitted Q)).rows index, CellsLe r.cells (av (captureArenas inp))

structure SavedFrame where
  fr : FrameState
  /-- The input the `checkpoint` call returned. -/
  inpC : parse.Input
  /-- The checkpoint value that call returned. -/
  cp : parse.transaction.Checkpoint
  /-- The environment journal's snapshot. -/
  e0 : env.Environment
  rowsC : U32 → Option env.Decl

/-- Unmarking the nodes logged since the frame's checkpoint gives the dependency memo the frame saved. -/
def DepUndoOK (inp : parse.Input) (s : SavedFrame) : Prop :=
  s.cp.dependency_undo.val ≤ inp.dependency_undo.val.length ∧
  ∀ j : Nat, memoFlag s.inpC.dependencies j =
    (memoFlag inp.dependencies j && !(inp.dependency_undo.val.drop s.cp.dependency_undo.val).any (fun e => e.val == j))

/-- A record queues a checker job when it is a safe axiom, definition, theorem or opaque declaration. -/
def _root_.Leap.EndStatement.SubmittedRecord.isJob (q : SubmittedRecord) : Bool :=
  q.captured.submittedSafe && match q.captured.decl with
    | .Axiom _ _ | .Definition _ _ _ _ | .Theorem _ _ | .Opaque _ _ _ => true
    | _ => false

def jobBody : declaration.Declaration → Option U32 × Bool
  | .Definition _ v _ _ => (some v, false)
  | .Theorem _ v => (some v, true)
  | .Opaque _ v _ => (some v, false)
  | _ => (none, false)

structure JobSlot where
  /-- The position of the record in the queue. -/
  idx : Nat
  q : SubmittedRecord
  job : parse.Job

def viewPhysicalSignature (d : env.Decl) : SignatureView U32 := ⟨d.«name», d.params.val, d.ty⟩

structure JobOf (H : HistoryCut) (Q : List SubmittedRecord) (inp : parse.Input) (rows : U32 → Option env.Decl)
    (s : JobSlot) : Prop where
  slot : Q[s.idx]? = some s.q
  isJob : s.q.isJob = true
  row : s.q.rows.rows = [(s.job.decl.«name», s.job.decl)] ∧ rows s.job.decl.«name» = some s.job.decl
  safe : s.job.decl.unsafe_ = false ∧ s.job.decl.«partial» = false
  params : s.job.decl.params.val.Nodup
  /-- `Input::install` validated the job's name against its record before queueing it. -/
  «name» : ConstNameOK index (qv s.q) (viewPhysicalSignature s.job.decl)
  body : (s.job.value, s.job.theorem) = jobBody s.q.captured.decl
  dead : s.job.context.live = false ∧ s.job.context.generation.val ≤ inp.generations.val
  known : KnownResolutions inp.env s.job.context s.job.context.known
  env : EnvOK inp.t inp.env s.job.context rows
  /-- The job's type and submitted value are closed terms of the input, theorem and opaque bodies included. -/
  closed : TermClosed inp.t s.job.decl.ty ∧ ∀ e ∈ s.job.value.toList, TermClosed inp.t e
  dependencies : ∀ e ∈ s.job.decl.ty :: s.job.value.toList, ∀ n,
    (∃ x, Below index (av s.q.captured.preArenas) e x ∧
      ((∃ ls, (av s.q.captured.preArenas).node (index x) = some (.const n ls)) ∨
       (∃ i a, (av s.q.captured.preArenas).node (index x) = some (.proj n i a)))) →
      ∃ r ∈ (v (H.appendSubmitted (Q.take s.idx))).rows index,
        decodeName index (av s.q.captured.preArenas) n = some r.name
  /-- The stored context resolves a kernel spelling exactly to the row of that name installed before the job's row. -/
  spell : ∀ text, SpellingText text → ∀ n,
    synthetic.resolve inp.env s.job.context text = Result.ok (some n) ↔
      arenaCell inp.env.names n.val = some text ∧
      ∃ r ∈ (v (H.appendSubmitted (Q.take s.idx))).rows index,
        decodeName index (av s.q.captured.preArenas) n = some r.name

structure JoinedJob extends JobSlot where
  t : term.Terms
  ev : env.Environment
  Wp : Layered.Nbe.World
  g : GenContextC
  capture : CapturedArenas

structure JoinedOK (H : HistoryCut) (Q : List SubmittedRecord) (j : JoinedJob) : Prop where
  world : j.Wp = staticWorld j.t j.ev j.job.context j.job.context.known
  captured : j.capture = captureCheck j.t j.ev
  wf : StoreOK j.t.u.levels j.t.scope ∧ LevelArenaWF j.t.u.levels ∧ InstOK j.t
  env : ∃ rows, EnvOK j.t j.ev j.job.context rows
  display : FlushNameTablesOK j.ev
  known : KnownResolutions j.ev j.job.context j.job.context.known
  «name» : ConstNameOK index (qv j.q) (viewPhysicalSignature j.job.decl)
  cert : DeclDerivesCert j.Wp j.job.decl j.job.value j.job.theorem
  ready : Ready (v (H.appendSubmitted (Q.take j.idx))) j.capture j.Wp j.g
    (DeclInputNames j.Wp j.job.decl j.job.value)

def jobRecords (Q : List SubmittedRecord) : List (Nat × SubmittedRecord) :=
  (Q.zipIdx.filter fun (q, _) => q.isJob).map fun (q, i) => (i, q)

end Layered.Session
