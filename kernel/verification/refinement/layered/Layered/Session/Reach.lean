import Layered.Session.Views
import Layered.Check.StorePool
import Layered.Check.EntryPhysCore
import Layered.Check.VerdictProvenance
import Layered.Check.WorkerCertificate
import Layered.Check.NdjsonDeps
import Layered.Check.Transaction
import LeapRefinement.Session.Invariant

/-!
# What a reachable prefix carries

`SessionReach` adds to the skeleton's `SessionInv` one `InputReach` per live input: the physical core, the open frames with their saved checkpoint inputs, and on an unpoisoned input the readiness of its cut and queue: the settled cut's well-formedness and closure, the job records in their three queue segments with their stored contexts and joined certificates, the dispatched batch's snapshot, the inline receipts of quotients and blocks, and the verdict provenance of the pooled stores.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.SessionTheory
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
  ⟨arenaLen ev.name_keys, arenaLen t.u.levels, arenaLen t.scope.nodes,
    arenaCell ev.name_keys, arenaCell t.u.levels, arenaCell t.scope.nodes⟩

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

def TermsPrefix (a b : term.Terms) : Prop :=
  arenaVals a.scope.nodes <+: arenaVals b.scope.nodes ∧ arenaVals a.scope.«meta» <+: arenaVals b.scope.«meta» ∧
    arenaVals a.u.levels <+: arenaVals b.u.levels

/-- A saved frame, `below` frames older than it. -/
structure FrameReach (p : RustPrefix) (iid : InputId) (below : Nat) (s : SavedFrame) : Prop where
  event : ∃ spre spost sobs,
    p[s.fr.eventIdx]? = some ⟨.checkpoint iid, spre, .Ok s.fr.tokenId, spost, sobs⟩ ∧
    spost.inputs iid = some s.inpC ∧ spost.tokens s.fr.tokenId = some s.cp
  core : InputCore s.inpC s.rowsC (below + 1)
  cut : CutReach s.fr.cut List.nil s.inpC
  live : EnvOK s.inpC.t s.inpC.env synthetic.Context.LIVE s.rowsC
  idle : s.inpC.jobs.val = [] ∧ s.inpC.pending.val = [] ∧ s.inpC.pending_batch = none ∧
    s.inpC.transaction_failed = false ∧ s.inpC.env.checking_cache = none
  phys : EntryPhys s.inpC ∧ s.inpC.defer_submit = false
  owner : s.inpC.transaction = some s.cp.owner
  terms : term.Terms.checkpoint s.inpC.t = Result.ok s.cp.terms
  names : s.cp.names.val = arenaLen s.inpC.env.names
  agrees : EnvAgrees s.inpC.env s.e0
  literals : LiteralAdmission s.inpC
  stringFlag : s.cp.string_package = s.inpC.string_package
  memoLen : s.cp.dependencies.val = s.inpC.dependencies.len.val
  /-- The base verdicts are keyed receipts at the checkpoint, where an owned rollback restores the input. -/
  baseHolder : HolderOK s.inpC.t s.inpC.env s.inpC.base_verdicts.1 s.inpC.base_verdicts.2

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

/-- `text` is an entry of the extracted `synthetic.SPELLINGS`. -/
def SpellingText (text : Str) : Prop := ∃ i : Nat, synthetic.SPELLINGS.val[i]? = some text

structure JobOf (H : HistoryCut) (Q : List SubmittedRecord) (inp : parse.Input) (rows : U32 → Option env.Decl)
    (s : JobSlot) : Prop where
  slot : Q[s.idx]? = some s.q
  isJob : s.q.isJob = true
  row : s.q.rows.rows = [(s.job.decl.«name», s.job.decl)] ∧ rows s.job.decl.«name» = some s.job.decl
  safe : s.job.decl.unsafe_ = false ∧ s.job.decl.«partial» = false
  params : s.job.decl.params.val.Nodup
  body : (s.job.value, s.job.theorem) = jobBody s.q.captured.decl
  dead : s.job.context.live = false ∧ s.job.context.generation.val ≤ inp.generations.val
  known : KnownResolutions inp.env s.job.context s.job.context.known
  env : EnvOK inp.t inp.env s.job.context rows
  /-- The job's type and submitted value are closed terms of the input, theorem and opaque bodies included. -/
  closed : TermClosed inp.t s.job.decl.ty ∧ ∀ e ∈ s.job.value.toList, TermClosed inp.t e
  /-- The job's type and submitted value lie in the cells captured before its submission: `captured.preArenas` is
  the capture of the declaring event's input, whose term store gives every node below a handle in range
  (`ArenasOK.decodes`). The store does not order a node's children below it, so this is not a consequence of
  `closed` at a later input. -/
  tree : ∀ e ∈ s.job.decl.ty :: s.job.value.toList, ∀ x, Below index (av s.q.captured.preArenas) e x →
    ∃ nd, (av s.q.captured.preArenas).node (index x) = some nd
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

def viewPhysicalSignature (d : env.Decl) : SignatureView U32 := ⟨d.«name», d.params.val, d.ty⟩

structure JoinedOK (H : HistoryCut) (Q : List SubmittedRecord) (j : JoinedJob) : Prop where
  world : j.Wp = staticWorld j.t j.ev j.job.context j.job.context.known
  captured : j.capture = captureCheck j.t j.ev
  wf : StoreOK j.t.u.levels j.t.scope ∧ LevelArenaWF j.t.u.levels ∧ InstOK j.t
  env : ∃ rows, EnvOK j.t j.ev j.job.context rows
  display : FlushNameTablesOK j.ev
  known : KnownResolutions j.ev j.job.context j.job.context.known
  validated : ∃ t₀ t₁, builtins.validate t₀ j.ev j.job.context j.job.decl = Result.ok (.Ok (), t₁)
  «name» : ConstNameOK index (qv j.q) (viewPhysicalSignature j.job.decl)
  cert : DeclDerivesCert j.Wp j.job.decl j.job.value j.job.theorem
  ready : Ready (v (H.appendSubmitted (Q.take j.idx))) j.capture j.Wp j.g
    (DeclInputNames j.Wp j.job.decl j.job.value)

/-- The returned dispatch that created the pending batch, kept as the call itself. -/
structure DispatchGhost where
  pre : parse.Input
  post : parse.Input
  budget : Usize
  pb : parse.PendingBatch

/-- What each worker of the dispatched batch returns when its handle is joined successfully: for every job the worker
covered, a certificate at the input after the dispatch, and the job passed `builtins::validate` at the batch's
environment in its context (`check_validated`). This is a statement about the value `Handle::wait` yields, which rests
on the host law that a joined handle returns its closure's result (the pool law of the returned workers,
`ReturnedWorkersAt`), the same law `flush_workers` uses. The validation is at `b.pb.env`, the environment the worker
ran on; the certificate is at `b.post.env`, the input's own environment, which agrees with `b.pb.env` on the
declaration map, the name map and the name cells (`submit_jobs_ok`), so at the job's dead context the two static worlds
coincide (`staticWorld_congr_env_cells`) and the certificate reads at either. The store the worker returns is
`InputReady.returned`. -/
def DispatchResults (b : DispatchGhost) : Prop :=
  ∀ d ∈ b.post.pending.val, ∀ s lr pan cov,
    d.handle.wait = Result.ok (.Ok (.Ok (), s, lr, pan, cov)) →
    ∀ r ∈ cov.val, ∀ p : Nat, r.1.val ≤ p → p < r.2.val →
      ∃ idx job, b.pb.order.val[p]? = some idx ∧ b.pb.jobs.val[idx.val]? = some job ∧
        DeclDerivesCert (staticWorld b.post.t b.post.env job.context job.context.known) job.decl job.value job.theorem ∧
        ∃ t₀ t₁, builtins.validate t₀ b.pb.env job.context job.decl = Result.ok (.Ok (), t₁)

structure BatchReach (H : HistoryCut) (Q : List SubmittedRecord) (inp : parse.Input) (b : DispatchGhost)
    (mid : List JobSlot) : Prop where
  call : parse.Input.submit_jobs b.pre b.budget = Result.ok (.Ok (), b.post)
  origin : DeclsClosed b.post.t b.pb.env
  display : FlushNameTablesOK b.pb.env
  batch : b.post.pending_batch = some b.pb ∧ inp.pending_batch = some b.pb ∧ inp.pending = b.post.pending
  jobs : b.pb.jobs.val = mid.map (·.job)
  entry : ∃ rows₀ k₀, InputCore b.pre rows₀ k₀ ∧
    (∀ s ∈ mid, JobOf H Q b.pre rows₀ s) ∧
    /- The queue at the dispatch, a prefix of `Q`: the batch's cut and settled catalogue at `b.pre`, where
    `JobOf.ready` applies to the batch's jobs (`JobOf.prefix`). While a batch is in flight `H` stays and `Q` only
    grows: `declare` appends to it, and `flush`, `checkpoint` and `commit` flush and `rollback` finishes before they
    change `H` or `Q`, which settles the batch. -/
    (∃ Q₀, Q₀ <+: Q ∧ (∀ s ∈ mid, s.idx < Q₀.length) ∧ CutReach H Q₀ b.pre ∧
      PhysicalCatalogueEq b.pre (cutInstalledEntries (H.appendSubmitted Q₀))) ∧
    (∀ st ∈ b.pre.stores.val, StorePoolEntryOK b.pre rows₀ st) ∧
    (∀ st ∈ inp.stores.val, StorePoolEntryOK b.pre rows₀ st) ∧
    DispatchResults b
  /-- Since the dispatch the input only grew. -/
  terms : TermsPrefix b.post.t inp.t
  names : NamesPrefix b.post.env inp.env
  kept : MapKeeps b.post inp
  /-- The stores handed to the batch's workers, at the dispatch terms and snapshot. -/
  verdicts : ∀ s ∈ b.pre.stores.val, HolderOK b.post.t b.pb.env s.verdict_known s.native
  /-- The stores still in the owner's pool, at the same dispatch terms and snapshot. -/
  poolAtBatch : ∀ s ∈ inp.stores.val, HolderOK b.post.t b.pb.env s.verdict_known s.native

structure ReachData where
  rows : U32 → Option env.Decl
  frames : List SavedFrame
  joined : List JoinedJob
  mid : List JobSlot
  last : List JobSlot
  batch : Option DispatchGhost

def jobRecords (Q : List SubmittedRecord) : List (Nat × SubmittedRecord) :=
  (Q.zipIdx.filter fun (q, _) => q.isJob).map fun (q, i) => (i, q)

/-- The cached context, when no refresh is due, resolves the kernel spellings as the input does now (`Input::context`, `parse/views.rs:804-818`). -/
def CachedContextOK (inp : parse.Input) : Prop :=
  KnownResolutions inp.env inp.context inp.context.known ∧
  inp.context.live = false ∧ inp.context.generation.val ≤ inp.generations.val ∧
  (inp.context_reset = false →
   inp.context_source = (inp.env.synthetic_installs, inp.views.current, inp.views.generation) →
   ∀ text, SpellingText text → ∀ o, parse.views.Input.spelling inp text = Result.ok o →
     synthetic.resolve inp.env inp.context text = Result.ok o)

structure InputReady (fullInd : Bool) (ij : InputJournal) (inp : parse.Input) (d : ReachData) : Prop where
  cut : CutReach ij.H ij.Q inp
  live : EnvOK inp.t inp.env synthetic.Context.LIVE d.rows
  phys : EntryPhys inp
  literals : LiteralAdmission inp
  defer : inp.defer_submit = false
  cached : CachedContextOK inp
  /-- The job records of the queue, in order, are the joined jobs, then the pending batch's, then the waiting ones. -/
  slots : (d.joined.map (·.toJobSlot) ++ d.mid ++ d.last).map (fun s => (s.idx, s.q)) = jobRecords ij.Q
  jobOf : ∀ s ∈ d.joined.map (·.toJobSlot) ++ d.mid ++ d.last, JobOf ij.H ij.Q inp d.rows s
  joined : ∀ j ∈ d.joined, JoinedOK ij.H ij.Q j
  waiting : inp.jobs.val = d.last.map (·.job)
  batch : match d.batch with
    | none => inp.pending_batch = none ∧ inp.pending.val = [] ∧ d.mid = []
    | some b => BatchReach ij.H ij.Q inp b d.mid
  /-- Contexts of one generation are one context, among the unjoined jobs and the cached context. -/
  gens : ∀ s ∈ d.mid ++ d.last, ∀ s' ∈ d.mid ++ d.last,
    s.job.context.generation = s'.job.context.generation → s.job.context = s'.job.context
  gensCached : ∀ s ∈ d.mid ++ d.last, s.job.context.generation = inp.context.generation → s.job.context = inp.context
  /-- Inline receipts, each at its own record. -/
  quot : ∀ pre q tail sig kq, ij.Q = pre ++ q :: tail → (qv q).submitted = .quotient sig kq →
    QuotEvidence index (v (ij.H.appendSubmitted pre)) (qv q) sig (quotKind kq)
  block : ∀ pre q tail params types, ij.Q = pre ++ q :: tail → (qv q).submitted = .block params types →
    (qv q).submittedSafe = true → BlockArm index fullInd (v (ij.H.appendSubmitted pre)) (qv q)
  pool : ∀ s ∈ inp.stores.val, StorePoolEntryOK inp d.rows s
  /-- A store a worker of the pending batch hands back when joined is eligible at the input, as the pooled stores are.
  At the dispatch it is the store the worker was handed, or one a job of the batch left at that job's context, whose
  readers are the batch's jobs at the batch's environment (`PoolEligible.batch`) and the cached context if it is that
  context, at the input's environment, which agrees with the batch's on the declaration map, the name map and the name
  cells (`submit_jobs_ok`), so their static worlds coincide (`staticWorld_congr_env_cells`). The calls between the
  dispatch and the join move it as they move the pool's stores. At the settle the batch's jobs stop being readers, so
  the joined store stays eligible in the pool. The calls covered are the session calls; the view calls (`base_owner`,
  `enter_module` with its partial-axiom mask) are not among them, and an alphabet that adds them moves this field
  through them too. -/
  returned : ∀ dd ∈ inp.pending.val, ∀ s lr pan cov,
    dd.handle.wait = Result.ok (.Ok (.Ok (), s, lr, pan, cov)) → StorePoolEntryOK inp d.rows s
  checks : (∀ W' ev', NativeOK W' ⟨inp.checks, ev'⟩ → StoreInv W' Ghost.init inp.checks ev') ∧
    HolderOK inp.t inp.env inp.checks.verdict_known inp.checks.native
  /-- The base verdicts a pool seed starts from are keyed receipts. Within the session calls only `Input::new`
  writes them, empty; a thawed input carries the verdicts recorded at its freeze. -/
  baseHolder : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2

/-- Even on poison, a later owned rollback may join this physical batch and import its error. -/
def FinishReady (inp : parse.Input) : Prop :=
  (inp.pending_batch = none ∧ inp.pending.val = []) ∨
    ∃ (H₀ : HistoryCut) (Q₀ : List SubmittedRecord) (mid₀ : List JobSlot) (b : DispatchGhost),
      BatchReach H₀ Q₀ inp b mid₀

structure InputReach (fullInd : Bool) (p : RustPrefix) (ij : InputJournal) (inp : parse.Input) (d : ReachData) :
    Prop where
  core : InputCore inp d.rows d.frames.length
  finish : FinishReady inp
  frames : d.frames.map (·.fr) = ij.frames
  frame : ∀ i s, d.frames[i]? = some s → FrameReach p ij.iid (d.frames.length - 1 - i) s
  transaction : inp.transaction = d.frames.head?.map (fun s => s.cp.owner)
  parents : ∀ i s, d.frames[i]? = some s → s.cp.parent = d.frames[i+1]?.map (fun older => older.cp.owner)
  journaled : EnvJournaled inp.env (d.frames.reverse.map (·.e0))
  chain : (d.frames.reverse.map (·.inpC.t) ++ [inp.t]).Pairwise TermsPrefix
  depUndo : ∀ s ∈ d.frames, DepUndoOK inp s
  ready : inp.transaction_failed = false → InputReady fullInd ij inp d
  failed : inp.transaction_failed = true → d.joined = [] ∧ d.mid = [] ∧ d.last = [] ∧ d.batch = none

structure SessionReach (fullInd : Bool) (p : RustPrefix) : Prop where
  inv : SessionInv p
  input : ∀ iid ij inp, (journal p).inputs iid = some ij → (endState p).inputs iid = some inp →
    ∃ d, InputReach fullInd p ij inp d

end Layered.Session
