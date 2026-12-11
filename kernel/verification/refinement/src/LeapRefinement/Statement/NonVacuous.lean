module

public import LeapRefinement.Statement.Runs
public import LeapRefinement.Statement.Soundness
public import LeapRefinement.EndStatement.Statement
public import Model.Host
public import LeapRefinement.Host.WorkerProgram

/-!
# Concrete non-vacuity witness decomposition (`NonVacuous (Runs b)`, `kernel-end-statement-leap.md` §1.4 item 0)

Decomposes both concrete witness runs of `NonVacuous (Runs b)` — the 7-call accepting run
(`def D : Type := Prop`, `flush → Ok ()`) and the 5-call rejecting run (`def D : Prop := Prop`,
`flush → Err err`) — directly through `BoundaryReplay` over `Leap.Host.Occurrence` (`BodyEq` +
`RetainedFrame`) via `ExecToSerial` (`Host/Concurrent.lean`), with zero extra premises beyond
`(host : ExtractionAndHostPremises b)`.

Even with `threads = 1` (`workers = 1`), `parse.Input.dispatch_batch` runs a cursor worker through the checking pool
(`Checkers::run`, extracted): the flush creates the task and result channels, starts a checking thread with `spawn` on a
lane the process allocates, sends it the work and receives its outcome. Accordingly, this module builds a serial
runtime on one caller lane (`CallerSerial`) over wildcard-free `QuietCursorOK` (matching `Host/ResourceReplay.lean`'s
`SiteEffect`); the non-flush steps extend it by `callerSerial_snoc_entry`, and the flush steps (`step_flush_good`,
`step_flush_bad`) extend it themselves, with the caller's and the thread's activations replayed together. All
non-flush steps are stated uniformly over `sessionEntryCode` with a `QuietCursorOK` cursor, so they hold identically
whether `str_name`/`level`/`node` use `Body.lift` (`q = []`) or generated cores.
-/

@[expose] public section

namespace Leap.Statement

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Host Leap.Host.Generated Leap.Host.Occurrence

/-! ### Serial replay helpers over `ExecToSerial` -/

/-- Whether a site's leaf return consumes a read of its own (`returnInputs` is nonempty). -/
def siteReadsOnReturn : Generated.Site → Bool
  | .localKeyGet => true
  | _ => false

/-- A wildcard-free replayable cursor of immediate sites (`bodySite k = false`) on a lane with
registered `(h, tls)` that leaves all `CellState` tables unchanged (`t = s`), emits `preds = []`,
is not a checkpoint draw, is not a `OnceLock::get_or_init`, is not a `catch_worker` site, reads the lane's limits
at `DECLARING` and polls only `NEVER`, reading `false` (matching `SiteEffect` in `Host/ResourceReplay.lean:132-240` and `siteEntryCode_finished` in
`Host/SiteCode.lean:100`). -/
def QuietCursorOK {p : Nat} (h : WorkerHeap p) (tls : ThreadLocal p)
    (q : Cursor Generated.signature) : Prop :=
  ∀ r ∈ q,
    match r with
    | ⟨.localKeyGet, k, reply, _⟩ => DeclaringReply tls k reply
    | ⟨.atomicBoolLoad, arg, reply, _⟩ => Flag.ofCell (p := p) arg.1.cell = some .never ∧ reply = false
    | ⟨.exclusive _, arg, reply, _⟩ => ArcReplyOK arg reply
    | ⟨.vecCapacity _, arg, reply, _⟩ => arg.val.length ≤ reply.val
    | ⟨.hintTailCapacity, arg, reply, _⟩ => arg.contents.entries.length ≤ reply.val
    | ⟨.cacheCapacity, arg, reply, _⟩ => arg.contents.entries.length ≤ reply.val
    | ⟨.storeSize, _, _, _⟩ => True
    | ⟨.decodedBytes _, _, _, _⟩ => True
    | ⟨.claim_parse_Shared_Insts_Leap_kernelParseRanges_next_range, _, _, _⟩ => True
    | _ => False

/-- A cursor `q` on a lane with registered `(h, tls)` whose every reply is either an immediate
quiet site (`QuietCursorOK`) or a non-panicking `catch_worker` site whose pinned `siteEntryCode`
evaluates to the exact returned value on an inner immediate `QuietCursorOK` cursor. -/
def QuietCatchCursorOK {p : Nat} (h : WorkerHeap p) (tls : ThreadLocal p)
    (q : Cursor Generated.signature) : Prop :=
  ∀ r ∈ q,
    QuietCursorOK h tls (List.cons r List.nil) ∨
    ∃ (k : Generated.Site) (a : Generated.Arg k) (v : Generated.Reply k) (t : Nat)
      (qIn : Cursor Generated.signature),
      r = ⟨k, a, v, t⟩ ∧
      (k = .catchWorker_parse_worker_entry_0 ∨
       k = .catchWorker_parse_worker_entry_1 ∨
       k = .catchWorker_parse_Input_recheck_0) ∧
      isCatchErr r = false ∧
      (siteEntryCode (A := sessionABI) k a).body.eval
        (siteEntryCode (A := sessionABI) k a).body.entry qIn =
        Result.ok ((siteEntryCode (A := sessionABI) k a).pack v, []) ∧
      QuietCursorOK h tls qIn

/-- Every immediate quiet cursor is also a quiet catch-bearing cursor. -/
theorem QuietCursorOK.toCatch {p : Nat} {h : WorkerHeap p} {tls : ThreadLocal p}
    {q : Cursor Generated.signature} (hq : QuietCursorOK h tls q) :
    QuietCatchCursorOK h tls q :=
  fun r hr => .inl fun r' hr' => by
    simp only [List.mem_singleton] at hr'
    subst hr'
    exact hq r' hr

/-- Any implication preserving `QuietCursorOK` preserves `QuietCatchCursorOK`. -/
theorem QuietCatchCursorOK.mono {p p' : Nat} {h : WorkerHeap p} {tls : ThreadLocal p}
    {h' : WorkerHeap p'} {tls' : ThreadLocal p'} {q : Cursor Generated.signature}
    (f : ∀ q', QuietCursorOK h tls q' → QuietCursorOK h' tls' q')
    (hq : QuietCatchCursorOK h tls q) : QuietCatchCursorOK h' tls' q := by
  intro r hr
  rcases hq r hr with h1 | ⟨k, a, v, t, qIn, hrEq, hk, hne, heval, hqIn⟩
  · exact .inl (f (List.cons r List.nil) h1)
  · exact .inr ⟨k, a, v, t, qIn, hrEq, hk, hne, heval, f qIn hqIn⟩

/-- A serial `ConcurrentRuntime` on a caller lane `lane₀` (registered in `heap`) wires
`code (.thread start) = threadEntryCode start` and `code (.site k a) = siteEntryCode k a`, keeps
`OpenPublic σ.log = []`, `now.public = endState pref`, every logged ticket below `now.nextTicket`, and the caller lane
idle. Because `atom` is not pinned beyond `σ.log.length`, appending a call updates `atom` only at positions
`≥ σ.log.length`. -/
structure CallerSerial (b : BuildIdentity) (pref : RustPrefix) (σ : ConcurrentRuntime) where
  serial : ExecToSerial b pref σ
  lane₀ : ResourceId σ.p .lane
  tls₀ : ThreadLocal σ.p
  tls₀Init : tls₀.limits = ScopedLimits.initial σ.p
  lane₀Reg : σ.now.cells.heap.read ⟨.lane, lane₀, .threadLocal⟩ = some tls₀
  openEmpty : OpenPublic σ.log = []
  pubEq : σ.now.public = endState pref
  ticketsBelow : ∀ l ∈ σ.log, l.activation.ticket.serial < σ.now.nextTicket
  siteCode : ∀ k a, σ.code (.site k a) = siteEntryCode k a
  threadCode : ∀ start, σ.code (.thread start) = threadEntryCode start
  lane₀Idle : σ.now.stack lane₀ = []

/-- The heap of the base runtime: the caller's lane, allocated, so the lanes `spawn` starts come after it. -/
def callerHeap : WorkerHeap 0 := (WorkerHeap.createLane Heap.empty).2

/-- The caller's lane in the base runtime. -/
def callerLane : ResourceId 0 .lane := (WorkerHeap.createLane Heap.empty).1

-- The first lane `spawn` starts from the base runtime is not the caller's.
example : (WorkerHeap.createLane callerHeap).1 ≠ callerLane := by
  simp [callerHeap, callerLane, WorkerHeap.createLane, Heap.allocate, Heap.empty]

-- A lane started from a process start with lanes already present is none of them.
example {h : WorkerHeap 0} (start : HeapAtStart h) {id : ResourceId 0 .lane} (present : h.entry .lane id ≠ none) :
    h.createLane.1 ≠ id :=
  start.createLane_new present

/-- Base caller serial runtime for the empty prefix `[]` (from `b.kernel = extractedImage`), with the caller lane
allocated in the heap and `threadEntryCode` for thread activations. -/
theorem callerSerial_nil {b : BuildIdentity} (hb : b.kernel = extractedImage) :
    ∃ σ : ConcurrentRuntime, Nonempty (CallerSerial b List.nil σ) := by
  let code : CodeTable sessionABI := fun e =>
    match e with
    | .abi c args => sessionEntryCode c args
    | .site k a => siteEntryCode k a
    | .thread start => threadEntryCode start
  let tls₀ : ThreadLocal 0 := ThreadLocal.initial 0
  let atom : AtomicExecution 0 :=
    { event := fun _ => none, initial := fun _ => none,
      source := fun _ => .initial, modificationBefore := fun _ _ _ => False }
  let r : Resources code 0 :=
    { «public» := HostState.empty
      cells := { CellState.empty 0 with heap := callerHeap }
      stack := fun _ => []
      nextTicket := 0 }
  have hnil : ∀ {α : Type} (pre : List α) (l : α), ¬ (pre ++ [l] <+: []) := by
    intro α pre l h
    have := h.length_le
    simp at this
  let σ : ConcurrentRuntime :=
    { p := 0, code := code, atom := atom, base := r, now := r, log := [],
      replay := .nil _ _,
      start := ⟨rfl, rfl, (HeapAtStart.empty.createLane : HeapAtStart callerHeap), rfl, rfl, rfl, rfl, FileState.empty_fresh⟩,
      pinned := ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩,
      caller := ⟨⟨fun pre l h => absurd h (hnil pre l), fun pre l h => absurd h (hnil pre l)⟩,
        ⟨fun pre l h => absurd h (hnil pre l), fun pre l h => absurd h (hnil pre l)⟩⟩ }
  refine ⟨σ, ⟨⟨⟨hb, rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩,
      fun pre l h => absurd h (hnil pre l)⟩,
      callerLane, tls₀, rfl, ?_, rfl, rfl,
      fun _ h => (nomatch h), fun _ _ => rfl, fun _ => rfl, rfl⟩⟩
  show callerHeap.read ⟨.lane, callerLane, .threadLocal⟩ = some (ThreadLocal.initial 0)
  exact Heap.read_allocated _ _ _ _

/-! #### Serial replay infrastructure -/

/-- Renumber the tickets of bind events so that the `j`-th enter/leave pair carries `T j`. -/
def retickEvents (T : Nat → Nat) : Nat → List BindEvent → List BindEvent
  | _, [] => []
  | j, .enter _ k a :: xs => .enter (T j) k a :: retickEvents T j xs
  | j, .leave r :: xs => .leave { r with ticket := T j } :: retickEvents T (j + 1) xs

/-- The number of returns in a list of bind events. -/
def leaveCount : List BindEvent → Nat
  | [] => 0
  | .enter .. :: xs => leaveCount xs
  | .leave _ :: xs => leaveCount xs + 1

/-- A cursor state with its outstanding ticket renumbered to `T j`. -/
def retickState {F : Type} (T : Nat → Nat) (j : Nat) : CursorState F → CursorState F
  | .running f => .running f
  | .waiting f _ => .waiting f (T j)

/-- Bodies read replies by site, argument and value only, so a prefix run survives renumbering its
tickets. -/
theorem BodyPrefix.retick {α : Type} {b : Body Generated.signature α} {s s' : CursorState b.Frame}
    {xs : List BindEvent} (h : BodyPrefix b s xs s') (T : Nat → Nat) (j : Nat) :
    BodyPrefix b (retickState T j s) (retickEvents T j xs)
      (retickState T (j + leaveCount xs) s') := by
  induction h generalizing j with
  | stop => simpa only [retickEvents, leaveCount, Nat.add_zero] using BodyPrefix.stop _
  | reduce atBind _ ih => exact .reduce atBind (ih j)
  | enter atBind _ ih => exact .enter atBind (ih j)
  | @leave f k a resume t v xs final atBind tail ih =>
    have h := ih (j + 1)
    rw [show j + 1 + leaveCount xs = j + (leaveCount xs + 1) by omega] at h
    exact .leave atBind h

theorem retickEvents_cursorEvents (T : Nat → Nat) (q : Cursor Generated.signature) (j : Nat) :
    retickEvents T j (cursorEvents q) = cursorEvents (reticket T j q) := by
  induction q generalizing j with
  | nil => rfl
  | cons r rs ih =>
    simp only [cursorEvents, List.flatMap_cons, List.cons_append, List.nil_append, reticket,
      retickEvents] at ih ⊢
    rw [ih (j + 1)]

/-- Split a prefix run at its first instruction entry. -/
theorem BodyPrefix.split_enter {α : Type} {b : Body Generated.signature α} {s s'' : CursorState b.Frame} {t : Nat}
    {k : Generated.Site} {a : Generated.Arg k} {xs : List BindEvent}
    (h : BodyPrefix b s (.enter t k a :: xs) s'') :
    ∃ g, BodyPrefix b s ([.enter t k a]) (.waiting g t) ∧ BodyPrefix b (.waiting g t) xs s'' := by
  generalize hx : BindEvent.enter t k a :: xs = ys at h
  induction h with
  | stop => cases hx
  | reduce atBind _ ih =>
    obtain ⟨g, h1, h2⟩ := ih hx
    exact ⟨g, .reduce atBind h1, h2⟩
  | enter atBind tail _ =>
    simp only [List.cons.injEq, BindEvent.enter.injEq] at hx
    obtain ⟨⟨rfl, rfl, ha⟩, rfl⟩ := hx
    obtain rfl := eq_of_heq ha
    exact ⟨_, .enter atBind (.stop _), tail⟩
  | leave => cases hx

/-- Split a prefix run waiting on an instruction at its return. -/
theorem BodyPrefix.split_leave {α : Type} {b : Body Generated.signature α} {g : b.Frame} {t : Nat}
    {r : ReplyAt Generated.signature} {xs : List BindEvent} {s'' : CursorState b.Frame}
    (h : BodyPrefix b (.waiting g t) (.leave r :: xs) s'') :
    ∃ s', BodyPrefix b (.waiting g t) ([.leave r]) s' ∧ BodyPrefix b s' xs s'' := by
  cases h with
  | leave atBind tail => exact ⟨_, .leave atBind (.stop _), tail⟩

/-- Equal entry codes evaluate alike. -/
theorem entryEval_congr {e : Entry sessionABI} {E E' : EntryCode e} (h : E = E')
    {q : Cursor Generated.signature} {r : e.Return}
    (run : E'.body.eval E'.body.entry q = .ok (E'.pack r, List.nil)) :
    E.body.eval E.body.entry q = .ok (E.pack r, List.nil) := by
  subst h; exact run

/-- `BoundaryReplay` over `ls` starting at `history` only inspects `atom.event` and `atom.source`
at positions `pos ∈ [history.length, history.length + ls.length)`. Updating `atom` outside that
range preserves the replay verbatim. -/
theorem boundaryReplay_atom_congr {A : ABI} {p : Nat} {code : CodeTable A} {ops : PublicOps A p}
    {atom₁ atom₂ : AtomicExecution p} {history ls : List (Label A p)} {s t : Resources code p}
    (heq : ∀ pos, history.length ≤ pos → pos < history.length + ls.length →
      atom₁.event pos = atom₂.event pos ∧ atom₁.source pos = atom₂.source pos)
    (run : BoundaryReplay ops atom₁ history s ls t) :
    BoundaryReplay ops atom₂ history s ls t := by
  sorry

/-- A single reply in `QuietCursorOK` satisfies `CellEffect` leaving the entire 5-field `CellState`
unchanged, with `preds = []`, `drawEvent = none`, `isOnceLockGetOrInit = false`, and
`isCatchErr = false`. -/
theorem quietCursorOK_cellEffect {p : Nat} {cells : CellState p} {tls : ThreadLocal p}
    {owner : Activation p} (hreg : cells.heap.read ⟨.lane, owner.lane, .threadLocal⟩ = some tls)
    {k : Generated.Site} {a : Generated.Arg k} {v : Generated.Reply k} {t t' : Nat}
    (hok : QuietCursorOK cells.heap tls (List.cons ⟨k, a, v, t⟩ List.nil)) (pos : Nat) :
    CellEffect (A := sessionABI) cells ⟨owner, .returnSite ⟨k, a, v, t'⟩⟩ pos cells List.nil ∧
    (⟨owner, .returnSite ⟨k, a, v, t'⟩⟩ : Label sessionABI p).drawEvent = none ∧
    isOnceLockGetOrInit k = false ∧
    isCatchErr ⟨k, a, v, t'⟩ = false := by
  sorry

/-- Replays a `QuietCursorOK` cursor `q` as consecutive `beginSite`/`returnSite` pairs on any
registered lane, leaving `cells`
and `public` unchanged and advancing `nextTicket` by `q.length`. Used by `callerSerial_snoc_quiet`. -/
theorem quiet_pairs_replay {p : Nat} {code : CodeTable sessionABI}
    {atom : AtomicExecution p} {lane : ResourceId p .lane} {tls : ThreadLocal p}
    {owner : Activation p} (howner : owner.lane = lane)
    {e : Entry sessionABI} (hleaf : e.resourceLeaf = false)
    (hsite : ∀ k a, code (.site k a) = siteEntryCode k a)
    {R : Resources code p}
    (hreg : R.cells.heap.read ⟨.lane, lane, .threadLocal⟩ = some tls)
    {parent : Option (Activation p)} {restStack : List (Saved code p)}
    {q : Cursor Generated.signature} {j : Nat}
    {s s_end : CursorState (code e).body.Frame} {hist : List (Label sessionABI p)}
    (hatom : ∀ i (hi : i < q.length), atom.event (hist.length + 2 * i) = some ⟨lane, [], .other⟩ ∧
      atom.event (hist.length + 2 * i + 1) = some ⟨lane, [], siteAction q[i]⟩)
    (hcur : QuietCursorOK R.cells.heap tls q)
    (hpref : BodyPrefix (code e).body s (cursorEvents (reticket id j q)) s_end) :
    ∃ (labels : List (Label sessionABI p)) (s' : CursorState (code e).body.Frame),
      labels.length = 2 * q.length ∧
      (∀ l ∈ labels, l.activation = owner ∧ l.isABI = false ∧
        ∀ d, l.observation ≠ .dropPublic d) ∧
      BodyPrefix (code e).body s' List.nil s_end ∧
      BoundaryReplay (sessionPublicOps p) atom hist
        { R with
          stack := Function.update R.stack lane (⟨owner, parent, e, s⟩ :: restStack)
          nextTicket := j }
        labels
        { R with
          stack := Function.update R.stack lane (⟨owner, parent, e, s'⟩ :: restStack)
          nextTicket := j + q.length } := by
  sorry

/-- Appends one quiet serial call event `ev` (no worker dispatch, cursor `q` satisfying
`QuietCursorOK`) to a `CallerSerial` runtime, updating `atom` only at positions `≥ σ.log.length`
and keeping the caller lane idle; a cursor quiet before the step is quiet after it (a quiet cursor changes no
cell). -/
theorem callerSerial_snoc_quiet {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    (hs : CallerSerial b pref σ) {ev : CallEvent}
    {args : SessionArgs ev.call} {out : SessionWriteback ev.call args ev.ret}
    {q : Cursor Generated.signature}
    (hframe : HostFrameBetween (endState pref) ev.hostObs ev.pre)
    (hret : RetainedFrame ev (sessionArmWitness ev.call args ev.ret out))
    (hargs : sessionArgsAt (endState pref) ev.call = some args)
    (hleave : sessionLeaveState (endState pref) ev.call args ev.ret out = some (endState (pref ++ [ev])))
    (hbody : BodyEq ev (sessionArmWitness ev.call args ev.ret out) q)
    (hcur : QuietCursorOK σ.now.cells.heap hs.tls₀ q) :
    ∃ (σ' : ConcurrentRuntime) (hs' : CallerSerial b (pref ++ [ev]) σ'),
      ∀ q, QuietCursorOK σ.now.cells.heap hs.tls₀ q → QuietCursorOK σ'.now.cells.heap hs'.tls₀ q := by
  sorry

/-! ### Concrete step evaluations for the two `NonVacuous` witness runs -/

/-- Predicate asserting `threads : NonZeroUsize` has numeric value `1`. -/
def IsOneThread (threads : NonZeroUsize) : Prop :=
  core.num.nonzero.NonZero.get
    Usize.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroUsizeInner threads = Result.ok 1#usize

/-- Extracted `Str` for `"D"`. -/
theorem strD_fits : ("D" : String).toUTF8.size ≤ Usize.max := by
  have : ("D" : String).toUTF8.size = 1 := by decide
  rw [this]; scalar_tac

def strD : Str :=
  stringToStr "D" strD_fits

/-- Convenience abbreviation: `sessionEntryCode c args` evaluates on `q` to `(ret, out)` with
`QuietCursorOK h tls q`. Uniform across both `Body.lift` (`q = []`) and generated cores. -/
def QuietEntryEval {p : Nat} (h : WorkerHeap p) (tls : ThreadLocal p) (c : Call)
    (args : SessionArgs c) (ret : CallReturn c) (out : SessionWriteback c args ret) : Prop :=
  ∃ q : Cursor Generated.signature,
    let entry := sessionEntryCode c args
    entry.body.eval entry.body.entry q = Result.ok (entry.pack ⟨ret, out⟩, []) ∧
    QuietCursorOK h tls q

/-- `strName` resolves its receiver and its text's length bound. -/
theorem sessionArgsAt_strName {st : HostState} {i : InputId} {pfx : U32} {str : String} {x : parse.Input}
    (h : st.inputs i = some x) (hs : str.toUTF8.size ≤ Usize.max) :
    sessionArgsAt st (.strName i pfx str) = some ⟨x, hs⟩ := by
  dsimp only [sessionArgsAt]
  rw [h]
  exact dif_pos hs

/-- An evaluation whose cursor is quiet stays quiet under any implication between quiet-cursor conditions. -/
theorem QuietEntryEval.mono {p p' : Nat} {h : WorkerHeap p} {tls : ThreadLocal p} {h' : WorkerHeap p'}
    {tls' : ThreadLocal p'} {c : Call} {args : SessionArgs c} {ret : CallReturn c} {out : SessionWriteback c args ret}
    (f : ∀ q, QuietCursorOK h tls q → QuietCursorOK h' tls' q) (e : QuietEntryEval h tls c args ret out) :
    QuietEntryEval h' tls' c args ret out := by
  obtain ⟨q, he, hq⟩ := e
  exact ⟨q, he, f q hq⟩

/-- Shared concrete state invariants carried across every step of the two `NonVacuous` witness
runs (unpacked single-thread unpoisoned input with idle views and no open clique), eliminating
re-inversion of prior steps for the prover. -/
def WitnessCore (inp : parse.Input) : Prop :=
  inp.transaction_failed = false ∧
  inp.root = false ∧
  inp.clique = none ∧
  inp.views.current = none ∧
  inp.t.u.levels.base.flat = none ∧
  inp.t.scope.packed.base.flat = none ∧
  inp.env.names.base.flat = none ∧
  inp.env.name_keys.base.flat = none ∧
  inp.env.decls.flat = none ∧
  IsOneThread inp.threads

/-- Step 1 (`newInput 1`): evaluates `sessionEntryCode (.newInput threads)` on a `QuietCursorOK`
cursor, establishing `WitnessCore inp₀`, empty `jobs`, empty `decls`, root name `0`, and level `0`. -/
theorem step_newInput {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    {p : Nat} {tls₀ : ThreadLocal p} {h : WorkerHeap p} :
    ∃ (threads : NonZeroUsize) (inp₀ : parse.Input),
      IsOneThread threads ∧
      QuietEntryEval h tls₀ (.newInput threads) () 0 inp₀ ∧
      WitnessCore inp₀ ∧
      inp₀.jobs.val = [] ∧
      parse.Input.name_key inp₀ 0#u32 = Result.ok .Root ∧
      parse.Input.get_level inp₀ 0#u32 = Result.ok .Zero ∧
      (∀ n, ∃ err, parse.Input.get_decl inp₀ n = Result.ok (.Err err)) := by
  sorry

/-- Reachability after `newInput(1)`. -/
def ReachedNewInput {p : Nat} (h : WorkerHeap p) (tls₀ : ThreadLocal p) (inp₀ : parse.Input) : Prop :=
  ∃ threads, IsOneThread threads ∧ QuietEntryEval h tls₀ (.newInput threads) () 0 inp₀

/-- Reachability after `newInput(1) → strName "D"`. -/
def ReachedStrNameD {p : Nat} (h : WorkerHeap p) (tls₀ : ThreadLocal p)
    (inp₁ : parse.Input) (nD : U32) : Prop :=
  ∃ threads inp₀,
    IsOneThread threads ∧
    QuietEntryEval h tls₀ (.newInput threads) () 0 inp₀ ∧
    QuietEntryEval h tls₀ (.strName 0 0#u32 "D") ⟨inp₀, strD_fits⟩ nD inp₁

/-- Reachability before `node (Sort 0)`: either directly after `strName "D"` (bad run) or after
`level (Succ 0)` (good run). -/
def ReachedPreNodeProp {p : Nat} (h : WorkerHeap p) (tls₀ : ThreadLocal p) (inp : parse.Input) : Prop :=
  (∃ nD, ReachedStrNameD h tls₀ inp nD) ∨
  (∃ nD inp₁ l1, ReachedStrNameD h tls₀ inp₁ nD ∧
    QuietEntryEval h tls₀ (.level 0 (.Succ 0#u32)) inp₁ l1 inp)

/-- Reachability after `newInput(1) → strName "D" → level (Succ 0) → node (Sort 0)`. -/
def ReachedPreNodeType {p : Nat} (h : WorkerHeap p) (tls₀ : ThreadLocal p)
    (inp₃ : parse.Input) (nD l1 eProp : U32) : Prop :=
  ∃ inp₁ inp₂,
    ReachedStrNameD h tls₀ inp₁ nD ∧
    QuietEntryEval h tls₀ (.level 0 (.Succ 0#u32)) inp₁ l1 inp₂ ∧
    QuietEntryEval h tls₀ (.node 0 (.«Sort» 0#u32)) inp₂ eProp inp₃

/-- Step 2 (`strName 0 "D"`): evaluates `sessionEntryCode (.strName 0 0#u32 "D")` on a
`QuietCursorOK` cursor from a `newInput(1)`-reached `WitnessCore inp₀`, returning fresh `nD`
(`name_key nD = .Str 0 "D"`). -/
theorem step_strName_D {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    {p : Nat} {tls₀ : ThreadLocal p} {h : WorkerHeap p}
    {inp₀ : parse.Input}
    (hreach : ReachedNewInput h tls₀ inp₀)
    (hcore : WitnessCore inp₀) (hjobs : inp₀.jobs.val = [])
    (hroot : parse.Input.name_key inp₀ 0#u32 = Result.ok .Root)
    (hzero : parse.Input.get_level inp₀ 0#u32 = Result.ok .Zero)
    (hdecls : ∀ n, ∃ err, parse.Input.get_decl inp₀ n = Result.ok (.Err err)) :
    ∃ (nD : U32) (inp₁ : parse.Input),
      QuietEntryEval h tls₀ (.strName 0 0#u32 "D")
        ⟨inp₀, strD_fits⟩
        nD inp₁ ∧
      WitnessCore inp₁ ∧
      inp₁.jobs.val = [] ∧
      nD ≠ 0#u32 ∧
      parse.Input.name_key inp₁ nD = Result.ok (.Str 0#u32 strD) ∧
      parse.Input.get_level inp₁ 0#u32 = Result.ok .Zero ∧
      (∀ n, ∃ err, parse.Input.get_decl inp₁ n = Result.ok (.Err err)) := by
  sorry

/-- Step 3 (`level (.Succ 0#u32)`): interns `l1 = Succ 0` on a `strName "D"`-reached `inp₁` via
`sessionEntryCode` with a `QuietCursorOK` cursor, preserving `env`, `jobs`, `nD`, level `0`, and
every name key and declaration read. -/
theorem step_level_one {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    {p : Nat} {tls₀ : ThreadLocal p} {h : WorkerHeap p}
    {inp₁ : parse.Input} {nD : U32}
    (hreach : ReachedStrNameD h tls₀ inp₁ nD)
    (hcore : WitnessCore inp₁) (hjobs : inp₁.jobs.val = [])
    (hname : parse.Input.name_key inp₁ nD = Result.ok (.Str 0#u32 strD))
    (hzero : parse.Input.get_level inp₁ 0#u32 = Result.ok .Zero)
    (hdecls : ∀ n, ∃ err, parse.Input.get_decl inp₁ n = Result.ok (.Err err)) :
    ∃ (l1 : U32) (inp₂ : parse.Input),
      QuietEntryEval h tls₀ (.level 0 (.Succ 0#u32)) inp₁ l1 inp₂ ∧
      WitnessCore inp₂ ∧
      inp₂.env = inp₁.env ∧
      inp₂.jobs.val = [] ∧
      parse.Input.get_level inp₂ 0#u32 = Result.ok .Zero ∧
      parse.Input.get_level inp₂ l1 = Result.ok (.Succ 0#u32) ∧
      (∀ n, parse.Input.name_key inp₂ n = parse.Input.name_key inp₁ n) ∧
      (∀ n, parse.Input.get_decl inp₂ n = parse.Input.get_decl inp₁ n) := by
  sorry

/-- Step 4 (`node (.Sort 0#u32)`): constructs `eProp = Sort 0` on a `QuietCursorOK` cursor
from a reached pre-node state (shared by both the good run after `step_level_one` and the bad run
after `step_strName_D`), preserving `env`, `jobs`, and all existing levels. -/
theorem step_node_prop {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    {p : Nat} {tls₀ : ThreadLocal p} {h : WorkerHeap p} {inp : parse.Input}
    (hreach : ReachedPreNodeProp h tls₀ inp)
    (hcore : WitnessCore inp) (hjobs : inp.jobs.val = [])
    (hzero : parse.Input.get_level inp 0#u32 = Result.ok .Zero) :
    ∃ (eProp : U32) (inp' : parse.Input),
      QuietEntryEval h tls₀ (.node 0 (.«Sort» 0#u32)) inp eProp inp' ∧
      WitnessCore inp' ∧
      inp'.env = inp.env ∧
      inp'.t.u = inp.t.u ∧
      inp'.jobs.val = [] ∧
      parse.Input.get_node inp' eProp = Result.ok (.«Sort» 0#u32) ∧
      (∀ n, parse.Input.name_key inp' n = parse.Input.name_key inp n) ∧
      (∀ n, parse.Input.get_decl inp' n = parse.Input.get_decl inp n) ∧
      (∀ l, parse.Input.get_level inp' l = parse.Input.get_level inp l) := by
  sorry

/-- Step 5 (`node (.Sort l1)`): constructs `eType = Sort l1` on a `QuietCursorOK` cursor from a
reached pre-`Sort l1` state (for the good run), preserving `env`, `t.u`, `jobs`, and `eProp`. -/
theorem step_node_type {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    {p : Nat} {tls₀ : ThreadLocal p} {h : WorkerHeap p}
    {inp₃ : parse.Input} {nD l1 eProp : U32}
    (hreach : ReachedPreNodeType h tls₀ inp₃ nD l1 eProp)
    (hcore : WitnessCore inp₃) (hjobs : inp₃.jobs.val = [])
    (hl1 : parse.Input.get_level inp₃ l1 = Result.ok (.Succ 0#u32))
    (hprop : parse.Input.get_node inp₃ eProp = Result.ok (.«Sort» 0#u32)) :
    ∃ (eType : U32) (inp₄ : parse.Input),
      QuietEntryEval h tls₀ (.node 0 (.«Sort» l1)) inp₃ eType inp₄ ∧
      WitnessCore inp₄ ∧
      inp₄.env = inp₃.env ∧
      inp₄.t.u = inp₃.t.u ∧
      inp₄.jobs.val = [] ∧
      parse.Input.get_node inp₄ eProp = Result.ok (.«Sort» 0#u32) ∧
      parse.Input.get_node inp₄ eType = Result.ok (.«Sort» l1) ∧
      (∀ n, parse.Input.name_key inp₄ n = parse.Input.name_key inp₃ n) ∧
      (∀ n, parse.Input.get_decl inp₄ n = parse.Input.get_decl inp₃ n) ∧
      (∀ l, parse.Input.get_level inp₄ l = parse.Input.get_level inp₃ l) := by
  sorry

/-- Concrete reachability chain for the good run up to `declare` (`newInput(1) → strName "D" →
level (Succ 0) → node (Sort 0) → node (Sort l1)`), pinning all internal memos, stores, verdicts,
and spelling state to the actual fresh `Input::new(1)` trajectory. -/
def ReachedGoodPreDeclare {p : Nat} (h : WorkerHeap p) (tls₀ : ThreadLocal p)
    (inp : parse.Input) (nD l1 eProp eType : U32) : Prop :=
  ∃ threads inp₀ inp₁ inp₂ inp₃,
    IsOneThread threads ∧
    QuietEntryEval h tls₀ (.newInput threads) () 0 inp₀ ∧
    QuietEntryEval h tls₀ (.strName 0 0#u32 "D")
      ⟨inp₀, strD_fits⟩
      nD inp₁ ∧
    QuietEntryEval h tls₀ (.level 0 (.Succ 0#u32)) inp₁ l1 inp₂ ∧
    QuietEntryEval h tls₀ (.node 0 (.«Sort» 0#u32)) inp₂ eProp inp₃ ∧
    QuietEntryEval h tls₀ (.node 0 (.«Sort» l1)) inp₃ eType inp

/-- Concrete reachability chain for the bad run up to `declare` (`newInput(1) → strName "D" →
node (Sort 0)`), pinning all internal memos, stores, verdicts, and spelling state to the actual
fresh `Input::new(1)` trajectory. -/
def ReachedBadPreDeclare {p : Nat} (h : WorkerHeap p) (tls₀ : ThreadLocal p)
    (inp : parse.Input) (nD eProp : U32) : Prop :=
  ∃ threads inp₀ inp₁,
    IsOneThread threads ∧
    QuietEntryEval h tls₀ (.newInput threads) () 0 inp₀ ∧
    QuietEntryEval h tls₀ (.strName 0 0#u32 "D")
      ⟨inp₀, strD_fits⟩
      nD inp₁ ∧
    QuietEntryEval h tls₀ (.node 0 (.«Sort» 0#u32)) inp₁ eProp inp

/-- Step 6 (`declare` of `def D : ty := Prop`): accepts the deferred definition onto `inp'.jobs`
with `.Ok ()` on a `QuietCursorOK` cursor (with initial unlimited `tls₀.limits`), starting from a
state reached by either the good or bad witness chain and recording the concrete single `parse.Job`
(including `kind = .Definition eProp .Abbrev`, `unsafe_ = false`, `partial = false`, non-live
context, and initial unlimited limits). -/
theorem step_declare_def {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    {p : Nat} {tls₀ : ThreadLocal p} {h : WorkerHeap p}
    {inp : parse.Input} {nD ty eProp u : U32}
    (htls : tls₀.limits = ScopedLimits.initial p)
    (hreach : (u ≠ 0#u32 ∧ ReachedGoodPreDeclare h tls₀ inp nD u eProp ty) ∨
      (u = 0#u32 ∧ ty = eProp ∧ ReachedBadPreDeclare h tls₀ inp nD eProp))
    (hcore : WitnessCore inp) (hjobs : inp.jobs.val = [])
    (hne : nD ≠ 0#u32)
    (hname : parse.Input.name_key inp nD = Result.ok (.Str 0#u32 strD))
    (hdecls : ∀ n, ∃ err, parse.Input.get_decl inp n = Result.ok (.Err err))
    (hzero : parse.Input.get_level inp 0#u32 = Result.ok .Zero)
    (hu : u = 0#u32 ∨ parse.Input.get_level inp u = Result.ok (.Succ 0#u32))
    (hprop : parse.Input.get_node inp eProp = Result.ok (.«Sort» 0#u32))
    (hty : parse.Input.get_node inp ty = Result.ok (.«Sort» u)) :
    let sig : declaration.Signature := ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), ty⟩
    let d : declaration.Declaration := .Definition sig eProp .Abbrev .Safe
    ∃ (inp' : parse.Input) (job : parse.Job),
      QuietEntryEval h tls₀ (.declare 0 d) inp (.Ok ()) inp' ∧
      WitnessCore inp' ∧
      inp'.jobs.val = [job] ∧
      job.decl.«name» = nD ∧
      job.decl.params.val = [] ∧
      job.decl.ty = ty ∧
      job.decl.kind = .Definition eProp .Abbrev ∧
      job.decl.unsafe_ = false ∧
      job.decl.«partial» = false ∧
      job.value = some eProp ∧
      job.theorem = false ∧
      job.context ≠ synthetic.Context.LIVE ∧
      (job.limits.heartbeats = core.num.U64.MAX ∧ job.limits.max_rec_depth = 0#u32) ∧
      parse.Input.get_level inp' 0#u32 = Result.ok .Zero ∧
      (u = 0#u32 ∨ parse.Input.get_level inp' u = Result.ok (.Succ 0#u32)) ∧
      parse.Input.get_node inp' eProp = Result.ok (.«Sort» 0#u32) ∧
      parse.Input.get_node inp' ty = Result.ok (.«Sort» u) ∧
      MapDeltaMatches inp.env.decls inp'.env.decls (List.cons (nD, job.decl) List.nil) List.nil ∧
      CanonicalDeltaOrder (arenaCell inp.env.name_keys) (arenaCell inp'.env.name_keys) d
        (List.cons (nD, job.decl) List.nil) := by
  sorry

/-- The event of a serial call from state `st`: no caller drops between calls, limits are `st`'s,
and `installedDelta` carries the declarations installed by the call (empty for non-declare calls). -/
def serialEvent (st : HostState) (c : Call) (ret : CallReturn c) (post : HostState)
    (installedDelta : List (U32 × Kernel.env.Decl) := []) : CallEvent :=
  ⟨c, st, ret, post, ⟨[], [], st.limits, installedDelta, []⟩⟩

private theorem hostFrameBetween_serialEvent (st : HostState) (c : Call)
    (delta : List (U32 × Kernel.env.Decl)) :
    @HostFrameBetween c st (@HostObs.mk c List.nil List.nil st.limits delta List.nil) st :=
  ⟨fun _ => rfl, rfl, fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl, rfl⟩

/-- A quiet call evaluated by its entry code on the caller lane extends a caller serial runtime by its serial event,
keeping every quiet cursor quiet. -/
theorem callerSerial_snoc_entry {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    (hs : CallerSerial b pref σ) {c : Call} {args : SessionArgs c} {ret : CallReturn c}
    {out : SessionWriteback c args ret} {post : HostState}
    {delta : List (U32 × Kernel.env.Decl)}
    (hargs : sessionArgsAt (endState pref) c = some args)
    (hleave : sessionLeaveState (endState pref) c args ret out = some post)
    (hret : RetainedFrame (serialEvent (endState pref) c ret post delta)
      (sessionArmWitness c args ret out))
    (heval : QuietEntryEval σ.now.cells.heap hs.tls₀ c args ret out) :
    ∃ (σ' : ConcurrentRuntime) (hs' : CallerSerial b (pref ++ [serialEvent (endState pref) c ret post delta]) σ'),
      ∀ q, QuietCursorOK σ.now.cells.heap hs.tls₀ q → QuietCursorOK σ'.now.cells.heap hs'.tls₀ q := by
  obtain ⟨q, hqEval, hqCur⟩ := heval
  have hbody : BodyEq (serialEvent (endState pref) c ret post delta)
      (sessionArmWitness c args ret out) q :=
    (sessionEntry_eval_iff (serialEvent (endState pref) c ret post delta) args out q List.nil).mp hqEval
  have hleave' : sessionLeaveState (endState pref) c args ret out =
      some (endState (pref ++ [serialEvent (endState pref) c ret post delta])) := by
    simpa [endState, serialEvent] using hleave
  exact callerSerial_snoc_quiet hs (hostFrameBetween_serialEvent (endState pref) c delta)
    hret hargs hleave' hbody hqCur

/-- Step 7a (`flush` on `def D : Type := Prop`): from the good run's reached state the flush returns `.Ok ()`, its
worker checking `Prop : Type` cleanly, and extends the caller serial runtime by its event. Its replay runs the caller's `sessionEntryCode (.flush 0)` and one checking thread together. The flush creates the task
and result channels; `spawn` starts the thread on the next lane the process allocates, which is not the caller's
(`HeapAtStart` keeps every present lane below the lane counter), and records `start`; the thread enters exactly that
closure (`enterThread start`, running `threadEntryCode start`), receives the task the flush sent on the task channel,
runs `Work::run` on it, its `catch_worker` call evaluating quietly, and sends the outcome on the result channel, which
the flush's `recv` returns with the send's position as its predecessor. The thread then waits for another task and
stays open at the end of the prefix. -/
theorem step_flush_good {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    {pref : RustPrefix} {σ : ConcurrentRuntime} (hs : CallerSerial b pref σ)
    {p : Nat} {tls₀ : ThreadLocal p} {h : WorkerHeap p}
    {inp₄ inp₅ : parse.Input} {job : parse.Job} {nD l1 eProp eType : U32}
    (hargs : sessionArgsAt (endState pref) (.flush 0) = some inp₅)
    (htls : tls₀.limits = ScopedLimits.initial p)
    (hreach : ReachedGoodPreDeclare h tls₀ inp₄ nD l1 eProp eType)
    (hdecl : QuietEntryEval h tls₀
      (.declare 0 (.Definition ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), eType⟩ eProp .Abbrev .Safe))
      inp₄ (.Ok ()) inp₅)
    (hcore : WitnessCore inp₅)
    (hjobs : inp₅.jobs.val = [job])
    (hjob : job.decl.«name» = nD ∧ job.decl.params.val = [] ∧
      job.decl.ty = eType ∧ job.decl.kind = .Definition eProp .Abbrev ∧
      job.decl.unsafe_ = false ∧ job.decl.«partial» = false ∧
      job.value = some eProp ∧ job.theorem = false ∧
      job.context ≠ synthetic.Context.LIVE ∧
      (job.limits.heartbeats = core.num.U64.MAX ∧ job.limits.max_rec_depth = 0#u32))
    (hzero : parse.Input.get_level inp₅ 0#u32 = Result.ok .Zero)
    (hl1 : parse.Input.get_level inp₅ l1 = Result.ok (.Succ 0#u32))
    (hprop : parse.Input.get_node inp₅ eProp = Result.ok (.«Sort» 0#u32))
    (htype : parse.Input.get_node inp₅ eType = Result.ok (.«Sort» l1)) :
    ∃ (inp₆ : parse.Input) (post : HostState),
      sessionLeaveState (endState pref) (.flush 0) inp₅ (.Ok ()) inp₆ = some post ∧
      ExecPinnedConcurrent b (pref ++ [serialEvent (endState pref) (.flush 0) (.Ok ()) post]) := by
  sorry

/-- Step 7b (`flush` on `def D : Prop := Prop`): from the bad run's reached state the flush returns `.Err err`, its
worker rejecting `Prop : Prop` with a normal failure outcome, and extends the caller serial runtime by its event.
Its replay runs the caller's `sessionEntryCode (.flush 0)` and one checking thread together. The flush creates the task
and result channels; `spawn` starts the thread on the next lane the process allocates, which is not the caller's
(`HeapAtStart` keeps every present lane below the lane counter), and records `start`; the thread enters exactly that
closure (`enterThread start`, running `threadEntryCode start`), receives the task the flush sent on the task channel,
runs `Work::run` on it, its `catch_worker` call evaluating quietly, and sends the outcome on the result channel, which
the flush's `recv` returns with the send's position as its predecessor. The thread then waits for another task and
stays open at the end of the prefix. -/
theorem step_flush_bad {b : BuildIdentity} (host : ExtractionAndHostPremises b)
    {pref : RustPrefix} {σ : ConcurrentRuntime} (hs : CallerSerial b pref σ)
    {p : Nat} {tls₀ : ThreadLocal p} {h : WorkerHeap p}
    {inp₂ inp₃ : parse.Input} {job : parse.Job} {nD eProp : U32}
    (hargs : sessionArgsAt (endState pref) (.flush 0) = some inp₃)
    (htls : tls₀.limits = ScopedLimits.initial p)
    (hreach : ReachedBadPreDeclare h tls₀ inp₂ nD eProp)
    (hdecl : QuietEntryEval h tls₀
      (.declare 0 (.Definition ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), eProp⟩ eProp .Abbrev .Safe))
      inp₂ (.Ok ()) inp₃)
    (hcore : WitnessCore inp₃)
    (hjobs : inp₃.jobs.val = [job])
    (hjob : job.decl.«name» = nD ∧ job.decl.params.val = [] ∧
      job.decl.ty = eProp ∧ job.decl.kind = .Definition eProp .Abbrev ∧
      job.decl.unsafe_ = false ∧ job.decl.«partial» = false ∧
      job.value = some eProp ∧ job.theorem = false ∧
      job.context ≠ synthetic.Context.LIVE ∧
      (job.limits.heartbeats = core.num.U64.MAX ∧ job.limits.max_rec_depth = 0#u32))
    (hzero : parse.Input.get_level inp₃ 0#u32 = Result.ok .Zero)
    (hprop : parse.Input.get_node inp₃ eProp = Result.ok (.«Sort» 0#u32)) :
    ∃ (err : KernelError) (inp₄ : parse.Input) (post : HostState),
      sessionLeaveState (endState pref) (.flush 0) inp₃ (.Err err) inp₄ = some post ∧
      ExecPinnedConcurrent b (pref ++ [serialEvent (endState pref) (.flush 0) (.Err err) post]) := by
  sorry

private theorem frameUpdateInput_setKey (st : HostState) (iid : InputId) (inp' : parse.Input) :
    FrameUpdateInput st { st with inputs := setKey st.inputs iid (some inp') } iid inp' :=
  ⟨fun j => by simp [setKey], rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Assembling `NonVacuous (Runs b)` -/

/-- Left conjunct of `NonVacuous (Runs b)` (7-call accepting run `D : Type := Prop`), assembled via
`callerSerial_nil`, six `callerSerial_snoc_entry` steps, and the flush step `step_flush_good`. -/
theorem non_vacuous_good {b : BuildIdentity} (host : ExtractionAndHostPremises b) :
    ∃ (threads : NonZeroUsize) (iid : InputId) (nD l1 eProp eType : U32),
      let sig : Kernel.declaration.Signature :=
        ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), eType⟩
      let d : Kernel.declaration.Declaration := .Definition sig eProp .Abbrev .Safe
      Runs b ([
        ⟨.newInput threads, iid⟩,
        ⟨.strName iid 0#u32 "D", nD⟩,
        ⟨.level iid (.Succ 0#u32), l1⟩,
        ⟨.node iid (.«Sort» 0#u32), eProp⟩,
        ⟨.node iid (.«Sort» l1), eType⟩,
        ⟨.declare iid d, .Ok ()⟩,
        ⟨.flush iid, .Ok ()⟩
      ]) := by
  obtain ⟨σ₀, ⟨hs₀⟩⟩ := callerSerial_nil host.kernelImage
  obtain ⟨threads, inp₀, hthr, e₀, c₀, j₀, r₀, z₀, d₀⟩ :=
    step_newInput host (h := σ₀.now.cells.heap) (tls₀ := hs₀.tls₀)
  have hr₀ : ReachedNewInput σ₀.now.cells.heap hs₀.tls₀ inp₀ := ⟨threads, hthr, e₀⟩
  obtain ⟨nD, inp₁, e₁, c₁, j₁, hnD, n₁, z₁, d₁⟩ :=
    step_strName_D host (h := σ₀.now.cells.heap) (tls₀ := hs₀.tls₀) hr₀ c₀ j₀ r₀ z₀ d₀
  have hr₁ : ReachedStrNameD σ₀.now.cells.heap hs₀.tls₀ inp₁ nD := ⟨threads, inp₀, hthr, e₀, e₁⟩
  obtain ⟨l1, inp₂, e₂, c₂, -, j₂, z₂, l₂, nk₂, gd₂⟩ :=
    step_level_one host (h := σ₀.now.cells.heap) (tls₀ := hs₀.tls₀) hr₁ c₁ j₁ n₁ z₁ d₁
  have hr₂ : ReachedPreNodeProp σ₀.now.cells.heap hs₀.tls₀ inp₂ := .inr ⟨nD, inp₁, l1, hr₁, e₂⟩
  obtain ⟨eProp, inp₃, e₃, c₃, -, -, j₃, p₃, nk₃, gd₃, gl₃⟩ :=
    step_node_prop host (h := σ₀.now.cells.heap) (tls₀ := hs₀.tls₀) hr₂ c₂ j₂ z₂
  have hr₃ : ReachedPreNodeType σ₀.now.cells.heap hs₀.tls₀ inp₃ nD l1 eProp := ⟨inp₁, inp₂, hr₁, e₂, e₃⟩
  obtain ⟨eType, inp₄, e₄, c₄, -, -, j₄, p₄, t₄, nk₄, gd₄, gl₄⟩ :=
    step_node_type host (h := σ₀.now.cells.heap) (tls₀ := hs₀.tls₀) hr₃ c₃ j₃ (by rw [gl₃]; exact l₂) p₃
  have hl1 : l1 ≠ 0#u32 := by
    rintro rfl
    have := Result.ok_injective (z₂.symm.trans l₂)
    cases this
  have reach : ReachedGoodPreDeclare σ₀.now.cells.heap hs₀.tls₀ inp₄ nD l1 eProp eType :=
    ⟨threads, inp₀, inp₁, inp₂, inp₃, hthr, e₀, e₁, e₂, e₃, e₄⟩
  obtain ⟨inp₅, job, e₅, c₅, j₅, jn, jp, jt, jk, ju, jpa, jv, jth, jc, jl, z₅, u₅, p₅, t₅, hdelta, hcanon⟩ :=
    step_declare_def host hs₀.tls₀Init (.inl ⟨hl1, reach⟩) c₄ j₄ hnD
      (by rw [nk₄, nk₃, nk₂]; exact n₁) (fun n => by rw [gd₄, gd₃, gd₂]; exact d₁ n)
      (by rw [gl₄, gl₃]; exact z₂) (.inr (by rw [gl₄, gl₃]; exact l₂)) p₄ t₄
  obtain ⟨σ₁, hs₁, f₁⟩ := callerSerial_snoc_entry hs₀ (c := .newInput threads) (args := ()) (ret := 0)
    (out := inp₀) (delta := []) rfl rfl
    ⟨rfl, fun j => by by_cases hj : j = 0 <;> (simp [endState, HostState.empty, setKey, sessionArmWitness, hj]; try rfl), rfl, rfl, rfl, rfl, rfl, rfl⟩ e₀
  obtain ⟨σ₂, hs₂, f₂⟩ := callerSerial_snoc_entry hs₁ (c := .strName 0 0#u32 "D") (args := ⟨inp₀, strD_fits⟩)
    (ret := nD) (out := inp₁) (delta := []) (sessionArgsAt_strName rfl strD_fits) rfl
    ⟨rfl, frameUpdateInput_setKey _ 0 inp₁⟩ (e₁.mono f₁)
  obtain ⟨σ₃, hs₃, f₃⟩ := callerSerial_snoc_entry hs₂ (c := .level 0 (.Succ 0#u32)) (args := inp₁) (ret := l1)
    (out := inp₂) (delta := []) rfl rfl ⟨rfl, frameUpdateInput_setKey _ 0 inp₂⟩
    (e₂.mono fun q h => f₂ q (f₁ q h))
  obtain ⟨σ₄, hs₄, f₄⟩ := callerSerial_snoc_entry hs₃ (c := .node 0 (.«Sort» 0#u32)) (args := inp₂)
    (ret := eProp) (out := inp₃) (delta := []) rfl rfl ⟨rfl, frameUpdateInput_setKey _ 0 inp₃⟩
    (e₃.mono fun q h => f₃ q (f₂ q (f₁ q h)))
  obtain ⟨σ₅, hs₅, f₅⟩ := callerSerial_snoc_entry hs₄ (c := .node 0 (.«Sort» l1)) (args := inp₃)
    (ret := eType) (out := inp₄) (delta := []) rfl rfl ⟨rfl, frameUpdateInput_setKey _ 0 inp₄⟩
    (e₄.mono fun q h => f₄ q (f₃ q (f₂ q (f₁ q h))))
  obtain ⟨σ₆, hs₆, f₆⟩ := callerSerial_snoc_entry hs₅
    (c := .declare 0 (.Definition ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), eType⟩ eProp .Abbrev .Safe))
    (args := inp₄) (ret := .Ok ()) (out := inp₅) (delta := [(nD, job.decl)]) rfl rfl
    ⟨rfl, hdelta, hcanon, frameUpdateInput_setKey _ 0 inp₅⟩
    (e₅.mono fun q h => f₅ q (f₄ q (f₃ q (f₂ q (f₁ q h)))))
  obtain ⟨inp₆, post, -, hexec⟩ := step_flush_good host hs₆ rfl hs₀.tls₀Init reach e₅ c₅ j₅
    ⟨jn, jp, jt, jk, ju, jpa, jv, jth, jc, jl⟩ z₅ (u₅.resolve_left hl1) p₅ t₅
  exact ⟨threads, 0, nD, l1, eProp, eType, _, hexec, by simp [serialEvent]⟩

/-- Right conjunct of `NonVacuous (Runs b)` (5-call rejecting run `D : Prop := Prop`), assembled via
`callerSerial_nil`, four `callerSerial_snoc_entry` steps, and the flush step `step_flush_bad`. -/
theorem non_vacuous_bad {b : BuildIdentity} (host : ExtractionAndHostPremises b) :
    ∃ (threads : NonZeroUsize) (iid : InputId) (nD eProp : U32) (err : KernelError),
      let sig : Kernel.declaration.Signature :=
        ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), eProp⟩
      let d : Kernel.declaration.Declaration := .Definition sig eProp .Abbrev .Safe
      Runs b ([
        ⟨.newInput threads, iid⟩,
        ⟨.strName iid 0#u32 "D", nD⟩,
        ⟨.node iid (.«Sort» 0#u32), eProp⟩,
        ⟨.declare iid d, .Ok ()⟩,
        ⟨.flush iid, .Err err⟩
      ]) := by
  obtain ⟨σ₀, ⟨hs₀⟩⟩ := callerSerial_nil host.kernelImage
  obtain ⟨threads, inp₀, hthr, e₀, c₀, j₀, r₀, z₀, d₀⟩ :=
    step_newInput host (h := σ₀.now.cells.heap) (tls₀ := hs₀.tls₀)
  have hr₀ : ReachedNewInput σ₀.now.cells.heap hs₀.tls₀ inp₀ := ⟨threads, hthr, e₀⟩
  obtain ⟨nD, inp₁, e₁, c₁, j₁, hnD, n₁, z₁, d₁⟩ :=
    step_strName_D host (h := σ₀.now.cells.heap) (tls₀ := hs₀.tls₀) hr₀ c₀ j₀ r₀ z₀ d₀
  have hr₁ : ReachedPreNodeProp σ₀.now.cells.heap hs₀.tls₀ inp₁ := .inl ⟨nD, threads, inp₀, hthr, e₀, e₁⟩
  obtain ⟨eProp, inp₂, e₂, c₂, -, -, j₂, p₂, nk₂, gd₂, gl₂⟩ :=
    step_node_prop host (h := σ₀.now.cells.heap) (tls₀ := hs₀.tls₀) hr₁ c₁ j₁ z₁
  have reach : ReachedBadPreDeclare σ₀.now.cells.heap hs₀.tls₀ inp₂ nD eProp :=
    ⟨threads, inp₀, inp₁, hthr, e₀, e₁, e₂⟩
  obtain ⟨inp₃, job, e₃, c₃, j₃, jn, jp, jt, jk, ju, jpa, jv, jth, jc, jl, z₃, -, p₃, -, hdelta, hcanon⟩ :=
    step_declare_def host hs₀.tls₀Init (.inr ⟨rfl, rfl, reach⟩) c₂ j₂ hnD
      (by rw [nk₂]; exact n₁) (fun n => by rw [gd₂]; exact d₁ n)
      (by rw [gl₂]; exact z₁) (.inl rfl) p₂ p₂
  obtain ⟨σ₁, hs₁, f₁⟩ := callerSerial_snoc_entry hs₀ (c := .newInput threads) (args := ()) (ret := 0)
    (out := inp₀) (delta := []) rfl rfl
    ⟨rfl, fun j => by by_cases hj : j = 0 <;> (simp [endState, HostState.empty, setKey, sessionArmWitness, hj]; try rfl), rfl, rfl, rfl, rfl, rfl, rfl⟩ e₀
  obtain ⟨σ₂, hs₂, f₂⟩ := callerSerial_snoc_entry hs₁ (c := .strName 0 0#u32 "D") (args := ⟨inp₀, strD_fits⟩)
    (ret := nD) (out := inp₁) (delta := []) (sessionArgsAt_strName rfl strD_fits) rfl
    ⟨rfl, frameUpdateInput_setKey _ 0 inp₁⟩ (e₁.mono f₁)
  obtain ⟨σ₃, hs₃, f₃⟩ := callerSerial_snoc_entry hs₂ (c := .node 0 (.«Sort» 0#u32)) (args := inp₁)
    (ret := eProp) (out := inp₂) (delta := []) rfl rfl ⟨rfl, frameUpdateInput_setKey _ 0 inp₂⟩
    (e₂.mono fun q h => f₂ q (f₁ q h))
  obtain ⟨σ₄, hs₄, f₄⟩ := callerSerial_snoc_entry hs₃
    (c := .declare 0 (.Definition ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), eProp⟩ eProp .Abbrev .Safe))
    (args := inp₂) (ret := .Ok ()) (out := inp₃) (delta := [(nD, job.decl)]) rfl rfl
    ⟨rfl, hdelta, hcanon, frameUpdateInput_setKey _ 0 inp₃⟩
    (e₃.mono fun q h => f₃ q (f₂ q (f₁ q h)))
  obtain ⟨err, inp₄, post, -, hexec⟩ := step_flush_bad host hs₄ rfl hs₀.tls₀Init reach e₃ c₃ j₃
    ⟨jn, jp, jt, jk, ju, jpa, jv, jth, jc, jl⟩ z₃ p₃
  exact ⟨threads, 0, nD, eProp, err, _, hexec, by simp [serialEvent]⟩

/-- Full `NonVacuous (Runs b)` assembly directly from `(host : ExtractionAndHostPremises b)`. -/
theorem non_vacuous_of_host {b : BuildIdentity} (host : ExtractionAndHostPremises b) :
    NonVacuous (Runs b) :=
  ⟨non_vacuous_good host, non_vacuous_bad host⟩

open Metalean Metalean.Checker.Value in
/-- `NonVacuous (Runs b) ∧ ∀ tr, Runs b tr → SoundTranscript tr` unfolds to the right-hand side, which spells out
both definitions. -/
theorem kernel_sound_statement_refold (b : BuildIdentity) :
    (NonVacuous (Runs b) ∧ ∀ (tr : Transcript), Runs b tr → SoundTranscript tr) ↔
    (((∃ (threads : NonZeroUsize) (iid : InputId) (nD l1 eProp eType : U32),
    let sig : Kernel.declaration.Signature :=
      ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), eType⟩
    let d : Kernel.declaration.Declaration := .Definition sig eProp .Abbrev .Safe
    Runs b ([
      ⟨.newInput threads, iid⟩,
      ⟨.strName iid 0#u32 "D", nD⟩,
      ⟨.level iid (.Succ 0#u32), l1⟩,
      ⟨.node iid (.«Sort» 0#u32), eProp⟩,
      ⟨.node iid (.«Sort» l1), eType⟩,
      ⟨.declare iid d, .Ok ()⟩,
      ⟨.flush iid, .Ok ()⟩
    ])) ∧
  (∃ (threads : NonZeroUsize) (iid : InputId) (nD eProp : U32) (err : KernelError),
    let sig : Kernel.declaration.Signature :=
      ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), eProp⟩
    let d : Kernel.declaration.Declaration := .Definition sig eProp .Abbrev .Safe
    Runs b ([
      ⟨.newInput threads, iid⟩,
      ⟨.strName iid 0#u32 "D", nD⟩,
      ⟨.node iid (.«Sort» 0#u32), eProp⟩,
      ⟨.declare iid d, .Ok ()⟩,
      ⟨.flush iid, .Err err⟩
    ]))) ∧
    ∀ (tr : Transcript), Runs b tr →
      ∃ ms, Readable tr ms ∧
      ∃ (envAt : (i : Nat) → i ≤ tr.length → InputId → Σ ζ : Sigs, Σ E : Env ζ, Roles E),
        (∀ i (hi : i ≤ tr.length) iid,
          let E := (envAt i hi iid).2.1
          let ρ := (envAt i hi iid).2.2
          EnvWF E ∧
          Realizes E ρ (accepted (tr.take i) ms iid) ∧
          (∀ j ev, j < i → tr[j]? = some ev → ev.input = iid → ev.SinceLastRollback tr j i →
            InspectAnswerHolds E ρ (accepted (tr.take i) ms iid) (ms (j + 1) iid) ev) ∧
          (∀ ds', ds'.Sublist (accepted (tr.take i) ms iid) →
            DepClosed (accepted (tr.take i) ms iid) ds' → StandardAxioms ds' →
            ∃ (ζ' : Sigs) (E' : Env ζ') (ρ' : Roles E'),
              EnvWF E' ∧ Realizes E' ρ' ds' ∧ Consistent E')) ∧
        (∀ j (hj : j < tr.length) ev, tr[j]? = some ev →
          QueryAnswerHolds (envAt (j + 1) hj ev.input).2.1 (envAt (j + 1) hj ev.input).2.2
            (ms (j + 1) ev.input) ev) ∧
        (∀ i₀ i (hi₀ : i₀ ≤ tr.length) (hi : i ≤ tr.length) iid,
          i₀ ≤ i → NoRollbackBetween tr iid i₀ i →
          EnvExtends (envAt i₀ hi₀ iid).2.1 (envAt i₀ hi₀ iid).2.2
            (envAt i hi iid).2.1 (envAt i hi iid).2.2)) :=
  Iff.rfl

end Leap.Statement
