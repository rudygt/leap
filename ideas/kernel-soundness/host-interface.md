# The linked kernel and its host

**Signed by the Astra reviewer and the Fable reviewer.**

2026-12-05 — These signatures cover the host execution graph and the session worker amendment, extraction and executable inventories, checkpoint identity, delivered worker outcomes, native arithmetic and its verifier frame, and the two returning witnesses. The reference extraction is Rust `574a24aeff` at proof image `c3abae55a7`. The mutable cancellation poll is at Rust `1d988be105` (`CancelToken::poll`, `limits.rs:45`, called once, by `Budget::beat` at `:116`). The implementation pin for the affected equations is the production image regenerated and stamped at that revision. The operational interpreter and its two adequacy theorems follow the consuming equations and witnesses.

2026-12-07 — Amended: extends the common process log, `Run`, `CoreGraph`, `ExecTo`, and adequacy to **overlapping public spans on distinct receivers** (multi-threaded endpoint sessions thawed from a shared frozen base), over the pass-off C5 extraction (`aeneas-pp @ 2b74466`, Rust `f7b82d7bdb`, landed at `d59a61f11e` / `1b7a95d6a4`, preserving distinct call sites such as `Input.new`'s two `IndexMap::from_iter` and `Environment.default`'s two `MapLedger::default`). Enumerates all shared process and OS state (eight categories with a crate-wide completeness scan under `unsafe_code = "forbid"`), states the four-field outer-`Arc` exclusivity invariant (`OpeningArc` vs shared inner structures), and keeps `RustPrefix` in return order with file products keyed on their `rename` labels in `ValidLog`.

Milestone 4 connects normally returning executions of a particular deployed kernel to the [session](session-interface.md) and [module](module-interface.md) theorems. Those theorems start at a returned call graph. Here the graph must include the execution of the extracted body, the interpretation of each foreign call at its actual invocation, and the mutations and moves at the public boundary. The two closed returning witnesses use the same interpretation. Semantic obligations about declarations, external sections and query operands remain in the positions fixed by the earlier milestones. The image extension adds operations to this same graph.

## Build and alphabet

Use the Rust consumer surface at `574a24aeff`. Identify a linked instance by the immutable Rust source tree and crate inputs, target and compiler, Charon and Aeneas versions, translation flags and patches, Lean toolchain, generated source digest, and the definitions implementing its external templates. Keep a separate stamp for each deployed executable and invocation mode. It includes the manifest and lock, binary digest, effective profile, features, CPU, layout, overflow, debug and panic settings, codegen units, LTO and PGO inputs. An elaborator worker re-executing the CLI can share a binary stamp; the dispatcher and its worker have different entry paths. For standalone export checking also stamp the kernel binary compiled from its own manifest. A successful build of a library with a different owning profile supplies its own instance only.

The kernel-image stamp, linked definitions and compiled executable inventories are three inputs to the correspondence. The whole unpatched extraction in `c3abae55a7` stamps Rust `574a24aeff`, source digest `d1891534b82cf93e345b496644dbe3d741c70d22d73c30b0cc2eaaaf02a5c988`, generated digest `ba5ff916b9a9b86e47552888f3396a2084c445d1e05195ac29e0afcf369a4e36`, Charon `90d3f8dc`, Aeneas `03c159c3` and Lean `v4.36.0-rc2`. Recheck every transported lemma, including reachable callbacks, model definitions and observers, against that generated tree. This stamp identifies the proof input. Executable correspondence and closure discharge are separate deliveries.

For each mode start the inventory at its actual compiler-resolved consumer roots. Follow indirect targets, monomorphized callbacks and error closures. At the kernel boundary record the operation and argument/return projection. Re-enter the body to inventory its internal dependencies. The elaborator, its worker and the `leap` CLI give `LeapAlphabet b`. The standalone NDJSON checker and its `snapshot EXPORT` mode give a separate extension. Register pool creation/binding and `with_limits` as host effects on the enclosed calls. Include the six lifted naming/inspection cases and the seven additional module cases of the module interface. Snapshot and reader roots can be inventoried before their logical proofs. The deployed corollaries use the predicates `SessionScope` and `ModuleScope` defined below. A missing operation in the inventory would invalidate the coverage argument even if the Lean call type happened to contain it.

## Execution and projection

Let `s` range over concrete model states, including process identity and incarnation, object store, thread-local scopes, checking pools, channels, atomics, open file/mapping identities and owned ABI handles. A value of type `Input` in the session call graph is a projection of this state. For a stateful call retain the returned receiver and the state of surviving aliases in this projection. An execution is parameterized by one legal host schedule for its whole duration. The schedule can supply environmental choices such as a channel delivery, an atomic read or an I/O result at their legal program points. The executed Rust branches determine the kernel verdicts.

Use two presentations. In the operational one, one enabled thread takes one step of the linked code or of a primitive, with an explicit continuation for an outstanding callback. In the equational one, a core consumes the replies recorded by that execution on its own lane. The order and identity constraints on those replies are checked by a common process history. Below, identifiers naming generated types abbreviate their full names at the stamp.

`HostRep b s st` is the following boundary relation.

| Component | Equation |
| --- | --- |
| Inputs and tokens | A live ID names its unique allocation or token-creation event. Lookup returns its current projected value. Moves consume caller possession according to the signature. A borrowed checkpoint remains usable as an argument after a refusal or a successful borrowed commit. |
| Checkpoint owners | Each materialized owner is associated to its actual process and successful atomic draw. Active stacks give the raw input owner and saved parents through that association. Draws burned before a refusal are in the process history. |
| Workers and checking stores | Dispatched handles are the receivers of their own deliveries. Each fork names its base, outstanding lease and returned or still-owned store. Captured job resolutions, limits and map keys come from the dispatch input. A drop may release an alias while a lease still protects the base. |
| Views and sections | On the named receiver, recover its root flag, installation and declaration maps, active view, routes, partial mask, owner map, live marks and section registry from the physical structures. A compound artifact token relates both private owner identities to the same opening event. |
| Resources and immutable data | Thread-local scope, worker captures, cancellation loads and consumption are read at their actual sites. A mapped byte range names a backing incarnation with its immutable contents and live borrow. Each product refers to its creating event or successful destination rename. Other inputs' pre-existing cells, tokens and published bytes satisfy their frame equations. |

Define `project` on a returning execution by projecting the ABI arguments and actual result, keeping the pre-state after caller drops, the returned receiver, input/token moves and ordered public host effects. For a declaration observation compute the map delta by the before/after lookup equations and canonical role order. For an artifact opening compute the embedded settlement and surviving marks by the signed journal. A compiler callback inside an entry has its place in the trace and contributes no separate fabricated public call. Input events do not need to be densely numbered in each receiver's own history.

## Recorded calls

Take `Site` to be the finite enumeration of monomorphized boundary call instructions from the closure, including a distinct constructor for each selected callback instantiation. Generate `Arg : Site → Type` (the tuple of the instruction's actual arguments) and `Reply : Site → Type` (the generated return including mutable outputs). At an in-house coarse seam use the same projections for the return with its outer Aeneas `Result` stripped. Failure of the outer monad has no continuation for the enclosing bind. Give embedded callback bodies a typed entry tag, captured tuple and argument/return types. The recorded poll slice at budget creation is one additional site. Call and return labels use the same invocation ID.

~~~lean
structure ReplyAt where
  site : Site
  arg : Arg site
  val : Reply site
  ticket : Nat
abbrev Cursor := List ReplyAt

def readAt (k : Site) (a : Arg k) (v : Reply k) (q rest : Cursor) : Prop :=
  ∃ ticket, q = ⟨k, a, v, ticket⟩ :: rest

abbrev Core (α : Type) := Cursor → Result (α × Cursor)
def pureCore (v : α) : Core α := fun q => .ok (v, q)
def bindCore (f : Core α) (g : α → Core β) : Core β := fun q => do
  let (x, rest) ← f q
  g x rest
~~~

`takeReply k a q` consumes the first record with that exact tag and arguments via the dependent transport in `readAt`; on mismatch or empty input it fails. Use classical equality in the logical evaluator on captured values, and prove `readAt` by constructor inversion. A witness constructs its records from the actual argument terms, so the dependent equality checks reduce by reflexivity, including at a closure argument. Ticket equality at a later wait is a separate, global constraint. Write `fCore q args` for `(fCoreAux args) q`. Generate the core of a definition by retaining its generated equation, pattern matches and branch order, lifting unchanged subcomputations with `fun q => do let x ← f args; pure (x,q)`, replacing binds by `bindCore` and replacing each selected seam invocation by `takeReply` at that site. Recursive invocations use their cores; generate the same mutual recursion groups and returning induction principles as Aeneas. For returning equations the factorization theorem at each body is by the same bind/loop induction: if the replies on the executed path equal the original generated seam results, that path gives exactly the original result, with the unused cursor suffix. Prove the converse on paths with such matching replies. At a call that observes resource identity, capacity, alias count, enumeration order or a mutable host cell, use the same recorded-reply transformation unless the instantiated model has an extensional result lemma for all reachable representations. Include such sites in the finite set before taking the transitive caller closure. Relate the erased result and writeback to the concrete resource state, including its error branches. A value equation alone cannot justify re-executing a state-sensitive observation.

Use these definitions at the following binds. The result column is the type paired with the remaining cursor under the outer `Result`. `RV α ε` denotes Rust's inner `core.result.Result α ε`.

| Definition and arguments after its cursor | Result and equation at its site |
| --- | --- |
| `installCore inp d value thm fingerprinted` | `RV Unit KernelError × Input`. Take the scoped `Limits` reply exactly at the `Limits.declaring` bind of `parse.Input.install`, including its conditional branch; the stored job retains the cancellation location. |
| `checkpointCore inp` | Generated checkpoint return including the returned receiver. Execute the flush core; only its success takes the next successful/exhausted draw reply for this process and calls the existing `checkpoint_after_flush` with that value. |
| `dispatchCore fnOnce fnMut it inp work dispatched` | `RV (Vec Dispatched) String × Input` as in `Input.dispatch_loop`. Build the worker closure on the returned term fork and selected store, then consume the `run` reply with its ticket; use the existing failed-spawn cleanup and successful append binds. |
| `waitCore h` | `RV T RecvError` on a `Handle T`. Consume the receive reply of this handle's channel. All three join sites use their actual subsequent lease, store, resource and error operations. |
| `catchCore inst s o f` | `RV R Unit × O`. Use the ticket for the executed closure on `(s,o)`, taking its successful output or the written output prefix observed by the unwind handler. |
| `claimCore queues worker` | `Option (Usize × Usize)`. Consume the result of the concrete mutex program in the refinement, tied to these queue identities. |
| `checkLoopCore t env ctx s d value thm lim` | `Terms × Store × RV Unit KernelError`. At each `Budget.from` take a pass token for `lim.cancel`, form the budget with that token, and run the fixed `check_typed` equation on it. Run budget finish, optional authorization and store writeback at that attempt. Recursion uses the original captured limits and the remaining cursor. |

Here `runAt inst f h q rest` and `waitAt h r q rest` mean `readAt` for that run or wait site with its generated argument tuple and respectively `.Ok h` or `r`. Abbreviate the analogous typed relations for the failure branches and catch. `PassTokenAt q lim tok rest` means the pass reply for that `lim`, with `tok` at offset zero and location equal to the captured token's location. Every executed check attempt consumes its own pass reply, including candidates from repeated worker submissions, cold replay and retry. A group of jobs can retain identical `Limits`.

~~~lean
inductive PollToken
  | never
  | atLoc (location : Nat) (answers : Nat → Bool) (offset : Nat)
def poll : PollToken → Bool × PollToken
  | .never => (false, .never)
  | .atLoc l answers i => (answers i, .atLoc l answers (i+1))
theorem poll_never : poll .never = (false, .never) := rfl
~~~

Implement the linked `CancelToken` with this model at the mutable-poll seam. The Rust operation reads the same relaxed atomic; its mutable receiver makes the returned token available to `Budget.beat` on every branch, including timeout, cancellation and unlimited heartbeats. Retain the identity and stream even when the kernel overwrites `reached`. Audit the two callers (`Engine.heartbeat`, `positive_loop`) and all moves of the budget. The only `Budget.from` caller is the declaration loop. `Engine.new` uses `unlimited`, and `without_native` uses `fixed`, each with `never`. Represent a real finite poll sequence by a total stream, with arbitrary unused suffix. The process history relates exactly the consumed prefix, in order, to permitted reads at that atomic by this invocation, interleaved with other readers and writes. Rust memory-order coherence constrains reads at each location; a proof must not assume monotone boolean values. `limitsBefore.cancel` is the recorded pre-call flag, `declaring` reads the TLS scope at install, and the stream belongs to one later check attempt. In each concrete witness take every executed poll false and demonstrate the corresponding legal history. The mutable poll and its linked image are an implementation dependency.

## Event semantics and the graph change

Use the following dependent encoding of an operational state. A thread frame consists of a code tag from the translated bodies, program counter (bind or case position in its equation), its live local values at their generated types and a stack of saved continuations. A pending closure is such a frame at its entry, or a suspended handler with its output slot. Use a typed finite object table: a location has an allocation ID, a tag for its representation, payload of the tag's generated type, ownership and borrow counts. The resource slots are pool/idle lists, task queues, channel send/receive endpoints and optional sent value, mutex protected payload/holder/poison, atomic histories, TLS frames, files/open streams, backing slices, worker leases, and the current public input, token and product handles. Initialize these from the stamped mode with empty public possession, empty work queues, zero checkpoint counter and the process's actual initial TLS. External file/flag values enter by their initial host observations.

Generate `InstrStep b m label m'` on these configurations from the linked equations. The rules reduce a pure bind at its actual value, enter and leave a typed callee or closure, choose the actual case of a match, propagate outer failure, and perform one enabled primitive transition on the named resource. Local computation on one lane preserves the others. A start, poll, lock, send, receive, draw, drop, catch or file step has the precondition and state update in the refinement. An unwind pops a live frame, executes its drops and resumes a handler with the current output location if permitted by the panic strategy. A non-returning thread can leave another runnable thread. Use a labeled finite reflexive transitive closure `Steps` retaining the labels in order (nil is reflexive; cons adds an `InstrStep`). Define `enter` and `leave` as the ABI call and matching ABI return labels for one public invocation. For the serial relation `Run`, `inside` is the absence of any other public ABI entry or return before `leave`, on any lane (worker labels may interleave). In `ConcurrentRun`, worker labels and overlapping public spans may interleave in the same process log subject to `DisjointLivePublic` below: at every prefix, each OS caller lane has at most one live public activation, and each `InputId` receiver has either at most one live exclusive activation (`&mut Input` or by-value `Input`) or any number of concurrent shared activations (`&Input`), never both. Between serial calls allow the recorded caller actions, background worker steps, per-lane TLS updates and external effects from the end statement; define `BetweenTrace b t ls u := Steps b t ls u ∧ ∀ l ∈ ls, BetweenLabel l`. The latter permits caller drops, per-lane scope and environmental changes and pending workers with their existing tickets; it excludes a fresh public ABI entry or return. It includes the empty interval.

~~~lean
def ReturnsAt (b : BuildIdentity) (s : Machine) (c : Call) (args : AbiArgs c)
    (r : CallReturn c) (s' : Machine) : Prop :=
  ∃ i tr, inside i tr ∧ Steps b s ([enter i c args] ++ tr ++ [leave i c r]) s'

structure Boundary (b : BuildIdentity) where
  call : Call
  args : AbiArgs call
  ret : CallReturn call
  prior start finish : Machine
  betweenLabels labels : List Label
  ticket : Nat

def HostRep (b : BuildIdentity) (s : Machine) (st : HostState) : Prop :=
  publicFields b s = st ∧ possessionMatches s st ∧ ownersMatch s st ∧
  deliveriesMatch s ∧ leasesMatch s ∧ productsMatch s st

inductive Run (b : BuildIdentity) : Machine → List (Boundary b) → Machine → Prop
  | nil (s) : Run b s [] s
  | snoc : Run b s xs x.prior → BetweenTrace b x.prior x.betweenLabels x.start →
      Steps b x.start ([enter x.ticket x.call x.args] ++ x.labels ++
        [leave x.ticket x.call x.ret]) x.finish →
      inside x.ticket x.labels → Run b s (xs ++ [x]) x.finish

inductive ReceiverAccess where
  | none
  | shared (id : InputId)
  | exclusive (id : InputId)

def receiverAccess (c : Call) (args : AbiArgs c) : ReceiverAccess :=
  -- Determined by the Rust parameter signature of `c`:
  -- `.exclusive id` whenever the Rust entry takes `&mut Input` or moves `Input`;
  -- `.shared id` whenever the Rust entry takes `&Input` (all 13 public shared-borrow
  --   entries at `f7b82d7bdb`: `get_decl`, `name_key`, `name_text`, `name_count`,
  --   `get_level`, `get_node`, `term_counts`, `count`, `visible_constant`, `declared`,
  --   `repeated`, `view_generation`, and `write_bootstrap`);
  -- `.none` otherwise (e.g., `new`, `load`, `thaw` over `&Arc<Frozen>`).

def OpenPublic (log : List Label) : List (Ticket × LaneId × ReceiverAccess) :=
  -- The unmatched `(ticket, lane, receiverAccess call args)` entries whose `enterABI`
  -- has no subsequent matching `leaveABI` in `log`.

def DisjointLivePublic (log : List Label) : Prop :=
  ∀ pre l, pre ++ [l] <+: log →
    ∀ t c args, l.op = .enterABI t c args →
      (∀ t' a', (t', l.lane, a') ∉ OpenPublic pre) ∧
      (match receiverAccess c args with
        | .none => True
        | .shared id => ∀ t' lane', (t', lane', .exclusive id) ∉ OpenPublic pre
        | .exclusive id =>
            ∀ t' lane', (t', lane', .exclusive id) ∉ OpenPublic pre ∧
              (t', lane', .shared id) ∉ OpenPublic pre)

def PublicWellBracketed (log : List Label) : Prop :=
  (∀ pre l, pre ++ [l] <+: log →
    ∀ t c ret, l.op = .leaveABI t c ret →
      ∃ args, (t, l.lane, receiverAccess c args) ∈ OpenPublic pre ∧
        ∀ pre' l', pre' ++ [l'] <+: pre → l'.op = .enterABI t c args → l'.lane = l.lane) ∧
  (∀ pre l, pre ++ [l] <+: log → l.op.isEnterOrLeaveABI →
    ∀ pre' l', pre' ++ [l'] <+: pre → l'.invocation = l.invocation → l'.lane = l.lane)

def ConcurrentRun (b : BuildIdentity) (s₀ : Machine) (log : List Label) (s : Machine) : Prop :=
  Steps b s₀ log s ∧ DisjointLivePublic log ∧ PublicWellBracketed log

def flattenRun {b : BuildIdentity} : List (Boundary b) → List Label
  | [] => []
  | x :: xs =>
      x.betweenLabels ++ [enter x.ticket x.call x.args] ++ x.labels ++
        [leave x.ticket x.call x.ret] ++ flattenRun xs

theorem Run.toConcurrent {b : BuildIdentity} {s₀ s : Machine} {xs : List (Boundary b)}
    (h : Run b s₀ xs s) : ConcurrentRun b s₀ (flattenRun xs) s
~~~

`Run` embeds into `ConcurrentRun` via `Run.toConcurrent` as the non-overlapping special case where `OpenPublic pre = []` at every `enterABI` (because `inside` forbids any other public ABI entry or return on any lane before `leave`). In `PublicWellBracketed`, every worker-lane label carries the worker's own invocation ticket (`invokeWork h t`), not the spawning public call's ticket, so the second conjunct constrains only labels bearing the public call's ticket and permits worker dispatch on other lanes. `DisjointLivePublic` states Rust's aliasing rule at the public boundary: each caller lane has at most one live public activation, and on each `InputId` receiver, at any prefix, there is either at most one live exclusive activation (`&mut Input` or by-value `Input`) or any number of concurrent shared activations (`&Input`, all thirteen public shared-borrow entries at `f7b82d7bdb`: `get_decl`, `name_key`, `name_text`, `name_count`, `get_level`, `get_node`, `term_counts`, `count` at `parse.rs:431–461`, `visible_constant`, `declared`, `repeated`, `view_generation` at `parse/views.rs:684,822,850,862`, and `write_bootstrap` at `snapshot.rs:185` / `worker.rs:1987,2309`), never both; shared product handles such as `&Arc<snapshot::Frozen>` passed to concurrent `thaw` calls (`elab/src/kernel/worker.rs:1804`) have `receiverAccess = .none` and may overlap freely. Shared entries leave the receiver's projected value unchanged and need no relative order among themselves on that receiver. For any caller written in safe Rust, `DisjointLivePublic` follows directly from the `&Input`, `&mut Input`, and owned-`Input` parameter signatures and holds for every execution rather than being an extra assumption on the host. Overlapping public spans are **not** reduced to a serialization lemma ("every concurrent run equals some serial interleaving"): two overlapping `begin_module_artifact` calls on distinct inputs each draw twice from the one process counter `CHECKPOINTS` (`parse/transaction.rs:8`, `artifact/mod.rs:213-214`), so interleaved execution can yield owners `(1, 3)` and `(2, 4)`, whereas every serial order assigns consecutive owners to at least one call and can never reproduce those replies. Instead, `ConcurrentRun` and the equational graph operate directly on the one interleaved process log (`ValidLog`), proving that every completed call's body equation (`BodyEq`) and every receiver's session/module theorem hold unchanged.

`AbiArgs c` are the actual arguments to the entry represented by `c`, including typed receiver/borrowed token resolved by the public handle table; entry checks they are those designated by `c`. `publicFields` projects the named stores, active owner event lists, fresh public ID counters, current thread scope and product registry. `possessionMatches`, `ownersMatch`, `deliveriesMatch`, `leasesMatch` and `productsMatch` are respectively the input/token presence/move equations, injective draw association and stack equations, unique channel/closure/outcome relation, live-fork-to-retirement association, and immutable product/alias equations in the boundary relation table. A label includes lane and invocation IDs, typed primitive arguments and result, object names, and ordered effects. `project x` uses its pre/post public fields and original return, caller drops in `x.betweenLabels`, with the entry-state equations checked against `x.start` and the preceding public post-state obtained from `x.prior`, and the actual map delta, moves, limits and file observations specified above.

The equational graph retains a chronological resource trace in `Runtime`, with per-lane cursors and outstanding deliveries. Its records are checked by replaying the primitive resource transitions and their call/return IDs. `CoreGraph b σ st ev σ'` requires `HostFrameBetween st ev.hostObs ev.pre`, the entry's frame/move/update equations from `StepGraph`, and its returning core equation on the projected lane's replies, ending at that lane's suffix. It also checks the closure cores of all execution segments posted to the log, retaining an unfinished frame across a boundary. A completed wait refers to exactly one earlier delivery. A caught unwind matches the *prefix* of that callback's actual reductions up to the unwind; constrain its writes there. For each pass, check its stream against the thread labels and the final budget cursor before `into_parts`. Retain the global ordering across lanes and require every supplied label to have been consumed exactly once by an instruction, or retained as an outstanding continuation. This definition checks core equations against the log; it does not quantify over an operational `Run`.

### The resource log

`ExecPinned` on consuming equations (defined concurrently as `∃ σ, ExecToConcurrent b p σ` below, with serial `ExecPinnedSerial` embedding via `ExecTo.toConcurrent`) is normative for both witnesses, the two host suppliers and the public soundness statements. The second presentation supplies forward and reverse adequacy for reference executions. Implement it after the first presentation and its witnesses. The two presentations share the following resource transitions. The operational interpreter takes one instruction at a time; the equational checker verifies each lane's complete or suspended call against its body equation and its own projection of a common trace.

Use nominal IDs (natural numbers indexed by process incarnation and kind) for lanes, channels, endpoints, allocations, output slots, invocation tickets, locks and scopes. A resource reference has a type tag from the finite generated signature. `Cell k` below has the type for that tag: for a channel of `T` it contains a FIFO of `T` and the live endpoints, for a mutex of `T` its holder, poison bit and `T`, and for an output slot of `T` the current `T`. `Local` holds the lane's scope stack, bound pool, stack of active invocation tickets and typed continuation at its current return or suspension point. `CellKey` includes the kind, incarnation and type. Fresh allocations consume a monotone per-kind ID even when later released. Store only the externally visible fields of a Rust object that survive the erasure in the host heap, keeping the value itself in the typed cell where needed. A hidden runtime at a public boundary is

~~~lean
structure Resources where
  cell : (k : CellKey) → Option (Cell k)
  lane : LaneId → Option Local
  next : IdKind → Nat
  counter : UInt64
  public : HostState
structure Runtime where
  base : Resources
  now : Resources
  log : List Label
  atom : AtomicExecution
~~~

`base` is the state before any call. `InitialResources b R` requires `R.public = HostState.empty`, zero draws, fresh allocation counters, and the mode's initial main thread with default TLS and its existing process objects (including the never flag at false). Files, pools and externally provided handles are initialized with their stamped representations and permitted outside contents. The represented resources of background threads survive public boundaries. `AtomicExecution` gives the events' location, modification order on writes at each location, reads-from edges and the actual synchronization order of locks, threads and channels. A validity check on a finite prefix admits a restriction of a consistent execution. Require initialized reads, value equality to the source write, sequenced-before and synchronizes-with edges in happens-before, and Rust's read/read, write/read, read/write and write/write coherence at each atomic. Keep this same witness across extensions (a fresh witness for a new finite prefix can restrict to the prior one on recorded events). A poll at the immutable never location always reads its initial false. No assumption of sequential consistency for a relaxed poll enters this relation.

Define `Label` as a tagged sum, with lane and unique event position on every constructor. Entry/return labels carry their `Site`, typed arguments/result and invocation ticket. Primitive labels also give the names and typed values in this table. The `Prim b atom R l R'` constructors have **exactly** the guards and updates in the table: lookup of a named live cell, endpoint, output or scope is required at its declared type. `R[key := value]` updates only the named slot. Extend the table with the stamped per-use linked models in the refinement under `library`. A pure library value case requires its linked equation, and a resource observation executes its corresponding cell transition. There is no constructor accepting an unconstrained library reply.

| Constructor (besides lane and event position) | Guard, result and update |
| --- | --- |
| `draw answer` | Read `n = R.counter`. If `n = UInt64.max`, require `answer = none` and `R' = R`. Otherwise require `answer = some (n+1)` and `R' = {R with counter := n+1}`. The actual fetch-update supplies the linearization point. |
| `channelNew c tx rx`, `cloneSender tx tx'`, `dropEnd e` | Allocate a fresh empty FIFO and its live endpoints, clone only a live sender onto the same channel, or remove that live endpoint. Dropping the receiver drops buffered values and their captures in Rust drop order. |
| `send tx v sent`, `recv rx reply` | Sending on a live sender with a live receiver appends the moved value and returns success; otherwise return the original value as the send error. With a nonempty queue, receive removes and returns its front. At an empty queue, disconnect is enabled exactly when all senders have dropped. Otherwise a waiting lane has no completed receive. Synchronous or try-receive sites use their own rendezvous or empty-return transition. |
| `lock m`, `unlock m value poison` | Acquire only a free mutex, recording holder and its entry panic state (recover the value where Rust calls `into_inner`). Release only from the holder, with its current protected value. Set poison on the unwind branch according to the panic state recorded by the guard; a normal unlock preserves the bit. |
| `scopePush limits`, `scopePop`, `declaring reply`, `poolBind p` | Push the previous limits and install the new ones on that lane, restore at the guard's drop, read exactly its current limits, or set its bound pool to the live pool. Capturing the limits moves the flag location with them. |
| `flagWrite loc v`, `poll loc source bit`, `pass t loc tok` | A write contributes the named modification at a writable outside flag. A poll reads from its source in the common atomic witness with the returned bit. A pass at `Budget.from` starts the token for that actual location and ticket with offset zero. Each executed poll consumes its next answer and increments the offset, except `never` which stays fixed. Finish checks the entire consumed prefix. |
| `enter t parent code args`, `leave t ret`, `unwind t err`, `drop loc` | Allocate a fresh call ticket, push its typed code/arguments/captures, and enter its body. A normal return pops exactly that frame and writes its result at its parent continuation. An unwind on a permitted build pops frames through their actual drop blocks, recording the writes and released handles. A drop uses its live incarnation once. Abort has no resuming label. |
| `registerWork h chan work`, `spawn lane start res`, `invokeWork h t` | Register the unique delivery with its channel, owned closure and captures. Create the new lane only on successful spawn; refusal follows disposal of the task by the spawning path. An idle thread is selected by the pool's locked last-pop; a failed enqueue preserves the same task. Start a worker closure once on the selected lane from that actual delivered task; retain the association between channel, ticket and captured closure. Pool reuse, idle-before-send and disconnect are the lower-level lock, drop and channel steps of checkers.rs. |
| `slotWrite k value`, `catchEnter t child k`, `catchOk t r`, `catchErr t` | Write the slot only from its exclusive borrower. Catch enters with its actual state and output slot. A normal catch consumes the child's matching normal return and reads the final slot. A panic caught on an unwind-capable build consumes the child's unwinding segment and reads its slot after unwinding. A process abort, or a suspended child, produces no catch return. |
| `claim queues q lo hi` | Check the successful or empty claim against the locked interval reads and writes in the concrete local/split-victim program in the host refinement. The event names the mutex segments that effected the claim; each such segment can be used once. |
| `library site a v`, `external effect` | Execute the selected site's linked resource/representation transition and typed continuation, or one allowed between-call action (caller drop, TLS, external input or file action). File operations name handles and backing incarnations; a rename transfers the object found at the source pathname at that point. Only the affected cells and outside resources may change. |

**Every return site has a contract.** `Replays` constrains the reply of each return-site label by the row of its site kind; the match over site kinds has no default arm. For `.exclusive k` with argument `a`, the reply `(o, back)` satisfies `o = some x → x = a ∧ ∀ y, back (some y) = y` and `o = none → back none = a`. For the two capacity sites the reply is unconstrained. For `declaring`, `pass` and `draw` the contracts are `DeclaringReply`, the token's start and location, and `DrawAt`. For `claim`, `run`, `wait` and `catchWorker` they are the rows of the table above, and the code of a work ticket is `workerEntryCode`; `ConcurrentRuntime` pins `code (.site ..)` and `code (.work ..)` as it pins `codeAbi`.

**A source equation only through a proved transfer.** `Matches sourceCall` is not assumed and `Factors.recover` is not used. `FunsExternal.lean` defines `alloc.sync.Arc.get_mut a` as `ok (some a, fun o => o.getD a)`. The definition is a proof device and no trusted object depends on it: the generator refuses a core or an arm equation that calls the symbol, so every reach of it is a wired `.exclusive` site. The law `o = some x → x = a ∧ ∀ y, back (some y) = y`, `o = none → back none = a` is a theorem about the definition and not a field of `ExtractionAndHostPremises`.

With the definition, `arc_exclusive_mut` (`kernel/src/verified_exclusive.rs:4-6`, `Arc::get_mut` followed by `expect`) has the transfer `exclusiveBody q a = ok (r, q') → CursorContractsOK q → arc_exclusive_mut a = ok r`: a `none` reply ends the body at `expect`, and a `some` reply is `a` with a write-back that the body applies only to `some y`, where it is the identity. The generator proves the same transfer, `fCore q args = ok (r, q') → CursorContractsOK q → f args = ok r`, for each function whose sites are all reached through `arc_exclusive_mut` or through a callee that has its own transfer, by the bind and loop induction of the factorization theorem. A lemma on `Kernel.Funs` applies to a returning run through this transfer. A call whose body is a lift of a function that reaches no site keeps its source equation.

A function that branches on a site's reply (a matched `Arc::get_mut`, a capacity read) has a transfer only where both branches return the same result, proved at that site under the hypotheses the proof needs. Otherwise its simulation lemma is stated on its generated body, for every cursor whose replies satisfy the contracts.

**The std calls of the kernel that observe a reference count or a capacity,** at `fd7185ea7f`, each with the form its simulation takes. A body-level leaf puts on bodies only the functions on a call chain from an arm of `Call` down to it; every other callee of those functions keeps its transfer.

| Std call | Where | Form |
|---|---|---|
| `Arc::get_mut` unwrapped by `expect` | `arc_exclusive_mut` (`verified_exclusive.rs:4-6`), called from `env.rs:306-325, 853`, `verified_arena.rs:48, 72, 110, 134, 149`, `verified_interner.rs:128, 141, 155, 203` | Transfer. |
| `Arc::get_mut` matched, both branches return the same result | `Environment::record_new_name` (`env.rs:635`), `Environment::insert_arc` (`env.rs:809`) | Transfer, after one lemma each that `Map::insert_if_absent` agrees with `contains_key` followed by `insert`. |
| `Arc::get_mut` matched, the branches differ | `Environment::save_decls` (`env.rs:870`: an undo mark or a held clone); `pages_mut` (`storage.rs:447, 460`) and `Pages::trim` (`storage/page_cache.rs:88`) | Body-level leaves. The chain to `save_decls` is `declare`, `declare_inner` (`declaration.rs:223, 257`), `inductive::add_typed`, `check_block`, `check_block_with_store` (`inductive.rs:721, 762, 774`), `generate_nested` (`inductive.rs:3753`) and `Input::with_saved_decls` (`parse.rs:2867`), with their loops and closures; inside the callback the two branches differ in the ledger's hold and the map's undo mark, so `with_saved_decls` has no transfer as a whole. The chain to the other three is the page trim under `Input::release_checking_memory` (`parse.rs:2627`, `parse/pages.rs:10`). |
| `Arc::make_mut` | `env.rs:860, 866, 892, 908`, on `Map<Name, Arc<Decl>>` and `Map<Arc<str>, Name>` | No site: the reply is a function of the value, and `Arc.make_mut` is a model definition. A proved lemma `Map.clone m = ok m` over the models of `HashMap::clone` and `HashSet::clone` (`models/KernelModel/Collections.lean`) backs the definition at these two types. |
| `Arc::strong_count` | `Map::shared_page_bytes` (`storage.rs:529`), `Pages::is_shared` (`storage/page_cache.rs:83`) | Body-level leaves, on the freeze of a thaw (`snapshot/thaw.rs:44`) and on the page trim. The reply is unconstrained. |
| `Arc::ptr_eq` | `Storage::image_prefix_all` (`scope_backend.rs:1043-1047, 1058`), `shared_base_image` (`snapshot/encode.rs:46-49`) | Body-level leaves, on the snapshot writer. |
| A capacity read whose two branches return the same result | `Base::append` (`storage.rs:224`), `Cache::release` (`verified_cache.rs:60`), `Interner::clear_local` (`verified_interner.rs:108`) | Transfer, after one lemma each. |
| A capacity read into `Store::size` | `nbe.rs:444, 926, 937`, `table.rs:156, 286`, `nbe/env_index.rs:156`, `storage.rs:205-206, 578`, `verified_arena.rs:22`, `verified_interner.rs:62, 64` | `Store::size` is read as one site, `storeSize` (argument the store, reply a `usize`, no contract), not as its inner capacity reads: the extracted function returns only the number, and the generator refuses the build unless its body reaches nothing but capacity reads and pure code and the symbol is called in no core. Body-level at its one reader, `check_one` (`parse.rs:3581`, the budget's decision after the verdict, whose lemma covers all three of the budget's actions for every reply). The engine reads no capacity: `Engine::observe_whnf` branches on `Store::live_size` (`nbe.rs:4023`, defined at `:1069`), which is lengths only, and `sparse_bytes` counts lengths (`nbe.rs:2547, 2649`), so a function that runs the engine keeps its transfer. |
| The footprint of a decoded page | `snapshot::pages::decoded_bytes` (`snapshot/pages.rs:14-16`): `size_of_val` of the page and each record's `indirect_bytes`, which reads `String::capacity` | `decoded_bytes` is read as one site, `decodedBytes k` for the record kind `k` (argument the page, reply a `usize`, no contract; `Host/Instructions.lean:140, 167, 194, 223` at `repin-c34cd01426` `0fb6cc7806`), not as its inner reads: the generator refuses the build unless its body reaches nothing but those reads and pure code and the symbol is called in no core. Body-level at its one reader, `Cache::decode_page` (`storage/page_cache.rs:143-162`), where the reply only enters the resident accounting. On the source side `core::mem::size_of_val` is a proof device returning zero under the same core/arm ban as the other devices, so the source `decoded_bytes` returns. |

**`core::mem::size_of` and the word size of the target.** `core::mem::size_of` is left opaque by the extraction and is called in cores (the byte counts of `nbe.rs:1071-1074, 2166-2190, 2547, 2649`), so it cannot be a proof device. `ExtractionAndHostPremises` carries three statements about it and the target, none about the kernel (`EndStatement/Statement.lean:933-937` at `repin-c34cd01426` `711b903dc7`): `sizeOfTotal : ∀ T, ∃ n, core.mem.size_of T = ok n` (the call returns for every type), `sizeOfUsize : core.mem.size_of Usize = ok 8#usize`, and `platform64 : System.Platform.numBits = 64`. The scope they fix is a 64-bit target. `sizeOfTotal` is what makes a source function that counts bytes return, which the transfer of `Pages::get` needs because the source decodes and measures a page on every read while the body does so only on a miss. That the source `decoded_bytes` returns on a decoded page is proved from these premises and the decoders, with no condition on the image: every number and string a record decoder builds comes from a byte range whose length is one `u32` word (`snapshot/decode.rs:42-48`), so `BigUint::bits` of a decoded number is in range. `sizeOfUsize` gives the checked `2 * size_of::<usize>()` of `ARC_HEADER` (`snapshot/pages.rs:18`) its value; `platform64` is the one source of the `numBits = 64` hypothesis of the image and term-unpacking lemmas.

**Standard library synchronization cells (`OnceLock`, `Mutex`, `MutexGuard`).** Every row in the table below is a generic contract of the named Rust standard library method for any `T` and any caller, no stronger than what `std` documents. Lean lines cited in this table and in the list after it are at `repin-c34cd01426` `300fcc717a`. A `OnceLock` and a `Mutex` are named by a host cell whose live content is not part of the Lean value: `OnceLock T` is `⟨cell⟩`, `Mutex T` is `⟨cell, init⟩` (with `init` the value passed to `Mutex::new`, unread by any host row), and `MutexGuard T` is `⟨cell, val⟩`, the holder's view of the protected value. `MutexGuard::deref` and `MutexGuard::deref_mut` are pure accessors on the holder's `g.val` (not sites); the mutex cell is updated when the guard drops.

| Std method | Assumed host row |
|---|---|
| `OnceLock::new` | Allocates a fresh empty cell (`none`); the reply is `⟨fresh⟩`. |
| `OnceLock::get_or_init c f` | On a non-empty cell (`some v`), `f` does not run, the cell is unchanged, and the reply is `v`. On an empty cell, `f` may run as a callee; when `f` returns `v` with the cell still empty, the cell becomes `some v`; a panic in `f` does not write to the cell. The call returns only when the cell holds a value, and the reply is that value. `std` serializes concurrent callers so one closure runs and waiters block, which is a special case. |
| `OnceLock::take c` | On exclusive access, reads `content : Option T`, sets cell `c` to `none`, and replies `(content, c)`. |
| `OnceLock::get_mut c` (+ borrow-end write-back `back o'`) | Two-phase exclusive borrow, the same shape as `Arc::get_mut`'s `getMut`/`writeBack` (`Host/ArcCells.lean:94`, `Host/ArcEvents.lean:16, 56-61`). Entry reads `content : Option T` from cell `c`, records the borrow on `c`, and replies `(content, back)`. At borrow end (`back o'`), cell `c`, which must still be as the entry left it for this borrower, takes `o'`, the borrow is released and the reply is `c`. That `o'` has the shape of `content` (`none` exactly when `content` is `none`) is a fact about the caller, proved in its body lemma; the row does not assume it. |
| `Mutex::new v` | Allocates a fresh unlocked, unpoisoned mutex cell holding `v`; the reply is `⟨fresh, v⟩`. |
| `Mutex::lock m` | The `lock` row of the table above (`Host/Cells.lean:97-100`): on a free mutex cell `m.cell`, acquires it (recording holder and entry panic state) and replies `Ok ⟨m.cell, current⟩` if unpoisoned or `Err (PoisonError ⟨m.cell, current⟩)` if poisoned. |
| `Drop::drop` on `MutexGuard<T>` (`core::mem::drop::<MutexGuard<T>> g`) | The `unlock` row of the table above (`Host/Cells.lean:102-106`): releases `g.cell` held by the current lane with protected value `g.val`, preserving poison on normal return and setting poison on unwind according to the entry panic state. |

**Application wiring and proved invariants for `storage/page_cache.rs`** (at `kernel-proof-fixes-1` `fd7185ea7f`). Nothing below is assumed of `std`; every item is either checked by the generator/extraction gates or proved against the generic rows above:

- *Guard-to-unlock discipline (generator + LLBC gate):* `storage::page_cache::unlock` (`page_cache.rs:193-195`) is extracted, not opaque; the generator checks that its body is `core::mem::drop` applied to its `MutexGuard` argument (so wiring calls to `unlock` executes the `Drop::drop` on `MutexGuard<T>` row above) and refuses the build otherwise. An LLBC drop gate checks that no value of type `MutexGuard` is dropped anywhere in the crate outside `page_cache::unlock` and the opaque worker code, mechanically checking that every `lock` in `page_cache.rs` (`:149-151, 163-166, 170-172, 178-180`, and the test-only `:185-187`) passes its guard to `unlock` on every returning path.
- *`OnceLock::get_mut` write-back (generator wiring + body proof):* the generator wires every application of `get_mut_back arg` to the borrow-end write-back transition of the `OnceLock::get_mut` row above and refuses the build if the back function escapes or is not applied on every returning path (covering both arms of `take_slot`, `Funs.lean:107363, 107371`). In `take_slot`'s body lemma, the proof shows `sub1 = sub` (`OnceLock::take` returns `(o1, ol2)` with `ol2 = ol1` by its row, and `Slice.index_mut_usize`'s write-back puts `ol2` where `ol1` was), deriving that the outer super-block cell remains `some sub`.
- *Source-side proof devices, `Pages::get` transfer, and `arenaCell` pinning (generator ban + M6 proof):* on the source side, `OnceLock.{new, get_or_init, get_mut, take}` and `Mutex.{new, lock}` in `FunsExternal.lean` are untrusted proof devices under the same core/arm ban as `alloc.sync.Arc.get_mut` (`refuse_in_cores`): `OnceLock.new` is `ok ⟨0⟩`, `OnceLock.get_or_init _ f` runs `f`, `OnceLock.get_mut` and `take` give `none`, `Mutex.new v` is `ok ⟨0, v⟩`, and `Mutex.lock m` is `Ok ⟨m.cell, m.init⟩`. The capacity symbols are defined likewise so that a source function that reads one returns: `Vec::capacity` gives the length, and `String::capacity`, whose only readers are the footprints inside `decoded_bytes`, gives zero like `size_of_val` (`FunsExternal.lean:1456-1457, 1466-1467` at `repin-c34cd01426` `711b903dc7`). With these, the source `Pages.get` computes the decoding of the image, and its transfer holds by the proved host invariant that every initialized slot and every parked page holds the decoding of its page. A function that allocates a cell (`Cache::new`, so `Pages::new` and `Pages::renewed`) has no transfer; `Cache::trim` and the resident accounting are body-level. Two end-statement definitions reach these devices: `arenaCell` (`Decode.lean:63`, through `Arena.try_get` on a packed base) and `lookupDeclInMap` (`EndStatement/Calls.lean:218`, the extracted `Map.get` on the declarations, whose mapped base reads its records through the same pages). The end statement concludes `some` of both, so each needs its meaning fixed by a proved lemma under the invariant that the `Pages` value's mutex was created with nothing parked (an invariant of every `Cache::new`): for `i` in the packed prefix, `arenaCell a i = some (ArenaRecord.record.decode image i)`; and `lookupDeclInMap` on a mapped base returns the record the image's declaration index gives for the key, decoded the same way.

Implement the primitive relation as a finite tagged instruction family. Here `Spec l` is the row selected by the constructor of `l`; its guard and update are the equations in that row. Check the actual return carried by the label in the guard. Use functional single-cell updates (including typed transitions for moves and the allocation counter). The following Lean equations fix the encoding; `args` and `ans` are dependent on the constructor.

~~~lean
inductive ResourceOp
  | draw | channelNew | cloneSender | dropEnd | send | recv
  | lock | unlock | scopePush | scopePop | declaring | poolBind
  | flagWrite | poll | pass | enter | leave | unwind | drop
  | registerWork | spawn | invokeWork | slotWrite | catchEnter | catchOk | catchErr
  | claim | library (site : Site) | external (kind : OutsideOp)
structure Label where
  lane : LaneId
  invocation : Ticket
  op : ResourceOp
  args : ResourceArgs op
  ans : ResourceAnswer op args
structure EffectSpec (l : Label) where
  enabled : Resources → Prop
  after : Resources → Resources
def Prim (b : BuildIdentity) (a : AtomicExecution) (R : Resources)
    (l : Label) (T : Resources) : Prop :=
  (ruleFor b a l).enabled R ∧ T = (ruleFor b a l).after R
~~~

`ruleFor` is the exhaustive match on `l.op` in the table. For example the draw guard is `l.ans = R.counter.toNat.succ.toUInt64?` (checked conversion, none on overflow) and the update is `{ R with counter := l.ans.getD R.counter }`. The declaring guard is `l.ans = currentLimits R l.lane` and the update is identity. For unwind, the error is in the label; individual frame pops and drops carry their own labels. The run/spawn, channel and file labels carry the selected environment reply, so the update is a function once the label is fixed. Blocked lanes produce no completion labels until enabled. `enterABI` and `leaveABI` are `enter` and `leave` specialized to a public code tag; their typed arguments are the original `Call` arguments and `CallReturn`.

For a primitive implemented as a composition (notably catch, claim and pool run), its entry/exit labels bracket the subevents; the bracket checks the result but performs no second queue, slot or counter mutation. Each ordinary return matches the most recent open call on its lane. The callback’s ticket also names its delivery or handler. A posted task may start, send and even finish before the parent returns its handle.

~~~lean
inductive Replays (b : BuildIdentity) (a : AtomicExecution) :
    Resources → List Label → Resources → Prop
  | nil : Replays b a R [] R
  | cons : Prim b a R l T → Replays b a T ls U → Replays b a R (l :: ls) U

def InitialRuntime (b : BuildIdentity) (σ : Runtime) : Prop :=
  InitialResources b σ.base ∧ σ.now = σ.base ∧ σ.log = [] ∧ AtomicOK σ.atom []

def ValidLog (b : BuildIdentity) (ls : List Label) : Prop :=
  ∃ R a T, InitialResources b R ∧ AtomicOK a ls ∧ Replays b a R ls T ∧
    BodySlices b R ls T

def CoreGraph (b : BuildIdentity) (σ : Runtime) (st : HostState)
    (ev : CallEvent) (τ : Runtime) : Prop :=
  ∃ (w : ArmWitness ev) between inner i,
    let span := between ++ [enterABI i ev.call] ++ inner ++ [leaveABI i ev.call ev.ret]
    σ.now.public = st ∧ τ.base = σ.base ∧ τ.log = σ.log ++ span ∧
    ExtendsOn τ.atom σ.atom σ.log ∧ AtomicOK τ.atom τ.log ∧
    Replays b τ.atom σ.now span τ.now ∧ BodySlices b σ.base τ.log τ.now ∧
    BetweenOnly between ∧ InsideABI i inner ∧
    BoundaryProjection i between inner σ.now τ.now = ev ∧
    HostFrameBetween st ev.hostObs ev.pre ∧ RetainedFrame ev w ∧
    BodyEq b i ev w inner ∧ τ.now.public = ev.post
~~~

`BodyEq` is the dependent match on `ev.call` in the operation table below. Mechanically split each original `StepGraph` arm at the outer entry result equation. `RetainedFrame` is the same arm with that equation deleted: keep the original argument and receiver lookups, result decomposition, state updates, frame and possession equations, including on refusal. The arm’s original existential results and mutable outputs form `w : ArmWitness ev`; both predicates use it. The body equation calls that arm's derived core on the actual entry arguments and the cursor of reached recorded sites in `inner` for the public ticket `i` on its lane, flattening intervening ordinary callees until a replaced seam is reached; the result is `.ok ((ret, mutableOutputs), [])`, in that arm’s original packing. With zero effect sites the only cursor is empty and the equation reduces to the generated call. `BoundaryProjection` reads entry/exit values at those labels and takes the documented moves, limits, ordered deltas and drops there. No proof of a later semantic judgment is an argument.

`BodySlices b R ls T` is the conjunction for all entered invocations in `ls`. Pair their entry/return or unwind by lane, ticket and parent. For each activation flatten ordinary generated callees as in the core transformation and project the completed recorded sites in evaluation order. A compound seam supplies its summary once to the enclosing equation; its interior has its own check. An ordinary nested activation may inspect the same cursor slice in its factorization lemma. The global trace records each event once. For a finished invocation check its generated core with exactly those replies, the entry captures and arguments, the stated normal result and empty suffix. For a suspended or unwound invocation, interpret the same core through the recorded sequence of binds, matches and immediate-child entries only as far as its saved continuation or the first failing/unwinding instruction. Its live locals, outstanding child and output slot equal the frame in `T` or the frame at unwind. A lane at a pure loop can stutter in a suspended prefix. Require a disjoint partition of the labels into typed primitive actions, call brackets, and the allowed external actions; every action belongs to precisely the lane, invocation and site at its program position. This check is by equations over the core and its finite prefixes; a pure call that did not return cannot provide a received value. `BetweenOnly` and `InsideABI` check the same public-lane restrictions as `BetweenTrace` and `inside` above. `ValidLog` can terminate with live workers.

In the worker law quantify over positions bearing the indicated typed labels in this log. `MatchingSuccess ls run wait` matches the successful submission and receive for the very same fresh handle, channel and task. `Delivered ls h t` requires its `registerWork`, `invokeWork` and the send by that invocation consumed by the indicated wait; the handle has one consuming wait. `CallOnceAt ls t f a r` requires at the identified invocation the `enter` label for `f,a` and its matching normal `leave` with `r`. `CaughtOK` analogously requires the catch entry with the child's ticket, its successful return, and the actual pair produced by the handler. All four predicates are projections or equality tests on existing events. They contain no fabricated re-execution of the closure.

~~~lean
def StepPinned (b : BuildIdentity) (σ : Runtime) (st : HostState)
    (ev : CallEvent) (σ' : Runtime) : Prop :=
  b.kernel = extractedImage ∧ CoreGraph b σ st ev σ'
inductive ExecTo (b : BuildIdentity) : RustPrefix → Runtime → Prop
  | nil : InitialRuntime b σ → ExecTo b [] σ
  | snoc : ExecTo b p σ → StepPinned b σ (endState p) ev σ' →
      ExecTo b (p ++ [ev]) σ'
def ExecPinnedSerial (b : BuildIdentity) (p : RustPrefix) : Prop := ∃ σ, ExecTo b p σ

theorem returned_step_adequate (pin : b.kernel = extractedImage) (rep : HostRep b s st) (corr : RelRuntime s σ)
    (xb : ReturnedBoundary b s x) :
    ∃ σ', StepPinned b σ st (project x) σ' ∧ RelRuntime x.finish σ' ∧
      HostRep b x.finish (project x).post
theorem returned_prefix_adequate (pin : b.kernel = extractedImage) (hi : InitialMachine b s₀) (h : Run b s₀ xs s) :
    ExecPinnedSerial b (xs.map project) ∧ HostRep b s (endState (xs.map project))
theorem linked_prefix_lifts (pin : b.kernel = extractedImage) (h : ExecPinnedSerial b p) :
    ∃ s₀ xs s, InitialMachine b s₀ ∧ Run b s₀ xs s ∧ xs.map project = p
~~~

`ReturnedBoundary b s x` is `s = x.prior` together with the recorded between-call trace, the matching entry-to-return trace and the interior-label condition of `Run.snoc`. The initial process is at the boundary before the first caller action and projects to `HostState.empty`. The first between-call segment accounts for scope changes. On a nonempty prefix the previous projected post-state supplies the next segment’s start. `RelRuntime` relates the last resource states of the chronological log to the machine, the current frame at each lane's cursor and corresponding public possession. `InitialRuntime` is the empty log and corresponding initial resource state. The stamped instance throughout these lemmas fixes `b.kernel = extractedImage`. Prove the forward simulation by prefixing one executed bind to the core's consuming equation. Prove the reverse by reconstructing the instruction segment for each consumed reply in its original interleaving, by induction on the finite reduction/callback derivation. The recovered `Run` is an execution of the reference interpreter. Real execution coverage is the separate reviewed Rust, OS and hardware correspondence.

### Overlapping public spans on distinct receivers

In an elaborator endpoint process (`elab/src/kernel/worker.rs` at `f7b82d7bdb`), the base holds `frozen: Option<Arc<snapshot::Frozen>>` (`:1537`), `open_session` freezes the base input (`:1719`), thaws the base onward (`:1721`), and passes a clone of the frozen handle to the session (`:1743`); `session_thread` (`:1749–1769`, launched via the starter thread at `:1783–1795`) serves each session on its own thread, where `serve_session` thaws its `Input` (`:1804`) and drops its frozen handle (`:1805`). Covering these runs is a named obligation — **overlapping public spans on distinct receivers** — realized directly over the common process log rather than by a serialization lemma.

In the equational presentation (`Leap.Host.Occurrence` / `Leap.Host.Generated`), `BoundaryStep`, `PublicStep`, and `ActivationStep` are concurrent across lanes. The concurrent execution relation allows multiple public spans to overlap on distinct receivers and distinct OS caller lanes within one common `Runtime` (`ValidLog b σ.log`):

1. **Common process log and `ExecToConcurrent`.** Every reply from shared state is taken at its own linearization point in `ValidLog b σ.log`, and each activation consumes its replies on its own cursor (`cursorFor`). `HostState` (`Calls.lean:152–159`, `limits` at `:159`, `kernel-end-statement.md` §1.1) does **not** change: `HostFrameBetween` (`Calls.lean:372–379`) already sets `pre.limits = obs.limitsBefore` without constraining it from the prior `st.limits`, so each call's `obs.limitsBefore` is the entering caller lane's TLS limits read from `Resources.lane` at `enterABI` (as `PublicStep` already reads them at `Host/PublicReplay.lean:27–29`), with no enter/return-count seriality guard blocking concurrent entries on other lanes and receivers.
2. **Return-ordered prefix with rename-keyed file products.** The projected `RustPrefix` `p` lists completed public calls in **return order** (`leaveABI` order via `PublicOps.leave`), preserving `Calls.lean`'s positional identifier assignment (`ret = pre.nextInputId`, `Calls.lean:407–416`), monotone prefix extension (`snoc` on `leaveABI`), and the existing `PublicStep` invariant (`t.public = s.public` on non-ABI labels; `PublicOps.{enter,leave,drop}` already receives `history : List (Label A p)`). For in-memory calls on distinct receivers, return order already respects per-receiver exclusive order and `freeze`-before-`thaw` (a `thaw` starts only after `freeze` returned), while overlapping shared-borrow reads leave the receiver's projected value unchanged. For file publications, `snapshot::create` / `write` and `write_bootstrap` atomically `fs::rename` `path.<pid>.tmp` into place **before** `prune_bases` and return (`kernel/src/snapshot.rs:104–110,119–134,185–194`). For `load_mapped` and `load_bootstrap_mapped`, the caller maps the file and supplies the backing (`snapshot.rs:167–169,199`), so an overlapping caller can map the renamed file and complete a load `r` before writer `w` returns (`index(w) > index(r)` in `p`), and `w` can also return `Err` from `prune_bases` or fail to return after a successful rename. Write `t_acq(r)` for the position in `σ.log` of the open/map acquisition label of the mapped backing supplied to `r` (which may precede `enterABI(r)`). Each file product is keyed on its **`fs::rename` label** in `σ.log` by the activation `w` that performed it (returned or not), with writer selection matching by bytes and format identity at strictly earlier **`σ.log` position `t_ren(w) < t_acq(r)`** rather than by return-order index `index(w) < index(r)` (companion amendment in [`image-interface.md`](image-interface.md#selection-and-source-judgments)). This matches the boundary relation above ("Each product refers to its creating event or successful destination rename") and `image-interface.md` ("A rename publishes at the private writer cut even on a later returned I/O error", retaining the writer's exact projection and journal cut at the `rename` label). When `w` has not yet returned in `σ.log`, its private cut is obtained from the suspended activation's executed prefix in `BodySlices` up through the `rename` label. One unified well-founded termination measure covers both `module-interface.md` and `image-interface.md`: the `σ.log` position of the selected product's availability label — `fs::rename` for a file publication, `leaveABI` for an in-memory section product (section bytes leave `commit_module_artifact` only through its `Result<Section>` return value at `kernel/src/artifact/io.rs:21–29`, with no file write), and the freeze allocation/`leaveABI` for a frozen base. Because `p` is in return order, index order on returned events in `p` coincides with `leaveABI` order in `σ.log`.
3. **Definitions, embedding, and concurrent adequacy.** Define `projectConcurrent b σ : RustPrefix` as the list of `CallEvent`s projected at each `leaveABI` in `σ.log` in chronological (`leaveABI`) order, where each call's `obs.limitsBefore` comes from its entering lane's TLS at `enterABI` and each call's `BodyEq` is evaluated on `cursorFor i σ.log` (a `CallEvent` carries no chosen file writer; writer selection is performed by `image-interface.md` over `σ.log`). Write `projectConcurrentLog b log` for the same projection on an operational `ConcurrentRun` log. The six helpers in `CompletedPublicEq` and `leave_at_endState` are:
   - `HasMatchedPublic log i c args ret`: `log` contains `enterABI i c args` followed by its matching `leaveABI i c ret` on the same lane.
   - `eventAtLeave b σ i`: the `CallEvent` projected for completed activation `i` at its `leaveABI` in `σ.log`.
   - `preStateAtLeave b σ i`: the public state immediately after the last `leaveABI` preceding `i`'s `leaveABI` in `σ.log`, or `HostState.empty` when `i` is the first `leaveABI` — before applying the `dropPublic` labels in `σ.log` between that preceding `leaveABI` and `i`'s `leaveABI` (recorded in `ev.hostObs.droppedInputs` and `ev.hostObs.droppedTokens`) and `i`'s entering lane's TLS limits (`ev.hostObs.limitsBefore`), which `HostFrameBetween` applies to obtain `ev.pre`. For any exclusive or shared `Input` receiver of `i`, that receiver's value in `preStateAtLeave b σ i` (and in `ev.pre`) equals its value at `i`'s `enterABI`, because any exclusive call on that receiver that returned before `i` entered is at or before that preceding `leaveABI`, and while `i` is live no other exclusive activation on that receiver can enter or return (`DisjointLivePublic`) and no `dropPublic` can drop it (safe Rust forbids dropping a borrowed or moved `Input`).
   - `sliceFor i log`: the subsequence of direct recorded-site labels belonging to activation `i` on its lane between its `enterABI` and `leaveABI` (`cursorFor i log`).
   - `ProductsFromRenames σ.log i ev`: each successful `fs::rename` label executed by activation `i` in `σ.log` records a file product with its destination, renamed object, and bytes at that instant (retaining `i`'s projection and private journal cut).
   - `kthLeaveTicket log k`: the ticket of the `k`-th `leaveABI` label in `log`.

   At a non-quiescent end of a concurrent log, `RelRuntime s σ` holds unconditionally, while `HostRepConcurrent b s st openPublic` compares `s` against `st := applyTrailingDrops log (endState (projectConcurrentLog b log))` (which applies to `endState p` any `dropPublic` labels appearing after the last `leaveABI` in `log`, or anywhere in `log` when `log` has no `leaveABI`). `HostRepConcurrent` restricts `HostRep`'s receiver and token equations to handles not held by an open exclusive activation in `openPublic` (omitting equality on a mid-mutation exclusive receiver and any token moved into it until its `leaveABI` restores it) and omits the `limits` field (thread limits are per lane and related by `RelRuntime s σ`). When `log` has no label after its last `leaveABI` and `OpenPublic log` has no exclusive activation — in particular for every `Run.toConcurrent` — `applyTrailingDrops log (endState p) = endState p`, every receiver and token equation is retained, and together with `RelRuntime s σ` full `HostRep b s (endState p)` is recovered.

~~~lean
def CompletedPublicEq (b : BuildIdentity) (σ : Runtime) : Prop :=
  ∀ i c args ret, HasMatchedPublic σ.log i c args ret →
    ∃ (ev : CallEvent) (w : ArmWitness ev),
      ev = eventAtLeave b σ i ∧
      HostFrameBetween (preStateAtLeave b σ i) ev.hostObs ev.pre ∧
      RetainedFrame ev w ∧
      BodyEq b i ev w (sliceFor i σ.log) ∧
      ProductsFromRenames σ.log i ev

def ExecToConcurrent (b : BuildIdentity) (p : RustPrefix) (σ : Runtime) : Prop :=
  b.kernel = extractedImage ∧
  InitialResources b σ.base ∧ AtomicOK σ.atom σ.log ∧
  Replays b σ.atom σ.base σ.log σ.now ∧ BodySlices b σ.base σ.log σ.now ∧
  DisjointLivePublic σ.log ∧ PublicWellBracketed σ.log ∧
  CompletedPublicEq b σ ∧ projectConcurrent b σ = p

def ExecPinned (b : BuildIdentity) (p : RustPrefix) : Prop :=
  ∃ σ, ExecToConcurrent b p σ

theorem ExecTo.toConcurrent {b : BuildIdentity} {p : RustPrefix} {σ : Runtime}
    (h : ExecTo b p σ) : ExecToConcurrent b p σ

theorem ExecToConcurrent.leave_at_endState
    {b : BuildIdentity} {p : RustPrefix} {σ : Runtime}
    (h : ExecToConcurrent b p σ) {k : Nat} (hk : k < p.length) :
    let i := kthLeaveTicket σ.log k
    preStateAtLeave b σ i = endState (p.take k) ∧
    eventAtLeave b σ i = p[k]

theorem returned_concurrent_adequate
    (pin : b.kernel = extractedImage) (hi : InitialMachine b s₀)
    (h : ConcurrentRun b s₀ log s) :
    ∃ σ, ExecToConcurrent b (projectConcurrentLog b log) σ ∧
      RelRuntime s σ ∧
      HostRepConcurrent b s
        (applyTrailingDrops log (endState (projectConcurrentLog b log)))
        (OpenPublic log)

theorem linked_concurrent_lifts
    (pin : b.kernel = extractedImage) (h : ExecPinned b p) :
    ∃ s₀ log s, InitialMachine b s₀ ∧ ConcurrentRun b s₀ log s ∧
      projectConcurrentLog b log = p
~~~

The public predicate `ExecPinned b p` denotes `∃ σ, ExecToConcurrent b p σ` uniformly across `KernelSound`, `SessionReturns`, `ModuleReturns`, `ImageReturns`, and `ReturnedOwners`, with serial `ExecPinnedSerial b p` embedding directly via `ExecTo.toConcurrent`. Together with `CompletedPublicEq`, `ExecToConcurrent.leave_at_endState` supplies at every return index `k < p.length` the same per-event frame, body equation (`BodyEq` on `cursorFor i σ.log`), and state-transition facts from `endState (p.take k)` to `p[k]` that serial induction on `ExecTo.snoc` uses, while common-log facts (`ReturnedWorkersAt`, `DrawReplay.ordered_return_owners_ne`, rename-keyed file cuts) are read directly from `σ.log`. Every refinement proof that previously inducted on serial `ExecTo.snoc` therefore inducts on `p.length` with the same step facts. `returned_prefix_adequate` gives `ExecPinned b (xs.map project)` by `ExecTo.toConcurrent`, which is the form `host-theory.md` §5 composes in `run_sound`; the same composition from a `ConcurrentRun` uses `returned_concurrent_adequate`.
4. **Four-field outer-`Arc` exclusivity invariant.** `thaw` (`kernel/src/snapshot/thaw.rs:143–161`) shares several inner structures with `Frozen` and other thawed inputs — the flat backings and `Pages<T>` caches, the hint index (`:145`), the free-name cache fork (`:146`), the `Arc<Decl>`/`Arc<str>` elements inside the cloned maps (`:155–157`), the views (`:160`), and the verdicts (`:161`). What exclusivity needs is narrower and directly checkable: the targets of `arc_exclusive_mut` (`kernel/src/verified_exclusive.rs:8`, which unconditionally unwraps `Arc::get_mut`) are **exactly four fields**: `Arena.base` (`verified_arena.rs:60,74,137,165,188`), `Interner.base` (`verified_interner.rs:124,136,151,198`), `Environment.decls`, and `Environment.name_map` (`env.rs:240–259,696`). Each of these four outer `Arc`s is freshly allocated by `Arc::new` when its owning `Arena`, `Interner`, or `Environment` is constructed (`verified_arena.rs:31,119`, `verified_interner.rs:34`, `env.rs:325`); `Frozen` stores only `Base<T>` and `Map` values and holds none of these four `Arc`s (`thaw.rs:21–38`); and `freeze` refuses while any lease or checking-family hold is outstanding (`thaw.rs:56–59,67–73`). Consequently, `Resources` and `HostRep` maintain the invariant that these outer exclusive `Arc` allocations (`OpeningArc`, governed by `exclusiveBody`, with subsequent `Vec::capacity` reads on `ArenaVector` governed by `baseAppendBody`) are never aliased by any other input — clones exist only as forks of the same input tracked by its lease counts and ledgers — so concurrent thaws and drops on other threads never alias an `OpeningArc` and `arc_exclusive_mut` cannot panic under concurrency. Every `Arc` that is shared across inputs is accessed only through fallible or observational operations (`Arc::get_mut`, `Arc::make_mut`, `Arc::strong_count`, `Arc::ptr_eq`).

**Shared process and OS state between distinct inputs.** Every piece of state shared across concurrent public spans in `kernel/src/` (at `f7b82d7bdb`, pass-off C5 extraction `aeneas-pp @ 2b74466`, landed at `d59a61f11e` / `1b7a95d6a4`) falls into one of the following eight categories:

| Category | Rust sites (`f7b82d7bdb`) | Treatment in `ValidLog` / `Prim` |
| --- | --- | --- |
| 1. Checkpoint counter | `CHECKPOINTS` (`parse/transaction.rs:8`), `next_checkpoint` (`parse/transaction.rs:11–14`, `fetch_update` `Relaxed`), called once per `checkpoint` (`:497`) | One process-wide `AtomicU64`; each `draw` linearizes in `ValidLog` with global owner distinctness across all overlapping spans (`DrawReplay.ordered_return_owners_ne`). |
| 2. Shared `Arc` allocations and mapped backings | `Arc<snapshot::Frozen>` and clones (`snapshot/thaw.rs`), mapped word backings (`flat.rs:32–44,268–276,301–317`), `Arc::get_mut`/`make_mut`/`strong_count`/`ptr_eq` (`storage.rs:412,425,488`, `env.rs:703,709`, `snapshot/encode.rs:47–58`, `verified_interner.rs:120`) | Disjoint from the four `OpeningArc` fields by the outer-`Arc` exclusivity invariant above; another thread's `thaw` or `drop` may change alias counts between reads, so every alias-sensitive branch takes its reply at its linearization point in `ValidLog`. |
| 3. Process statics and environment | `NEVER` (`limits.rs:11`), `KERNEL_INDEX_STATS` (`parse.rs:619`, `eprintln!` `:620–637`); `diagnostic` feature-gated (`kernel/Cargo.toml:10`, `modules.rs:8–9`, disabled in the default stamped profile): `HELD_INSERTS`/`RELEASED_INSERTS`/`MERGED` (`diagnostic.rs:42–45`), `KERNEL_STACK_LIMIT` (`diagnostic.rs:16`); standalone binary entry only (before any public call): `GLOBAL` allocator (`main.rs:3`), `args_os` (`:6`), `KERNEL_THREADS` (`:31`), `available_parallelism` (`:39`) | `NEVER` is immutable false; diagnostic counters and `KERNEL_INDEX_STATS` never gate acceptance; `diagnostic` is compiled out of the default stamped profile. |
| 4. File system | `snapshot.rs:66,77,86,104–110,119–134,148,185–194`, `flat::identity` (`flat.rs:82–92`) | Two concurrent writes to one destination from one process collide on `path.<pid>.tmp` (`OpenOptions::create_new(true)` fails at `:121–124` before `Staged` is constructed at `:125`, so the second writer removes nothing); `prune_bases` skips `.tmp` and the current base (`:69`); export identity reads and loads observe files published at `fs::rename`, keyed on the `rename` label in `ValidLog`. |
| 5. Thread-local limits and per-lane TLS | `DECLARING` (`limits.rs:13–15`, read only at job creation `parse.rs:1209`), `BOUND` (`parse/checkers.rs:70–72`), `CALLS` (`diagnostic.rs:4–5`, under feature `diagnostic`) | Modeled strictly per OS `LaneId` in `Resources.lane`; a public call runs on one lane and reads that lane's TLS scope (`scopePush`/`scopePop`/`declaring`/`poolBind`), recorded as `obs.limitsBefore` without changing `HostState`. |
| 6. Interior-mutable shared page caches | `storage/page_cache.rs:36–43,76–92,109–192`, `snapshot/thaw.rs:95–97,143–158`, `parse/pages.rs:38` | `Pages<T>` shares `Arc<Cache<T>>` across a frozen base and thawed inputs, with a two-level `OnceLock` page table and `Mutex<Residents<T>>` (pages decoded outside the lock). Concurrent reads race on initialization and resident accounting; `Pages::bytes` is observed across inputs by `freeze_within` (`thaw.rs:95–97`, which only chooses fresh caches and never refuses on it) and `trim_decoded_pages` (`parse/pages.rs:38`), while trimming uses fallible `Arc::get_mut` (`page_cache.rs:81`) and never mutates a shared cache. Decoded pages are deterministic functions of immutable backing bytes (value-confluent); `bytes`/`is_shared`/`trim` observations take their replies at their linearization points in `ValidLog`. |
| 7. Checker thread pool and helper threads | `CHECKERS` (`parse/checkers.rs:68`), `BOUND`/`pool`/`bind` (`checkers.rs:70–82`), `Handle`/`idle` mutexes (`checkers.rs:10,62,96,100,124,129,145`) and channels (`:116,133`), per-batch work-stealing `queues` (`parse.rs:2041–2046,2472–2485`), per-call scoped NDJSON reader thread and channels (`ingest.rs:367–372`), endpoint pool binding (`elab/src/kernel/worker.rs:1664–1668`) | Process-wide `CHECKERS` unless a thread binds a per-slot pool via `bind_checkers`. Worker threads are reused across jobs from distinct inputs, so worker TLS (`limits::DECLARING`, `diagnostic::CALLS`) must not leak across dispatched jobs: checking reads captured `Job.limits` (`parse.rs:2751`) rather than worker TLS, and `diagnostic::Guard` restores `CALLS` on return or unwind. The `ingest.rs` scoped reader thread and its channels are local to one call and joined before return. |
| 8. Cancellation flags | `with_limits`/`CancelToken` (`limits.rs:24,36,45`), slot cancellation flag (`elab/src/kernel/worker.rs:1620,1655`, read via `:1672–1674`, written at `:1701,1741`) | `&'static AtomicBool` written concurrently by other threads; covered by the existing `AtomicExecution` witness and per-pass `PollToken` stream without sequential-consistency or monotonicity assumptions. |

*Completeness check.* `leap-kernel` forbids `unsafe` code crate-wide (`unsafe_code = "forbid"` in `kernel/Cargo.toml:13`), so threads inside `kernel/src` interact only through `std`'s `Sync` synchronization primitives, thread-locals, and OS calls. Scanning all non-test `.rs` files under `kernel/src/` at `f7b82d7bdb` for `static`, `thread_local!`, `Arc::(get_mut|make_mut|strong_count|try_unwrap|ptr_eq)`, `arc_exclusive_mut`, `Mutex`, `RwLock`, `Condvar`, `OnceLock`, `UnsafeCell`, `Atomic*`, `Cell<`, `RefCell`, `mpsc`/channels, `std::{fs,process,env,thread,time}`, `eprintln!`, `memmap`/`Mmap`, and `unsafe` — excluding the two `#[cfg(test)]`-only thread-locals (`quotient.rs::MEMBER_RULE` and `native.rs::VERIFICATIONS`) — accounts for every hit in the eight categories above. This scan covers `kernel/src/` only, not external dependencies (of which `mimalloc` holds process allocator state).

## Amendment of the session and module graphs

Replace `Calls.lean::StepPinned` and `ExecPinned.snoc` by the concurrent `ExecPinned b p := ∃ σ, ExecToConcurrent b p σ` above (retaining the public `ExecPinned b p` name across `KernelSound`, `SessionReturns`, `ModuleReturns`, `ImageReturns`, and `ReturnedOwners`, with serial `ExecPinnedSerial b p` over `StepPinned` / `ExecTo.snoc` embedding via `ExecTo.toConcurrent`). Retain every existing handle, ownership, frame and observation constraint at its public boundary. The following table specifies the change in each arm's body premise; it applies also to the corresponding signed session/refinement inversion statements. A body with no executed seam lifts by `pureCore` and the original equation follows by projection.

| Arms | Body equation used by the successor case |
| --- | --- |
| new/new-root, str/num name, level, node, row/name/syntax/count inspections, view read and naming, take-release | Use the generated value computation and its updates. Discharge physical allocation, representation and alias effects at the use sites. No worker, TLS limits, draw or checker-pass reply is consumed. |
| declare | `declareCore` through the real guards, duplicate branch, `installCore` at the captured TLS lookup, possible submit/finish and its callbacks. Invert the same constant/quotient/inductive stage checks at their executed inputs. Use fixed/never budgets at ordinary unscoped engine construction. |
| flush | `flushCore` through submit, dispatch, catch, all waits, settlement and the diagnostic-import closure including cold replay. An accepted check gets its certificate from the recorded attempt. |
| checkpoint, commit, rollback | `checkpointCore`, `commitCore`, `rollbackCore` through the actual owner tests, conditional flush/finish, draw only on open, and actual journal restores. |
| whnf, infer, defeq | Three query cores with their real operand guards, conditional flush core, selected store, retries, actual query return and diagnostic effects. Thread the verifier map between passes. |
| release checking memory | Use its actual release core with the shared/exclusive page and allocation observations. |
| open/close/rollback/import module, root-view entry | Lift the matching module journal binds, including checkpoint cores, embedded flushes and validator closures exactly where they run. The two hashing wrappers specialize the real hasher. Image/reader extensions instantiate their own arms. |

The worker supplier of the session refinement uses a valid common execution segment. Let `Delivered log h ticket` mean the creation of h by that run and its matched receive on that channel. `CallOnceAt log ticket f a r` means the call and normal return labels of the *one actual* closure segment with these captures, arguments and result, whose interior executes its body core. `CaughtOK log ticket f s o r o'` means the catch returned the normal inner result and output there. Then the supplier has type

~~~lean
def ReturnedWorkersAt (b : BuildIdentity) : Prop :=
  (∀ log, ValidLog b log → ∀ run wait, MatchingSuccess log run wait →
    ∃ ticket reusable, Delivered log wait.handle ticket ∧
      CallOnceAt log ticket run.closure () (wait.value, reusable)) ∧
  (∀ log, ValidLog b log → ∀ ticket f s o r o', CaughtOK log ticket f s o r o' →
    CallOnceAt log ticket f (s,o) (r,o'))
~~~

`ValidLog` is the ordered log accepted by `CoreGraph` from an initial state, or a prefix of one ending at the two relevant labels, with their typed continuations. `MatchingSuccess` checks the successful run and wait labels on the same live receiver with the received value. Record a callback result as one of three cases indexed by the ticket and its captured output slot. A normal return carries the initial slot, the matching terminal `call_once` result and final slot. A caught unwind carries the initial slot, the entered callback’s steps through the first unwind and its destructor sequence, the final slot read by the handler and the catch error. A disconnected receive carries the last-sender drop on that channel and the empty buffer at receive. Only the normal case supplies `CallOnceAt`. A suspended callback carries its continuation, lane, slot and execution prefix in the next runtime state. An unwind at a process-aborting site has no matching handler return. Use the same chronology for `OwnersAt ev.pre`. `ReturnedOwners b A` retains its signed telescope with `Reachable` over the redefined concurrent `ExecPinned b` (with serial `ExecPinnedSerial b` embedding via `ExecTo.toConcurrent`). Each signed worker, block or query lemma above a coarse seam now takes that invocation's core equation and legal trace; its output carries the actual resulting fields and the same logical postcondition. Lemmas below a seam consume the instantiated generated equation at the actual arguments. In particular W3's `WorkerAttempt` and the returning signature-validation equations apply to the single pass's reified limits, and the induction for `WorkerAttempts` uses `checkLoopCore` for its recursive tail. This amendment covers the concrete premises of `BlockCalls`, `BlockCallsWith`, and their module uses wherever they contain an effected bind. The pure calculus judgments and external-source hypotheses retain their signed types.

Write `SessionScope b c := LeapAlphabet b c ∧ SessionCall c` and `ModuleScope b c := LeapAlphabet b c ∧ ModuleCall c`. In the theorem statements below `b` abbreviates the closed, supported build constant, separately for each deployed mode, with its proved image equality and inventory. Supply the following theorems; `BlockCalls` below denotes the amended telescope. The module theorem instantiates its local block supplier with the home/placed block arms built from the milestone-2 block evidence in the milestone-3 construction. It uses the signed module-arm and codec results, with the two source premises inside `ModuleReturns`. The two transcripts are over the common graph regardless of the restricted A. The reference interpretation and its proved fields are definitions of the instance, rather than new user-supplied operational laws.

~~~lean
theorem session_host_sound {A : Call → Prop} (fullInd : Bool)
    (calls : ∀ c, A c → SessionCall c) (blocks : BlockCalls fullInd b A) :
    M1Witnesses b ∧ SessionReturns fullInd b A
theorem module_host_sound : M1Witnesses b ∧ ModuleReturns b
~~~

Specialize the first theorem to `SessionScope` by the second projection. Apply the second at `ModuleScope` by call inclusion. The full and positional block suppliers come from inductive admission. To go beyond this alphabet one must add the new arms and prove their concrete invariants. Reviewed executable-to-reference coverage for each deployed mode and the translation/checker trust boundaries are external to these Lean derivations.
