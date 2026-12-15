module

public import LeapRefinement.Host.RunDraws

/-!
# Mutex cells along a run

The `std::sync::Mutex` cell counter never decreases along a run on a well-behaved host, so every `Mutex::new` a run
returns names a cell no earlier `Mutex::new` returned. In particular the result receivers of two checking-pool
handles (`Handle(Mutex::new(receiver))`) are distinct cells.
-/

@[expose] public section
noncomputable section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Kernel Leap.Host Leap.Host.Generated Leap.Host.Occurrence

private theorem siteEffect_mutexNext_le {p : Nat} {owner : Activation p} {tls : ThreadLocal p} {pos : Nat}
    {s t : CellState p} {r : ReplyAt Generated.signature} {preds : List Nat}
    (heff : SiteEffect owner tls pos s r t preds) : s.stdMutexes.nextId ≤ t.stdMutexes.nextId := by
  obtain ⟨site, arg, val, tk⟩ := r
  cases site with
  | localKeyGet | atomicBoolLoad | exclusive _ | vecCapacity _ | hintTailCapacity | cacheCapacity
  | onceLockNew _ _ | onceLockGetOrInit _ _ | channelNew _ =>
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) heff.2.1).symm
  | atomicUpdate | mappedAligned | storeSize | decodedBytes _
  | arcStrongCount _ | arcPtrEqImage
  | catchWorker_parse_worker_entry_0 | catchWorker_parse_worker_entry_1
  | catchWorker_parse_Input_recheck_0 =>
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) heff.1).symm
  | onceLockGetMut _ | onceLockGetMutBack _ | onceLockTake _ =>
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) heff.2.2.1).symm
  | mutexNew m =>
    cases m with
    | idle | staging =>
      have ht := congrArg (fun c : CellState p => c.stdMutexes.nextId) heff.2.1
      dsimp only at ht
      split at ht
      · exact Nat.le_of_eq ht.symm
      · exact Nat.le_of_eq ht.symm
    | residents _ | claimQueue | handle =>
      have ht := congrArg (fun c : CellState p => c.stdMutexes.nextId) heff.2.1
      dsimp only [StdMutexState.alloc, StdMutexState.set] at ht
      omega
  | checkersPoolNew =>
    have ht := congrArg (fun c : CellState p => c.stdMutexes.nextId) heff.2.1
    dsimp only [StdMutexState.allocPrivateIdle, StdMutexState.set] at ht
    omega
  | mutexLock _ =>
    obtain ⟨_, _, _, _, -, -, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | mutexUnlock _ =>
    obtain ⟨_, _, -, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | mutexIntoInner =>
    obtain ⟨_, -, -, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | send _ =>
    obtain ⟨tx, v⟩ := arg
    obtain ⟨_, _, -, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | recv _ =>
    obtain ⟨_, _, -, -, ht⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | senderClone _ =>
    obtain ⟨_, _, -, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | spawn =>
    obtain ⟨_, _⟩ := arg
    cases val with
    | Ok _ => exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) heff.2.1).symm
    | Err _ => exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) heff.1).symm
  | processId | fileOpen | fileSyncAll | fsRename | removeFile
  | bufNew | bufWriteAll | bufFlush | bufSeek | bufStreamPosition | bufIntoInner =>
    obtain ⟨_, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm

/-- No row lowers the mutex cell counter. -/
theorem cellEffect_mutexNext_le {A : ABI} {p : Nat} {pos : Nat} {s t : CellState p} {l : Label A p}
    {preds : List Nat} (heff : CellEffect s l pos t preds) : s.stdMutexes.nextId ≤ t.stdMutexes.nextId := by
  obtain ⟨act, obs⟩ := l
  cases obs with
  | envFile _ =>
    obtain ⟨_, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | returnSite _ =>
    obtain ⟨_, -, heff⟩ := heff
    exact siteEffect_mutexNext_le heff
  | worker _ _ =>
    obtain ⟨_, -, _, -, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | pushScope _ _ _ _ =>
    obtain ⟨_, -, _, _, -, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | popScope _ | flagWrite _ _ =>
    obtain ⟨_, -, _, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | poll f _ _ =>
    obtain ⟨_, -, heff⟩ := heff
    cases f with
    | allocated _ => exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) heff.2.1).symm
    | never => exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) heff.1).symm
  | dropPublic _ | enterABI _ _ | leaveABI _ _ _ _ | beginSite _ _ _ | draw _ _ _ | leaveThread _
  | beginStagedDrop _ _ | endStagedDrop _ _ | leaveUnwoundSite _ _ _ | leaveUnwoundABI _ _ | leaveUnwoundThread _ =>
    obtain ⟨_, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | enterThread _ | onceLockInit _ _ _ _ _ =>
    obtain ⟨_, -, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | dropBuffer _ _ =>
    obtain ⟨_, -, _, -, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | unwindMutex _ _ _ =>
    obtain ⟨_, -, _, _, -, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm

/-- No reference row lowers the mutex cell counter. -/
theorem RefStep.mutexNext_le {A : ABI} {p : Nat} {atom : AtomicExecution p} {pos : Nat} {s t : CellState p}
    {l : Label A p} (h : RefStep atom pos s l t) : s.stdMutexes.nextId ≤ t.stdMutexes.nextId := by
  obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := h
  split at heff
  · rw [heff.2.2.2.1]
  · exact cellEffect_mutexNext_le heff

/-- A pool handle's `Mutex::new` takes the counter's cell and advances the counter. -/
theorem RefStep.mutexNew_handle {A : ABI} {p : Nat} {atom : AtomicExecution p} {pos : Nat} {s t : CellState p}
    {act : Activation p} {a : Arg (.mutexNew .handle)} {m : Reply (.mutexNew .handle)} {tk : Nat}
    (h : RefStep atom pos s (⟨act, .returnSite ⟨.mutexNew .handle, a, m, tk⟩⟩ : Label A p) t) :
    m.cell = s.stdMutexes.nextId ∧ t.stdMutexes.nextId = s.stdMutexes.nextId + 1 := by
  obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := h
  rw [ite_eq_right (by simp [Label.group, Site.group])] at heff
  obtain ⟨tls, -, heff⟩ := heff
  unfold SiteEffect at heff
  obtain ⟨hm, ht, -⟩ := heff
  refine ⟨by rw [hm], ?_⟩
  have := congrArg (fun c : CellState p => c.stdMutexes.nextId) ht
  simpa [StdMutexState.alloc, StdMutexState.set] using this

variable {b : BuildIdentity} {H : Host sessionABI}

/-- The mutex cell counter never decreases along a run on a well-behaved host. -/
theorem Run.mutexNext_mono (hH : WellBehavedHost H) (r : Run b H) {i j : Nat} (hij : i ≤ j) (hj : j ≤ r.log.length) :
    (r.states i).cells.stdMutexes.nextId ≤ (r.states j).cells.stdMutexes.nextId := by
  induction j, hij using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ j _ ih =>
    exact Nat.le_trans (ih (by omega)) (hH.refStep (r.step j (by omega)).cells).mutexNext_le

/-- Two pool handles a run creates at different positions hold different mutex cells. -/
theorem Run.handle_cells_ne (hH : WellBehavedHost H) (r : Run b H) {i j : Nat} (hij : i < j)
    {act₁ act₂ : Activation r.p} {a₁ a₂ : Arg (.mutexNew .handle)} {m₁ m₂ : Reply (.mutexNew .handle)}
    {tk₁ tk₂ : Nat}
    (h₁ : r.log[i]? = some ⟨act₁, .returnSite ⟨.mutexNew .handle, a₁, m₁, tk₁⟩⟩)
    (h₂ : r.log[j]? = some ⟨act₂, .returnSite ⟨.mutexNew .handle, a₂, m₂, tk₂⟩⟩) : m₁.cell ≠ m₂.cell := by
  obtain ⟨hi, hl₁⟩ := List.getElem?_eq_some_iff.mp h₁
  obtain ⟨hjl, hl₂⟩ := List.getElem?_eq_some_iff.mp h₂
  have s₁ := hH.refStep (r.step i hi).cells
  rw [hl₁] at s₁
  have s₂ := hH.refStep (r.step j hjl).cells
  rw [hl₂] at s₂
  obtain ⟨c₁, n₁⟩ := s₁.mutexNew_handle
  obtain ⟨c₂, -⟩ := s₂.mutexNew_handle
  have mono := r.mutexNext_mono hH (show i + 1 ≤ j by omega) (by omega)
  omega

/-! ### Private checking-pool fine-replay facts (`Site.checkersPoolNew`) -/

/-- A private checking-pool creation step (`Site.checkersPoolNew`) returns a named `Checkers.Own`
carrying a positive fresh empty idle-mutex cell `id = max s.stdMutexes.nextId 1 ≥ 1`, advances
`stdMutexes.nextId` to `id + 1`, leaves static cell `0` (`CHECKERS`) untouched, and preserves draws
via `RefStep.draw`. -/
theorem RefStep.checkersPoolNew {A : ABI} {p : Nat} {atom : AtomicExecution p} {pos : Nat}
    {s t : CellState p} {act : Activation p} {nm : String} {c : parse.checkers.Checkers} {tk : Nat}
    (h : RefStep atom pos s (⟨act, .returnSite ⟨.checkersPoolNew, nm, c, tk⟩⟩ : Label A p) t) :
    let id := max s.stdMutexes.nextId 1
    let init := alloc.vec.Vec.new parse.checkers.Thread
    1 ≤ id ∧
    c = parse.checkers.Checkers.Own { idle := ⟨id, init⟩, «name» := some nm } ∧
    t.stdMutexes.nextId = id + 1 ∧
    t.stdMutexes.entries .idle id = some ⟨init, none, false, none⟩ ∧
    t.stdMutexes.entries .idle 0 = s.stdMutexes.entries .idle 0 ∧
    t.draws = s.draws := by
  obtain ⟨hdraw, ⟨preds, heff, -⟩, -⟩ := h
  rw [ite_eq_right (by simp [Label.group, Site.group])] at heff
  obtain ⟨tls, -, heff⟩ := heff
  unfold SiteEffect at heff
  obtain ⟨hc, ht, -⟩ := heff
  have hm : t.stdMutexes = s.stdMutexes.allocPrivateIdle (alloc.vec.Vec.new parse.checkers.Thread) := by
    rw [ht]
  have hid_pos : 1 ≤ max s.stdMutexes.nextId 1 := Nat.le_max_right _ _
  refine ⟨hid_pos, hc, ?_, ?_, ?_, hdraw⟩
  · rw [hm]; rfl
  · rw [hm]
    simp [StdMutexState.allocPrivateIdle, StdMutexState.set]
  · rw [hm]
    have hne : (0 : Nat) ≠ max s.stdMutexes.nextId 1 := by omega
    simp [StdMutexState.allocPrivateIdle, StdMutexState.set, hne]

/-- Private-first allocation from `StdMutexState.empty`: allocates cell `1` (`nextId = 2`) and leaves
static `.idle 0` unallocated (`none`), so a later `CHECKERS` access still initializes cell `0` without
touching cell `1`. -/
theorem RefStep.checkersPoolNew_privateFirst {A : ABI} {p : Nat} {atom : AtomicExecution p}
    {pos₁ pos₂ : Nat} {s₀ s₁ s₂ : CellState p} {act₁ act₂ : Activation p}
    {nm : String} {c : parse.checkers.Checkers} {m0 : Reply (.mutexNew .idle)} {tk₁ tk₂ : Nat}
    (hempty : s₀.stdMutexes = StdMutexState.empty)
    (h1 : RefStep atom pos₁ s₀ (⟨act₁, .returnSite ⟨.checkersPoolNew, nm, c, tk₁⟩⟩ : Label A p) s₁)
    (h2 : RefStep atom pos₂ s₁
      (⟨act₂, .returnSite ⟨.mutexNew .idle, alloc.vec.Vec.new parse.checkers.Thread, m0, tk₂⟩⟩ : Label A p) s₂) :
    let init := alloc.vec.Vec.new parse.checkers.Thread
    c = parse.checkers.Checkers.Own { idle := ⟨1, init⟩, «name» := some nm } ∧
    m0 = ⟨0, init⟩ ∧
    s₁.stdMutexes.entries .idle 0 = none ∧
    s₂.stdMutexes.entries .idle 0 = some ⟨init, none, false, none⟩ ∧
    s₂.stdMutexes.entries .idle 1 = some ⟨init, none, false, none⟩ := by
  have hp1 := h1.checkersPoolNew
  dsimp only at hp1
  rw [hempty] at hp1
  have h01 : max (0 : Nat) 1 = 1 := rfl
  simp only [StdMutexState.empty, h01] at hp1
  obtain ⟨-, hc, -, he1, he0, -⟩ := hp1
  obtain ⟨-, ⟨_, heff2, -⟩, -⟩ := h2
  rw [ite_eq_right (by simp [Label.group, Site.group])] at heff2
  obtain ⟨_, -, heff2⟩ := heff2
  unfold SiteEffect at heff2
  obtain ⟨hm0, ht2, -⟩ := heff2
  have hsm2 : s₂.stdMutexes = s₁.stdMutexes.set .idle 0
      (some ⟨alloc.vec.Vec.new parse.checkers.Thread, none, false, none⟩) := by
    have h := congrArg CellState.stdMutexes ht2
    simpa [he0] using h
  refine ⟨hc, hm0, he0, ?_, ?_⟩
  · rw [hsm2]; simp [StdMutexState.set]
  · rw [hsm2]; simp [StdMutexState.set, he1]

/-- Static-first allocation from `StdMutexState.empty`: initializing static `CHECKERS` at cell `0`
leaves `nextId = 0`, and a subsequent private pool creation allocates cell `1` while preserving cell `0`. -/
theorem RefStep.checkersPoolNew_staticFirst {A : ABI} {p : Nat} {atom : AtomicExecution p}
    {pos₁ pos₂ : Nat} {s₀ s₁ s₂ : CellState p} {act₁ act₂ : Activation p}
    {nm : String} {c : parse.checkers.Checkers} {m0 : Reply (.mutexNew .idle)} {tk₁ tk₂ : Nat}
    (hempty : s₀.stdMutexes = StdMutexState.empty)
    (h1 : RefStep atom pos₁ s₀
      (⟨act₁, .returnSite ⟨.mutexNew .idle, alloc.vec.Vec.new parse.checkers.Thread, m0, tk₁⟩⟩ : Label A p) s₁)
    (h2 : RefStep atom pos₂ s₁ (⟨act₂, .returnSite ⟨.checkersPoolNew, nm, c, tk₂⟩⟩ : Label A p) s₂) :
    let init := alloc.vec.Vec.new parse.checkers.Thread
    m0 = ⟨0, init⟩ ∧
    c = parse.checkers.Checkers.Own { idle := ⟨1, init⟩, «name» := some nm } ∧
    s₂.stdMutexes.entries .idle 0 = some ⟨init, none, false, none⟩ ∧
    s₂.stdMutexes.entries .idle 1 = some ⟨init, none, false, none⟩ := by
  obtain ⟨-, ⟨_, heff1, -⟩, -⟩ := h1
  rw [ite_eq_right (by simp [Label.group, Site.group])] at heff1
  obtain ⟨_, -, heff1⟩ := heff1
  unfold SiteEffect at heff1
  obtain ⟨hm0, ht1, -⟩ := heff1
  have hsm1 : s₁.stdMutexes = (StdMutexState.empty (p := p)).set .idle 0
      (some ⟨alloc.vec.Vec.new parse.checkers.Thread, none, false, none⟩) := by
    have h := congrArg CellState.stdMutexes ht1
    simpa [hempty, StdMutexState.empty] using h
  have hp2 := h2.checkersPoolNew
  dsimp only at hp2
  rw [hsm1] at hp2
  have h01 : max (0 : Nat) 1 = 1 := rfl
  simp only [StdMutexState.set, StdMutexState.empty, h01, ↓reduceIte] at hp2
  obtain ⟨-, hc, -, he1, he0, -⟩ := hp2
  exact ⟨hm0, hc, he0, he1⟩

/-- Cloning a `Checkers.Own` handle preserves the exact underlying `Pool` and idle-mutex cell ID. -/
theorem checkers_clone_preserves (c : parse.checkers.Checkers) :
    parse.checkers.Checkers.Insts.CoreCloneClone.clone c = .ok c := by
  cases c with
  | Process => rfl
  | Own a => simp [parse.checkers.Checkers.Insts.CoreCloneClone.clone, alloc.sync.Arc.clone, lift]

/-- Binding a checker pool onto an input replaces only `inp.checkers`, preserving the exact pool cell. -/
theorem input_bind_checkers_eq (inp : parse.Input) (c : parse.checkers.Checkers) :
    parse.Input.bind_checkers inp c = .ok { inp with checkers := c } := rfl

/-- On a private pool `Checkers.Own pool`, `Checkers.pool` returns `pool` directly without touching
the static `CHECKERS` initializer (reusing `pool.idle.cell` on dispatch, retry, and worker spawn). -/
theorem checkers_pool_own_eq (pool : alloc.sync.Arc parse.checkers.Pool) :
    parse.checkers.Checkers.pool (.Own pool) = .ok pool := rfl

/-- On `Checkers.Process`, `Checkers.pool` keeps its process-static `parse.checkers.CHECKERS` instance. -/
theorem checkers_pool_process_eq :
    parse.checkers.Checkers.pool .Process = parse.checkers.CHECKERS := rfl

/-- Any step sequence governed by `RefStep` never lowers `stdMutexes.nextId`. -/
theorem refSteps_mutexNext_mono {A : ABI} {p : Nat} {atom : AtomicExecution p}
    {states : Nat → CellState p} {log : List (Label A p)}
    (hstep : ∀ k (hk : k < log.length), RefStep atom k (states k) log[k] (states (k + 1)))
    {i j : Nat} (hij : i ≤ j) (hj : j ≤ log.length) :
    (states i).stdMutexes.nextId ≤ (states j).stdMutexes.nextId := by
  induction j, hij using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ j _ ih =>
    exact Nat.le_trans (ih (by omega)) (hstep j (by omega)).mutexNext_le

/-- Two `Site.checkersPoolNew` steps at `i < j` produce strictly distinct positive idle-mutex cell
IDs (`1 ≤ pool₁.idle.cell < pool₂.idle.cell`), independent of ABI. -/
theorem checkersPoolNew_cells_ne {A : ABI} {p : Nat} {atom : AtomicExecution p}
    {states : Nat → CellState p} {log : List (Label A p)}
    (hstep : ∀ k (hk : k < log.length), RefStep atom k (states k) log[k] (states (k + 1)))
    {i j : Nat} (hij : i < j) {act₁ act₂ : Activation p} {name₁ name₂ : String}
    {c₁ c₂ : parse.checkers.Checkers} {tk₁ tk₂ : Nat}
    (h₁ : log[i]? = some ⟨act₁, .returnSite ⟨.checkersPoolNew, name₁, c₁, tk₁⟩⟩)
    (h₂ : log[j]? = some ⟨act₂, .returnSite ⟨.checkersPoolNew, name₂, c₂, tk₂⟩⟩) :
    ∃ p₁ p₂, c₁ = .Own p₁ ∧ c₂ = .Own p₂ ∧ 1 ≤ p₁.idle.cell ∧ p₁.idle.cell < p₂.idle.cell := by
  obtain ⟨hi, hl₁⟩ := List.getElem?_eq_some_iff.mp h₁
  obtain ⟨hjl, hl₂⟩ := List.getElem?_eq_some_iff.mp h₂
  have s₁ := hstep i hi; rw [hl₁] at s₁
  have s₂ := hstep j hjl; rw [hl₂] at s₂
  have hp₁ := s₁.checkersPoolNew; dsimp only at hp₁
  have hp₂ := s₂.checkersPoolNew; dsimp only at hp₂
  have hmono := refSteps_mutexNext_mono hstep (show i + 1 ≤ j by omega) (by omega)
  refine ⟨_, _, hp₁.2.1, hp₂.2.1, hp₁.1, ?_⟩
  dsimp only
  omega

end Leap.EndStatement
