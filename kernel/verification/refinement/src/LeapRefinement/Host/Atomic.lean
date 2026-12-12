module


/-! Relaxed cancellation reads in a common process history. Synchronization predecessors
are projected from the resource transitions for locks, channels and spawned lanes. -/

@[expose] public section

namespace Leap.Host

inductive IdKind where
  | lane | channel | endpoint | allocation | slot | invocation | mutex | scope | pool | flag
  deriving DecidableEq

structure ResourceId (process : Nat) (kind : IdKind) where
  serial : Nat
  deriving DecidableEq

inductive Flag (process : Nat) where
  | never
  | allocated (id : ResourceId process .flag)
  deriving DecidableEq

/-- The host cell of a flag, the `cell` of the `AtomicBool` the Lean values carry: `NEVER` is cell 1 (cell 0 is the
checkpoint counter's), and an allocated flag `s` is cell `s + 2`. -/
def Flag.toCell {p : Nat} : Flag p → Nat
  | .never => 1
  | .allocated id => id.serial + 2

/-- The flag a host cell is, if any: the inverse of `Flag.toCell`. -/
def Flag.ofCell {p : Nat} : Nat → Option (Flag p)
  | 0 => none
  | 1 => some .never
  | n + 2 => some (.allocated ⟨n⟩)

theorem Flag.ofCell_toCell {p : Nat} (f : Flag p) : Flag.ofCell f.toCell = some f := by
  cases f <;> rfl

theorem Flag.toCell_of_ofCell {p : Nat} {n : Nat} {f : Flag p} (h : Flag.ofCell n = some f) : f.toCell = n := by
  match n, h with
  | 1, h => cases h; rfl
  | _ + 2, h => cases h; rfl

inductive AtomicAction (p : Nat) where
  | other
  | read (flag : Flag p) (bit : Bool)
  | write (flag : Flag p) (bit : Bool)
  deriving DecidableEq

structure AtomicEvent (p : Nat) where
  lane : ResourceId p .lane
  synchronizedFrom : List Nat
  action : AtomicAction p

inductive WriteId where
  | initial
  | event (position : Nat)
  deriving DecidableEq

/-- A witness can extend beyond a finite public prefix, including the write a relaxed
reader observes. Modification order is per location and is independent of index order. -/
structure AtomicExecution (p : Nat) where
  event : Nat → Option (AtomicEvent p)
  initial : Flag p → Option Bool
  source : Nat → WriteId
  modificationBefore : Flag p → WriteId → WriteId → Prop

namespace AtomicExecution

variable {p : Nat}

def IsRead (a : AtomicExecution p) (r : Nat) (loc : Flag p) (bit : Bool) : Prop :=
  ∃ e, a.event r = some e ∧ e.action = .read loc bit

def IsWrite (a : AtomicExecution p) (loc : Flag p) (bit : Bool) : WriteId → Prop
  | .initial => a.initial loc = some bit
  | .event i => ∃ e, a.event i = some e ∧ e.action = .write loc bit

inductive HappensBefore (a : AtomicExecution p) : Nat → Nat → Prop where
  | sequenced {i j e f} : a.event i = some e → a.event j = some f →
      i < j → e.lane = f.lane → HappensBefore a i j
  | synchronized {i j e f} : a.event i = some e → a.event j = some f →
      i ∈ f.synchronizedFrom → HappensBefore a i j
  | trans {i j k} : HappensBefore a i j → HappensBefore a j k → HappensBefore a i k

def NoLater (a : AtomicExecution p) (loc : Flag p) (w v : WriteId) : Prop :=
  w = v ∨ a.modificationBefore loc w v

/-- The order on writes includes initialization. The four coherence clauses use the
same happens-before and reads-from witnesses for all threads that share a flag. -/
structure Consistent (a : AtomicExecution p) : Prop where
  neverInitial : a.initial .never = some false
  neverImmutable : ∀ i bit, ¬ a.IsWrite .never bit (.event i)
  initialized : ∀ loc bit i, a.IsWrite loc bit (.event i) → ∃ initial, a.initial loc = some initial
  readValue : ∀ i loc bit, a.IsRead i loc bit → a.IsWrite loc bit (a.source i)
  synchronizationOrder : ∀ i j e, a.event j = some e → i ∈ e.synchronizedFrom →
    i < j ∧ (a.event i).isSome
  orderDomain : ∀ loc w v, a.modificationBefore loc w v →
    (∃ bit, a.IsWrite loc bit w) ∧ (∃ bit, a.IsWrite loc bit v)
  initialFirst : ∀ loc bit i, a.IsWrite loc bit (.event i) → a.modificationBefore loc .initial (.event i)
  orderStrict : ∀ loc w, ¬ a.modificationBefore loc w w
  orderTrans : ∀ loc u v w, a.modificationBefore loc u v →
    a.modificationBefore loc v w → a.modificationBefore loc u w
  orderTotal : ∀ loc u v b c, a.IsWrite loc b u → a.IsWrite loc c v →
    u ≠ v → a.modificationBefore loc u v ∨ a.modificationBefore loc v u
  writeWrite : ∀ i j loc b c, a.HappensBefore i j →
    a.IsWrite loc b (.event i) → a.IsWrite loc c (.event j) →
    a.modificationBefore loc (.event i) (.event j)
  writeRead : ∀ i j loc b c, a.HappensBefore i j →
    a.IsWrite loc b (.event i) → a.IsRead j loc c → a.NoLater loc (.event i) (a.source j)
  readWrite : ∀ i j loc b c, a.HappensBefore i j →
    a.IsRead i loc b → a.IsWrite loc c (.event j) → a.modificationBefore loc (a.source i) (.event j)
  readRead : ∀ i j loc b c, a.HappensBefore i j →
    a.IsRead i loc b → a.IsRead j loc c → a.NoLater loc (a.source i) (a.source j)

def Covers (a : AtomicExecution p) (log : List (AtomicEvent p)) : Prop :=
  ∀ (i : Fin log.length), a.event i.val = some log[i]

/-- The order on the recorded writes includes any source already named by a read. -/
def ObservedWrite (a : AtomicExecution p) (log : List (AtomicEvent p)) (loc : Flag p)
    (w : WriteId) : Prop :=
  (w = .initial ∧ ∃ bit, a.initial loc = some bit) ∨
  ∃ (i : Fin log.length) (bit : Bool),
    (log[i].action = .write loc bit ∧ w = .event i.val) ∨
    (log[i].action = .read loc bit ∧ w = a.source i.val)

structure ExtendsOn (later earlier : AtomicExecution p) (log : List (AtomicEvent p)) : Prop where
  covers : later.Covers log
  initial : ∀ loc bit, earlier.initial loc = some bit → later.initial loc = some bit
  source : ∀ (i : Fin log.length) loc bit, log[i].action = .read loc bit →
    later.source i.val = earlier.source i.val
  order : ∀ loc w v, earlier.ObservedWrite log loc w → earlier.ObservedWrite log loc v →
    (later.modificationBefore loc w v ↔ earlier.modificationBefore loc w v)

/-- An actual attempt associates its poll positions with the token's stream in call order. -/
def PollsAt (a : AtomicExecution p) (lane : ResourceId p .lane)
    (loc : Flag p) (positions : List Nat) (bits : List Bool) : Prop :=
  positions.Pairwise (· < ·) ∧ ∃ h : positions.length = bits.length,
    ∀ (i : Fin positions.length), ∃ e, a.event positions[i] = some e ∧
      e.lane = lane ∧ e.action = .read loc (bits.get (Fin.cast h i))

theorem Consistent.never_read_false {a : AtomicExecution p} (h : a.Consistent)
    {i bit} (read : a.IsRead i .never bit) : bit = false := by
  have hw := h.readValue _ _ _ read
  cases hs : a.source i with
  | initial =>
    rw [hs] at hw
    exact Option.some.inj (hw.symm.trans h.neverInitial)
  | event w =>
    rw [hs] at hw
    exact False.elim (h.neverImmutable w bit hw)

/-- The witness for a run with no writes reads initialized flags directly, including across worker lanes. -/
def fromInitial (events : Nat → Option (AtomicEvent p)) (flags : Flag p → Option Bool) : AtomicExecution p :=
  ⟨events, flags, fun _ => .initial, fun _ _ _ => False⟩

theorem fromInitial_consistent {events : Nat → Option (AtomicEvent p)} {flags : Flag p → Option Bool}
    (never : flags .never = some false)
    (noWrite : ∀ i e, events i = some e → ∀ loc bit, e.action ≠ .write loc bit)
    (reads : ∀ i e, events i = some e → ∀ loc bit, e.action = .read loc bit → flags loc = some bit)
    (sync : ∀ i j e, events j = some e → i ∈ e.synchronizedFrom → i < j ∧ (events i).isSome) :
    (fromInitial events flags).Consistent := by
  let a := fromInitial events flags
  have noEvent (loc : Flag p) (bit : Bool) (i : Nat) : ¬ a.IsWrite loc bit (.event i) := by
    rintro ⟨e, atPos, written⟩
    exact noWrite i e atPos loc bit written
  refine {
    neverInitial := never
    neverImmutable := fun i bit => noEvent _ bit i
    initialized := fun _ _ _ w => False.elim (noEvent _ _ _ w)
    readValue := ?_
    synchronizationOrder := sync
    orderDomain := fun _ _ _ impossible => False.elim impossible
    initialFirst := fun _ _ _ w => False.elim (noEvent _ _ _ w)
    orderStrict := fun _ _ impossible => impossible
    orderTrans := fun _ _ _ _ impossible _ => impossible
    orderTotal := ?_
    writeWrite := fun _ _ _ _ _ _ w _ => False.elim (noEvent _ _ _ w)
    writeRead := fun _ _ _ _ _ _ w _ => False.elim (noEvent _ _ _ w)
    readWrite := fun _ _ _ _ _ _ _ w => False.elim (noEvent _ _ _ w)
    readRead := fun _ _ _ _ _ _ _ _ => .inl rfl }
  · rintro i loc bit ⟨e, atPos, action⟩
    exact reads i e atPos loc bit action
  · intro loc w v b c hw hv ne
    cases w with
    | event i => exact False.elim (noEvent _ _ _ hw)
    | initial =>
      cases v with
      | initial => exact False.elim (ne rfl)
      | event j => exact False.elim (noEvent _ _ _ hv)

/-- With fixed initial flags, extending a write-free run keeps every recorded reads-from and order witness. -/
theorem fromInitial_extends {earlier later : Nat → Option (AtomicEvent p)} {flags : Flag p → Option Bool}
    {log : List (AtomicEvent p)} (covers : (fromInitial later flags).Covers log) :
    (fromInitial later flags).ExtendsOn (fromInitial earlier flags) log :=
  ⟨covers, fun _ _ h => h, fun _ _ _ _ => rfl, fun _ _ _ _ _ => Iff.rfl⟩

end AtomicExecution
end Leap.Host
