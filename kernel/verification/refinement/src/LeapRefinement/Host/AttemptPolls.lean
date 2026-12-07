module

public import LeapRefinement.Host.ThreadProgram

/-! The polls of one checking attempt, interleaved with other lanes in a process replay. -/

@[expose] public section

namespace Leap.Host.Occurrence

/-- The interval of the checked computation on this lane. Every local poll consumes
the next answer of the pass token. Only events on other lanes can be skipped. -/
inductive AttemptPolls {A : ABI} {p : Nat} (owner : Activation p) (loc : Flag p) :
    Nat → KernelModel.PollToken → List (Label A p) → KernelModel.PollToken →
      List Nat → List Bool → Prop where
  | nil (pos token) : AttemptPolls owner loc pos token [] token [] []
  | other {pos token finish l ls positions bits} (away : l.activation.lane ≠ owner.lane)
      (rest : AttemptPolls owner loc (pos+1) token ls finish positions bits) :
      AttemptPolls owner loc pos token (l :: ls) finish positions bits
  | poll {pos token next finish src bit ls positions bits} (advance : token.poll = (bit, next))
      (rest : AttemptPolls owner loc (pos+1) next ls finish positions bits) :
      AttemptPolls owner loc pos token (⟨owner, .poll loc src bit⟩ :: ls) finish
        (pos :: positions) (bit :: bits)

namespace AttemptPolls

/-- Scan until the end of the supplied check interval. A local observation with
the wrong owner, location or bit refuses the scan. -/
def scan {A p} (owner : Activation p) (loc : Flag p) (pos : Nat)
    (token : KernelModel.PollToken) : List (Label A p) →
      Option (KernelModel.PollToken × List Nat × List Bool)
  | [] => some (token, [], [])
  | l :: ls => do
    if l.activation.lane ≠ owner.lane then return ← scan owner loc (pos+1) token ls
    let .poll flag _ bit := l.observation | none
    guard (l.activation = owner ∧ flag = loc ∧ token.poll.1 = bit)
    let (finish, positions, bits) ← scan owner loc (pos+1) token.poll.2 ls
    return (finish, pos :: positions, bit :: bits)

theorem scan_iff {A p} {owner : Activation p} {loc pos token finish positions bits}
    {ls : List (Label A p)} :
    scan owner loc pos token ls = some (finish, positions, bits) ↔
      AttemptPolls owner loc pos token ls finish positions bits := by
  constructor
  · intro result
    induction ls generalizing pos token finish positions bits with
    | nil =>
      cases Option.some.inj result
      exact .nil _ _
    | cons l ls ih =>
      obtain ⟨act, obs⟩ := l
      by_cases away : act.lane ≠ owner.lane
      · exact .other away (ih (by simpa [scan, away] using result))
      · cases obs <;> simp only [scan, away, ↓reduceIte] at result
        all_goals try contradiction
        case poll flag src bit =>
          by_cases valid : act = owner ∧ flag = loc ∧ token.poll.1 = bit
          · obtain ⟨rfl, rfl, rfl⟩ := valid
            simp only [and_self, guard, ↓reduceIte, pure_bind] at result
            obtain ⟨⟨u, ps, bs⟩, tail, result⟩ := Option.bind_eq_some_iff.mp result
            cases Option.some.inj result
            exact .poll (Prod.ext rfl rfl) (ih tail)
          · simp [valid, guard] at result
  · intro span
    induction span with
    | nil => rfl
    | other away _ ih => simp [scan, away, ih]
    | poll advance _ ih => simp [scan, advance, guard, ih]

theorem lower_bound {A p owner loc pos token finish positions bits} {ls : List (Label A p)}
    (span : AttemptPolls owner loc pos token ls finish positions bits) :
    ∀ i ∈ positions, pos ≤ i := by
  induction span with
  | nil => simp
  | other _ _ ih => intro i hi; exact Nat.le_trans (Nat.le_succ _) (ih i hi)
  | poll _ _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | later
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_succ _) (ih i later)

theorem token_reads {A p owner loc pos token finish positions bits} {ls : List (Label A p)}
    (span : AttemptPolls owner loc pos token ls finish positions bits) : token.Reads bits finish := by
  induction span with
  | nil => exact .nil _
  | other _ _ ih => exact ih
  | poll advance _ ih => exact .cons advance ih

theorem atomic_reads {A p atom owner loc pos s t token finish positions bits} {ls : List (Label A p)}
    (span : AttemptPolls owner loc pos token ls finish positions bits)
    (run : CellReplay atom pos s ls t) : atom.PollsAt owner.lane loc positions bits := by
  induction span generalizing s with
  | nil => exact ⟨.nil, rfl, fun i => Fin.elim0 i⟩
  | other _ _ ih =>
    cases run with
    | cons _ rest => exact ih rest
  | poll advance tail ih =>
    cases run with
    | cons first rest =>
      obtain ⟨ordered, len, events⟩ := ih rest
      obtain ⟨preds, _, atHead⟩ := first.heapAndAtomic
      refine ⟨.cons (fun j hj => tail.lower_bound j hj) ordered, congrArg Nat.succ len, ?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨_, atHead, rfl, rfl⟩
      · exact events j

end AttemptPolls

/-- The attempt starts with the token on the actual pass return. The resource
replay supplies its atomic events at the process offsets following that return. -/
theorem BoundaryReplay.pass_reads {A p} {code : CodeTable A} {ops : PublicOps A p}
    {atom history s t owner captured token ticket loc span finish positions bits}
    (atCapture : AtomicExecution.TokenAt loc captured)
    (run : BoundaryReplay (code := code) ops atom history s
      (⟨owner, .returnSite ⟨PassSite, captured, token, ticket⟩⟩ :: span) t)
    (scanned : AttemptPolls.scan owner loc (history.length + 1) token span = some (finish, positions, bits)) :
    atom.PassReads owner.lane loc token finish positions := by
  have polls := AttemptPolls.scan_iff.mp scanned
  cases run with
  | cons head rest =>
    have start := head.cells.pass_return
    have same : AtomicExecution.TokenAt loc token := by
      cases loc <;> cases captured <;> cases token <;>
        simp_all [AtomicExecution.TokenAt, KernelModel.PollToken.StartsAt]
    exact ⟨same, bits, polls.atomic_reads (by simpa using rest.cells), polls.token_reads⟩

end Leap.Host.Occurrence
