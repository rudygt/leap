module

public import LeapRefinement.Statement.Reading
public import LeapRefinement.Statement.AnswerHolds
public import Model.Host

/-!
# Soundness of a transcript

Which handle meanings a transcript has (`Readable`), what it accepted on each input (`accepted`), when a set of
declarations is dependency-closed, uses only the standard axioms, and is consistent, and the two notions the
theorems are stated with: `SoundTranscript` and `NonVacuous`.
-/

@[expose] public section

namespace Leap.Statement

open Aeneas.Std Metalean Metalean.Checker.Value Leap.EndStatement
open Model (Name ULevel Term Hints Rule QuotKind Kind Row Signature Safety CtorDecl IndDecl
  MutualDef Decl spelledNames)

/-! ### Rollback scoping -/

def Event.IsOkRollback (ev : Event) : Prop :=
  match ev.call, ev.ret with
  | .rollbackCp _ _, .Ok () => True
  | _, _ => False

/-- Event `ev` rolls back its input to the checkpoint created at index `j` of `tr`. -/
def Event.RollsBackTo (ev : Event) (tr : Transcript) (j : Nat) : Prop :=
  match ev.call, ev.ret with
  | .rollbackCp iid tid, .Ok () =>
      ∃ evCp, tr[j]? = some evCp ∧
        match evCp.call, evCp.ret with
        | .checkpoint iid', .Ok tid' => iid' = iid ∧ tid' = tid
        | _, _ => False
  | _, _ => False

/-- No `Ok` rollback on input `iid` occurred in `tr` at any index `k` with `i₀ ≤ k < i`. -/
def NoRollbackBetween (tr : Transcript) (iid : InputId) (i₀ i : Nat) : Prop :=
  ∀ k ev, i₀ ≤ k → k < i → tr[k]? = some ev → ev.input = iid → ¬ ev.IsOkRollback

/-- Event at index `j` has not been followed by an `Ok` rollback on its input before index `i`. -/
def Event.SinceLastRollback (ev : Event) (tr : Transcript) (j i : Nat) : Prop :=
  NoRollbackBetween tr ev.input (j + 1) i

/-! ### Handle meanings along a transcript -/

structure Readable (tr : Transcript) (ms : Nat → InputId → Meaning) : Prop where
  base : ∀ i iid, (ms i iid).name 0#u32 = some .anonymous ∧ (ms i iid).level 0#u32 = some .zero
  built : ∀ i ev, tr[i]? = some ev → BuilderAgrees (ms i) ev (ms (i + 1))
  inspected : ∀ i ev, tr[i]? = some ev → InspectionAgrees (ms (i + 1)) ev
  kept : ∀ i ev iid, tr[i]? = some ev → (ev.input ≠ iid ∨ ¬ ev.IsOkRollback) →
    ms i iid ≤ ms (i + 1) iid
  otherInput : ∀ i ev iid, tr[i]? = some ev → ev.input ≠ iid → ms (i + 1) iid = ms i iid
  restored : ∀ i j ev, tr[i]? = some ev → ev.RollsBackTo tr j →
    ms (i + 1) ev.input = ms j ev.input
  declared : ∀ (i : Nat) (ev : Event), tr[i]? = some ev →
    match ev.call, ev.ret with
    | .declare iid raw, .Ok () => ((ms i iid).readDecl raw).isSome
    | _, _ => True

/-! ### The settled declaration pass (`accepted`, §1.9) -/

/-- State of the transcript pass for one input: declarations seen so far (each paired with whether
a settling call has succeeded after it), plus the LIFO stack of checkpoint snapshots. -/
structure AcceptedState where
  decls : List (Decl × Bool)
  saved : List (TokenId × List (Decl × Bool))

def AcceptedState.empty : AcceptedState := ⟨[], []⟩

/-- One step of the transcript pass on event `i` for input `iid`. -/
def stepAccepted (ms : Nat → InputId → Meaning) (iid : InputId)
    (i : Nat) (ev : Event) (st : AcceptedState) : AcceptedState :=
  if Call.targetInput ev.call ≠ some iid then st
  else match ev.call, ev.ret with
  | .declare _ raw, .Ok () =>
      match (ms i iid).readDecl raw with
      | none => st
      | some d =>
          let existing := st.decls.flatMap fun (d', _) => Decl.primaryNames d'
          if (Decl.primaryNames d).all (· ∈ existing) then st
          else { st with decls := st.decls ++ [(d, false)] }
  | .flush _, .Ok ()
  | .whnfUnder _ _ _ _, .Ok _
  | .inferUnder _ _ _ _, .Ok _
  | .defEqUnder _ _ _ _ _, .Ok _ =>
      { st with decls := st.decls.map fun (d, _) => (d, true) }
  | .checkpoint _, .Ok tid =>
      let settled := st.decls.map fun (d, _) => (d, true)
      { decls := settled, saved := (tid, settled) :: st.saved }
  | .commitCp _ tid, .Ok () =>
      let settled := st.decls.map fun (d, _) => (d, true)
      match st.saved with
      | (tid', _) :: rest => if tid' = tid then { decls := settled, saved := rest } else st
      | [] => st
  | .rollbackCp _ tid, .Ok () =>
      match st.saved with
      | (tid', snap) :: rest => if tid' = tid then { decls := snap, saved := rest } else st
      | [] => st
  | _, _ => st

def acceptedState (tr : Transcript) (ms : Nat → InputId → Meaning) (iid : InputId) :
    AcceptedState :=
  tr.zipIdx.foldl (fun st (ev, i) => stepAccepted ms iid i ev st) AcceptedState.empty

/-- The settled declarations of input `iid` after the transcript `tr`, in order, read in `ms`. -/
def accepted (tr : Transcript) (ms : Nat → InputId → Meaning) (iid : InputId) : List Decl :=
  ((acceptedState tr ms iid).decls.filter (·.2)).map (·.1)

/-! ### `DepClosed`, `StandardAxioms`, and `Consistent` (§1.11) -/

/-- `d` can generate recursor name `n` (`T.rec` for a type `T` of `d`, or `T₀.rec_k` under the
first type for a block with nested occurrences). -/
def Decl.declaresRec (d : Decl) (n : Name) : Prop :=
  match d with
  | .inductive _ types =>
      (∃ t ∈ types, n = .str t.sig.name "rec") ∨
      (∃ t₀ k, types.head? = some t₀ ∧ 1 ≤ k ∧ n = .str t₀.sig.name s!"rec_{k}")
  | _ => False

/-- `ds'` is a part of `ds` closed under dependency (§1.11). -/
def DepClosed (ds ds' : List Decl) : Prop :=
  (∀ d ∈ ds', Decl.safe d = true → ∀ n ∈ d.mentions,
    (∀ d₀ ∈ ds, n ∈ (Decl.sigs d₀).map (·.name) → d₀ ∈ ds') ∧
    ((∃ d₀ ∈ ds', n ∈ (Decl.sigs d₀).map (·.name)) ∨ ∃ d₀ ∈ ds', Decl.declaresRec d₀ n)) ∧
  (∀ d ∈ ds, (∃ n ∈ (Decl.sigs d).map (·.name), n ∈ spelledNames) → d ∈ ds')

def cTerm (n : Name) (us : List ULevel) : Term := .const n us
def app2 (f a b : Term) : Term := .app (.app f a) b
def app3 (f a b d : Term) : Term := .app (app2 f a b) d
def propTerm : Term := .sort .zero

/-- `propext : Π (a b : Prop), Iff a b → Eq.{1} Prop a b`. -/
def propextType : Term :=
  .pi propTerm (.pi propTerm (.pi (app2 (cTerm `Iff List.nil) (.bound 1) (.bound 0))
    (app3 (cTerm `Eq ([.succ .zero])) propTerm (.bound 2) (.bound 1))))

/-- `Classical.choice.{u} : Π (α : Sort u), Nonempty.{u} α → α`. -/
def choiceType (u : Name) : Term :=
  .pi (.sort (.param u)) (.pi (.app (cTerm `Nonempty ([.param u])) (.bound 0)) (.bound 1))

/-- `Quot.sound.{u} : Π (α : Sort u) (r : α → α → Prop) (x y : α), r x y →
Eq.{u} (Quot.{u} α r) (Quot.mk.{u} α r x) (Quot.mk.{u} α r y)`. -/
def quotSoundType (u : Name) : Term :=
  let U := ([ULevel.param u])
  .pi (.sort (.param u))
    (.pi (.pi (.bound 0) (.pi (.bound 1) propTerm))
      (.pi (.bound 1)
        (.pi (.bound 2)
          (.pi (app2 (.bound 2) (.bound 1) (.bound 0))
            (app3 (cTerm `Eq U)
              (app2 (cTerm `Quot U) (.bound 4) (.bound 3))
              (app3 (cTerm `Quot.mk U) (.bound 4) (.bound 3) (.bound 2))
              (app3 (cTerm `Quot.mk U) (.bound 4) (.bound 3) (.bound 1)))))))

/-- Every safe axiom is one of the three standard ones, at its standard statement. -/
def StandardAxioms (ds : List Decl) : Prop :=
  ∀ s, Decl.axiom s false ∈ ds →
    (s.name = `propext ∧ s.params = [] ∧ s.type = propextType) ∨
    (∃ u, s.name = `Classical.choice ∧ s.params = [u] ∧ s.type = choiceType u) ∨
    (∃ u, s.name = `Quot.sound ∧ s.params = [u] ∧ s.type = quotSoundType u)

/-- No closed term has type `∀ P : Prop, P` (`Expr.falseTy`). -/
def Consistent {ζ : Sigs} (E : Env ζ) : Prop :=
  ¬ ∃ e : Expr ζ 0 0, E[.nil] ⊢ e : .falseTy

/-! ### Soundness and non-vacuity -/

/-- At every prefix of `tr` and on every input, everything the kernel accepted is realized by a well-formed
environment `E`, which answers every inspection since the last rollback and every query as the transcript says, and
which extends along the transcript between rollbacks. Every dependency-closed part of what was accepted that uses only
the standard axioms is realized by a well-formed, consistent environment `E'`, possibly different from `E`. -/
def SoundTranscript (tr : Transcript) : Prop :=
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
            (envAt i hi iid).2.1 (envAt i hi iid).2.2)

/-- `runs` contains a transcript that builds `D : Type := Prop`, declares it `Ok` and flushes `Ok`, and one that
builds `D : Prop := Prop`, declares it `Ok` and gets `Err` from `flush`. -/
def NonVacuous (runs : Transcript → Prop) : Prop :=
  (∃ (threads : NonZeroUsize) (iid : InputId) (nD l1 eProp eType : U32),
    let sig : Kernel.declaration.Signature :=
      ⟨nD, alloc.vec.Vec.from List.nil (by simp [Usize.max]), eType⟩
    let d : Kernel.declaration.Declaration := .Definition sig eProp .Abbrev .Safe
    runs ([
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
    runs ([
      ⟨.newInput threads, iid⟩,
      ⟨.strName iid 0#u32 "D", nD⟩,
      ⟨.node iid (.«Sort» 0#u32), eProp⟩,
      ⟨.declare iid d, .Ok ()⟩,
      ⟨.flush iid, .Err err⟩
    ]))

end Leap.Statement
