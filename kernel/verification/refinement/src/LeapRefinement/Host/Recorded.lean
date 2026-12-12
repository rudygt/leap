module

public import LeapRefinement.Fixpoint

/-! Ordered replies to boundary calls in a generated kernel equation. -/

@[expose] public section

open Aeneas Aeneas.Std Result Leap.Refinement.Fixpoint

namespace Leap.Host

/-- Argument and returned value of one instruction, including its mutable outputs. -/
structure Signature where
  Site : Type
  Arg : Site → Type
  Reply : Site → Type

structure ReplyAt (σ : Signature) where
  site : σ.Site
  arg : σ.Arg site
  val : σ.Reply site
  ticket : Nat

abbrev Cursor (σ : Signature) := List (ReplyAt σ)
abbrev Core (σ : Signature) (α : Type) := Cursor σ → Result (α × Cursor σ)

variable {σ : Signature} {α β : Type}

def readAt (k : σ.Site) (a : σ.Arg k) (v : σ.Reply k) (q rest : Cursor σ) : Prop :=
  ∃ ticket, q = ⟨k, a, v, ticket⟩ :: rest

noncomputable def takeReply (k : σ.Site) (a : σ.Arg k) : Core σ (σ.Reply k) := by
  classical
  intro q
  exact match q with
    | [] => .fail .panic
    | r :: rest =>
      if h : r.site = k then
        if h ▸ r.arg = a then .ok (h ▸ r.val, rest) else .fail .panic
      else .fail .panic

theorem takeReply_ok_iff (k : σ.Site) (a : σ.Arg k) (v : σ.Reply k) (q rest : Cursor σ) :
    takeReply k a q = ok (v, rest) ↔ readAt k a v q rest := by
  classical
  cases q with
  | nil => simp [takeReply, readAt]
  | cons r rs =>
    obtain ⟨site, arg, val, ticket⟩ := r
    by_cases h : site = k
    · subst site
      by_cases ha : arg = a
      · subst arg
        simp [takeReply, readAt, and_comm, and_left_comm]
      · simp [takeReply, readAt, ha]
    · simp [takeReply, readAt, h]

def liftCore (f : Result α) : Core σ α := fun q => do
  let x ← f
  ok (x, q)

def pureCore (x : α) : Core σ α := fun q => ok (x, q)

def bindCore (f : Core σ α) (g : α → Core σ β) : Core σ β := fun q => do
  let (x, rest) ← f q
  g x rest

/-- Each consumed reply agrees with the original instruction at its recorded arguments. -/
def Matches (call : (k : σ.Site) → σ.Arg k → Result (σ.Reply k)) (used : Cursor σ) : Prop :=
  ∀ r ∈ used, call r.site r.arg = ok r.val

/-- Assign invocation tickets in execution order while keeping each site's arguments and reply. -/
def reticket (tickets : Nat → Nat) : Nat → Cursor σ → Cursor σ
  | _, [] => []
  | i, r :: rs => { r with ticket := tickets i } :: reticket tickets (i + 1) rs

theorem matches_reticket (call : (k : σ.Site) → σ.Arg k → Result (σ.Reply k))
    (tickets : Nat → Nat) (i : Nat) (used : Cursor σ) :
    Matches call (reticket tickets i used) ↔ Matches call used := by
  induction used generalizing i with
  | nil => rfl
  | cons r rs ih =>
    simp only [reticket, Matches, List.forall_mem_cons] at ih ⊢
    rw [ih]

theorem reticket_append (tickets : Nat → Nat) (i : Nat) (xs ys : Cursor σ) :
    reticket tickets i (xs ++ ys) =
      reticket tickets i xs ++ reticket tickets (i + xs.length) ys := by
  induction xs generalizing i with
  | nil => simp [reticket]
  | cons x xs ih => simp [reticket, ih, Nat.add_assoc, Nat.add_comm]

/-- Every consumed reply satisfies the per-reply predicate `P`. -/
def AllReplies (P : ReplyAt σ → Prop) (used : Cursor σ) : Prop :=
  ∀ r ∈ used, P r

/-- Every returning execution of `core` consumes a prefix `used` of the cursor such that
`AllReplies P used → original = ok x`. Specializes to `Recovers` when `P` is `call` agreement,
and to contract-indexed body transfer when `P` is the site contract predicate. -/
def RecoversOn (P : ReplyAt σ → Prop) (original : Result α) (core : Core σ α) : Prop :=
  ∀ q x rest, core q = ok (x, rest) →
    ∃ used, q = used ++ rest ∧ (AllReplies P used → original = ok x)

/-- Every returning execution of `core` consumes a prefix whose agreement with `call` suffices
to recover `original = ok x`. -/
abbrev Recovers (call : (k : σ.Site) → σ.Arg k → Result (σ.Reply k))
    (original : Result α) (core : Core σ α) : Prop :=
  RecoversOn (fun r => call r.site r.arg = ok r.val) original core

theorem RecoversOn.liftCore {P : ReplyAt σ → Prop} (f : Result α) :
    RecoversOn P f (liftCore f) := by
  intro q x rest h
  obtain ⟨v, hv, eq⟩ := bind_eq_ok h
  cases Result.ok_injective eq
  exact ⟨[], rfl, fun _ => hv⟩

theorem RecoversOn.takeReply {P : ReplyAt σ → Prop} (k : σ.Site) (a : σ.Arg k)
    {original : Result (σ.Reply k)} (h : ∀ x t, P ⟨k, a, x, t⟩ → original = ok x) :
    RecoversOn P original (takeReply k a) := by
  intro q x rest hq
  obtain ⟨t, rfl⟩ := (takeReply_ok_iff ..).1 hq
  exact ⟨[⟨k, a, x, t⟩], rfl, fun m => h x t (m _ (List.mem_singleton_self _))⟩

theorem RecoversOn.bind {P : ReplyAt σ → Prop} {f : Result α} {g : α → Result β}
    {fc : Core σ α} {gc : α → Core σ β}
    (hf : RecoversOn P f fc) (hg : ∀ x, RecoversOn P (g x) (gc x)) :
    RecoversOn P (f >>= g) (bindCore fc gc) := by
  intro q y rest h
  obtain ⟨⟨x, mid⟩, hx, hy⟩ := bind_eq_ok h
  obtain ⟨left, rfl, hl⟩ := hf q x mid hx
  obtain ⟨right, rfl, hr⟩ := hg x mid y rest hy
  refine ⟨left ++ right, (List.append_assoc ..).symm, fun m => ?_⟩
  change Std.bind f g = ok y
  rw [hl (fun r mem => m r (List.mem_append_left _ mem)), bind_ok]
  exact hr (fun r mem => m r (List.mem_append_right _ mem))

theorem RecoversOn.of_eq {P : ReplyAt σ → Prop} {o₁ o₂ : Result α} {core : Core σ α}
    (h : o₁ = o₂) (hr : RecoversOn P o₂ core) : RecoversOn P o₁ core :=
  h ▸ hr

theorem RecoversOn.mono {P Q : ReplyAt σ → Prop} {original : Result α} {core : Core σ α}
    (hpq : ∀ r, Q r → P r) (h : RecoversOn P original core) : RecoversOn Q original core := by
  intro q x rest hq
  obtain ⟨used, eq, rec⟩ := h q x rest hq
  exact ⟨used, eq, fun m => rec (fun r hr => hpq r (m r hr))⟩

variable {call : (k : σ.Site) → σ.Arg k → Result (σ.Reply k)}

theorem Recovers.liftCore (f : Result α) : Recovers call f (liftCore f) :=
  RecoversOn.liftCore f

theorem Recovers.takeReply (k : σ.Site) (a : σ.Arg k) :
    Recovers call (call k a) (takeReply k a) :=
  RecoversOn.takeReply k a (fun _ _ h => h)

theorem Recovers.bind {f : Result α} {g : α → Result β} {fc : Core σ α} {gc : α → Core σ β}
    (hf : Recovers call f fc) (hg : ∀ x, Recovers call (g x) (gc x)) :
    Recovers call (f >>= g) (bindCore fc gc) :=
  RecoversOn.bind hf hg

/-- Paired interpretations of a nonrecursive body. The source projection lets Lean check
the generated bind tree against the extracted declaration by definitional equality. -/
structure Equation (call : (k : σ.Site) → σ.Arg k → Result (σ.Reply k)) (α : Type) where
  source : Result α
  core : Core σ α
  recovers : Recovers call source core

/-- A callee implementation indexed by its concrete extracted source expression. -/
structure Implementation (call : (k : σ.Site) → σ.Arg k → Result (σ.Reply k))
    (original : Result α) where
  core : Core σ α
  recovers : Recovers call original core

def Implementation.lift (f : Result α) : Implementation call f :=
  ⟨liftCore f, Recovers.liftCore f⟩

noncomputable def Implementation.read (k : σ.Site) (a : σ.Arg k) : Implementation call (call k a) :=
  ⟨takeReply k a, Recovers.takeReply k a⟩

def Implementation.bind {f : Result α} {g : α → Result β} (fc : Implementation call f)
    (gc : ∀ x, Implementation call (g x)) : Implementation call (f >>= g) :=
  ⟨bindCore fc.core (fun x => (gc x).core), Recovers.bind fc.recovers (fun x => (gc x).recovers)⟩

def Implementation.of_eq {o₁ o₂ : Result α} (h : o₁ = o₂) (f : Implementation call o₂) :
    Implementation call o₁ :=
  ⟨f.core, h ▸ f.recovers⟩

def Implementation.equation {original : Result α} (f : Implementation call original) :
    Equation call α := ⟨original, f.core, f.recovers⟩

def Equation.lift (f : Result α) : Equation call α :=
  ⟨f, liftCore f, Recovers.liftCore f⟩

noncomputable def Equation.read (k : σ.Site) (a : σ.Arg k) : Equation call (σ.Reply k) :=
  ⟨call k a, takeReply k a, Recovers.takeReply k a⟩

instance : Monad (Equation call) where
  pure x := .lift (ok x)
  bind f g := ⟨f.source >>= fun x => (g x).source,
    bindCore f.core (fun x => (g x).core), Recovers.bind f.recovers (fun x => (g x).recovers)⟩

instance : MonadLift Result (Equation call) := ⟨Equation.lift⟩

end Leap.Host
