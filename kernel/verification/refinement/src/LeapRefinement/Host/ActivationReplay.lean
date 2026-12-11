module

public import LeapRefinement.Host.Runtime

/-! The brackets of public calls, worker pool invocations, and their directly reached
instruction sites. Each instruction return resumes the exact parent continuation that
opened it. -/

@[expose] public section

namespace Leap.Host.Occurrence

def Saved.start {A p} (code : CodeTable A) (owner : Activation p) (parent : Option (Activation p))
    (e : Entry A) : Saved code p :=
  ⟨owner, parent, e, .running (code e).body.entry⟩

def FinishedFrom {α} (b : Body Generated.signature α) (frame : CursorState b.Frame) (events : List BindEvent) (value : α) : Prop :=
  ∃ f, BodyPrefix b frame events (.running f) ∧ b.next f = .done value

/-- This projection tracks the call stack of the selected lane. Cell events
with no bracket have their resource effects checked in the common cell replay. -/
inductive BracketStep {A p} (code : CodeTable A) (owner : Activation p) :
    Nat → List (Saved code p) → Option (Bracket A p) → Nat → List (Saved code p) → Prop where
  | other {n stack} : BracketStep code owner n stack none n stack
  | callerDrop {n} : BracketStep code owner n [] (some .callerDrop) n []
  | enter {n c a} (fresh : owner.ticket.serial = n) :
      BracketStep code owner n [] (some (.enter c a)) (n+1)
        [Saved.start code owner none (.abi c a)]
  | leave {n c a r out f}
      (done_ : FinishedFrom (code (.abi c a)).body f [] ((code (.abi c a)).pack ⟨r,out⟩)) :
      BracketStep code owner n [⟨owner, none, .abi c a, f⟩] (some (.leave c a r out)) n []
  | beginSite {n ancestor e f g t k a stack} (generated : e.resourceLeaf = false) (fresh : t.serial = n)
      (call : BodyPrefix (code e).body f [.enter t.serial k a] (.waiting g t.serial)) :
      BracketStep code owner n (⟨owner, ancestor, e, f⟩ :: stack) (some (.beginSite t k a))
        (n+1) (Saved.start code ⟨owner.lane,t⟩ (some owner) (.site k a) ::
          ⟨owner, ancestor, e, .waiting g t.serial⟩ :: stack)
  | returnSite {n ancestor e f g t k a v child stack}
      (notInit : isOnceLockGetOrInit k = false)
      (notCatchErr : isCatchErr ⟨k, a, v, t.serial⟩ = false)
      (done_ : FinishedFrom (code (.site k a)).body child (returnInputs ⟨k,a,v,t.serial⟩) ((code (.site k a)).pack v))
      (resume : BodyPrefix (code e).body (.waiting f t.serial) [.leave ⟨k,a,v,t.serial⟩] g) :
      BracketStep code owner n (⟨⟨owner.lane,t⟩, some owner, .site k a, child⟩ ::
        ⟨owner, ancestor, e, .waiting f t.serial⟩ :: stack) (some (.returnSite ⟨k,a,v,t.serial⟩))
        n (⟨owner, ancestor, e, g⟩ :: stack)
  | returnCatchErr {n ancestor e f g t k a v child stack}
      (catchErr : isCatchErr ⟨k, a, v, t.serial⟩ = true)
      (resume : BodyPrefix (code e).body (.waiting f t.serial) [.leave ⟨k,a,v,t.serial⟩] g) :
      BracketStep code owner n (⟨⟨owner.lane,t⟩, some owner, .site k a, child⟩ ::
        ⟨owner, ancestor, e, .waiting f t.serial⟩ :: stack) (some (.returnSite ⟨k,a,v,t.serial⟩))
        n (⟨owner, ancestor, e, g⟩ :: stack)
  | returnOnceLockGetOrInit {n ancestor e f g t k l c fn v child stack}
      (settled : child = .running (code (.site (.onceLockGetOrInit k l) (c, fn))).body.entry ∨
        ∃ v₁, FinishedFrom (code (.site (.onceLockGetOrInit k l) (c, fn))).body child []
          ((code (.site (.onceLockGetOrInit k l) (c, fn))).pack v₁))
      (resume : BodyPrefix (code e).body (.waiting f t.serial)
        [.leave ⟨.onceLockGetOrInit k l, (c, fn), v, t.serial⟩] g) :
      BracketStep code owner n (⟨⟨owner.lane,t⟩, some owner, .site (.onceLockGetOrInit k l) (c, fn), child⟩ ::
        ⟨owner, ancestor, e, .waiting f t.serial⟩ :: stack)
        (some (.returnSite ⟨.onceLockGetOrInit k l, (c, fn), v, t.serial⟩))
        n (⟨owner, ancestor, e, g⟩ :: stack)
  | draw {n t a answer f g stack}
      (consume : BodyPrefix (code (.site DrawSite a)).body f (drawInputs t a answer) g) :
      BracketStep code owner n (⟨⟨owner.lane,t⟩, some owner, .site DrawSite a, f⟩ :: stack)
        (some (.draw t a answer)) n (⟨⟨owner.lane,t⟩, some owner, .site DrawSite a, g⟩ :: stack)
  | onceLockInit {n t k l c fn val child stack}
      (done_ : FinishedFrom (code (.site (.onceLockGetOrInit k l) (c, fn))).body child []
        ((code (.site (.onceLockGetOrInit k l) (c, fn))).pack val)) :
      BracketStep code owner n
        (⟨⟨owner.lane,t⟩, some owner, .site (.onceLockGetOrInit k l) (c, fn), child⟩ :: stack)
        (some (.onceLockInit t k l c val))
        n (⟨⟨owner.lane,t⟩, some owner, .site (.onceLockGetOrInit k l) (c, fn), child⟩ :: stack)
  | enterThread {n start} (fresh : owner.ticket.serial = n) :
      BracketStep code owner n [] (some (.enterThread start)) (n+1)
        [Saved.start code owner none (.thread start)]
  | leaveThread {n start f}
      (done_ : FinishedFrom (code (.thread start)).body f [] ((code (.thread start)).pack ())) :
      BracketStep code owner n [⟨owner, none, .thread start, f⟩]
        (some (.leaveThread start)) n []

theorem BracketStep.monotone {A p} {code : CodeTable A} {owner : Activation p}
    {n stack op next after} (step : BracketStep code owner n stack op next after) : n ≤ next := by
  cases step <;> omega

structure Activations {A : ABI} (code : CodeTable A) (p : Nat) where
  stack : ResourceId p .lane → List (Saved code p)
  nextTicket : Nat

def Resources.activations {A p} {code : CodeTable A} (r : Resources code p) : Activations code p :=
  ⟨r.stack, r.nextTicket⟩

def Activations.empty {A p} (code : CodeTable A) : Activations code p := ⟨fun _ => [], 0⟩

structure ActivationStep {A p} {code : CodeTable A}
    (s : Activations code p) (l : Label A p) (t : Activations code p) : Prop where
  current : BracketStep code l.activation s.nextTicket (s.stack l.activation.lane)
    l.bracket t.nextTicket (t.stack l.activation.lane)
  otherLanes : ∀ lane, lane ≠ l.activation.lane → t.stack lane = s.stack lane

inductive ActivationReplay {A p} {code : CodeTable A} :
    Activations code p → List (Label A p) → Activations code p → Prop where
  | nil (s) : ActivationReplay s [] s
  | cons {s l t ls u} : ActivationStep s l t → ActivationReplay t ls u →
      ActivationReplay s (l :: ls) u

/-- A logged checkpoint linearization occurs inside its own live typed call.
The draw component separately checks the actual static, successor and later return. -/
theorem ActivationStep.draw_is_live {A p} {code : CodeTable A}
    {s t : Activations code p} {owner : Activation p} {ticket arg reply}
    (h : ActivationStep s ⟨owner, .draw ticket arg reply⟩ t) :
    ∃ f stack, s.stack owner.lane =
      ⟨⟨owner.lane,ticket⟩, some owner, .site DrawSite arg, f⟩ :: stack := by
  have step := h.current
  change BracketStep code owner _ _ (some (.draw ticket arg reply)) _ _ at step
  generalize eq : s.stack owner.lane = stack at step
  generalize t.nextTicket = next at step
  generalize t.stack owner.lane = after at step
  cases step
  exact ⟨_, _, rfl⟩

end Leap.Host.Occurrence
