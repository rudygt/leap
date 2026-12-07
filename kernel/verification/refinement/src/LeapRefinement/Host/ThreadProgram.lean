module

public import LeapRefinement.Host.ActivationHistory
public import LeapRefinement.Host.BodyComposition

/-! The declaring instruction reads the current limits of its own lane on return. -/

@[expose] public section

namespace Leap.Host.Occurrence

abbrev DeclaringSite := Generated.Site.declaring_parse_Input_install

def declaringEntryCode {A : ABI} (arg : Generated.Arg DeclaringSite) :
    EntryCode (Entry.site (A := A) DeclaringSite arg) :=
  ⟨_, Body.read DeclaringSite arg, id⟩

theorem declaringEntry_returns {A : ABI} (ticket : Nat) (v : Generated.Reply DeclaringSite) :
    FinishedFrom (declaringEntryCode (A := A) ()).body (.running none)
      (returnInputs ⟨DeclaringSite, (), v, ticket⟩) v :=
  ⟨some v, .enter rfl (.leave rfl (.stop _)), rfl⟩

/-- The value that finishes the leaf and resumes its parent is the value checked
against the limits, depth and cancellation location in this lane's cell. -/
theorem BoundaryStep.declaring_result {A p} {code : CodeTable A} {ops : PublicOps A p}
    {atom history s t} {owner : Activation p} {ticket v}
    (head : BoundaryStep (code := code) ops atom history s
      ⟨owner, .returnSite ⟨DeclaringSite, (), v, ticket⟩⟩ t)
    (prev : ActivationHistory history s.activations) :
    (∃ tls, s.cells.heap.read ⟨.lane, owner.lane, .threadLocal⟩ = some tls ∧ DeclaringReply tls v) ∧
    FinishedAt code ⟨owner.lane, ⟨ticket⟩⟩ (.site DeclaringSite ()) v
      (history ++ [⟨owner, .returnSite ⟨DeclaringSite, (), v, ticket⟩⟩]) :=
  ⟨head.cells.declaring_return, head.stack.finished_site prev⟩

abbrev PassSite := Generated.Site.pass_check_check_declaration_loop

def passEntryCode {A : ABI} (captured : Generated.Arg PassSite) :
    EntryCode (Entry.site (A := A) PassSite captured) :=
  ⟨_, Body.read PassSite captured, id⟩

theorem passEntry_returns {A : ABI} (ticket : Nat) (captured token : KernelModel.PollToken) :
    FinishedFrom (passEntryCode (A := A) captured).body (.running none)
      (returnInputs ⟨PassSite, captured, token, ticket⟩) token :=
  ⟨some token, .enter rfl (.leave rfl (.stop _)), rfl⟩

/-- At the start of an attempt, the returned token carries the captured location and
starts at offset zero. -/
theorem BoundaryStep.pass_start {A p} {code : CodeTable A} {ops : PublicOps A p}
    {atom history s t} {owner : Activation p} {ticket captured token}
    (head : BoundaryStep (code := code) ops atom history s
      ⟨owner, .returnSite ⟨PassSite, captured, token, ticket⟩⟩ t)
    (prev : ActivationHistory history s.activations) :
    captured.StartsAt token ∧ passLocation s.cells.heap token = some () ∧
    FinishedAt code ⟨owner.lane, ⟨ticket⟩⟩ (.site PassSite captured) token
      (history ++ [⟨owner, .returnSite ⟨PassSite, captured, token, ticket⟩⟩]) := by
  obtain ⟨_, effect, _⟩ := head.cells.heapAndAtomic
  obtain ⟨_, start, live, _, _⟩ := heapEffect_pass_iff.mp effect
  exact ⟨start, live, head.stack.finished_site prev⟩

end Leap.Host.Occurrence
