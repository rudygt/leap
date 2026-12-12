module

public import LeapRefinement.Host.WellBehaved

/-!
# Draw order along a run

Facts about where a run's checkpoint draws lie in its log, for the refinement of a run into simple-host steps:
every activation on a stack and every parent it names has a ticket below the ticket counter (`TicketsBelow`), so a
draw a public call makes is linearized after that call's entry (`Run.linearize_after_enter`).
-/

@[expose] public section
noncomputable section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Kernel Leap.Host Leap.Host.Generated Leap.Host.Occurrence

/-- Two distinct members of a pairwise-related list are related one way or the other. -/
theorem pairwise_mem_order {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : R a b ∨ R b a := by
  induction h with
  | nil => cases ha
  | @cons x xs hx _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hne
      · exact .inl (hx b hb')
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact .inr (hx a ha')
      · exact ih ha' hb'

theorem drawProjection_position_ge {p : Nat} (start : Nat) (log : List (Option (Leap.Host.DrawEvent p))) :
    ∀ d ∈ Leap.Host.drawProjection start log, start ≤ d.position := by
  induction log generalizing start with
  | nil => simp [Leap.Host.drawProjection]
  | cons e log ih =>
    intro d hd
    rcases e with _ | ⟨r⟩ | ⟨r⟩
    · exact Nat.le_of_succ_le (ih (start + 1) d hd)
    · rcases List.mem_cons.mp hd with rfl | hd'
      · exact Nat.le_refl _
      · exact Nat.le_of_succ_le (ih (start + 1) d hd')
    · exact Nat.le_of_succ_le (ih (start + 1) d hd)

theorem drawProjection_pairwise {p : Nat} (start : Nat) (log : List (Option (Leap.Host.DrawEvent p))) :
    (Leap.Host.drawProjection start log).Pairwise (fun a b => a.position < b.position) := by
  induction log generalizing start with
  | nil => exact .nil
  | cons e log ih =>
    rcases e with _ | ⟨r⟩ | ⟨r⟩
    · exact ih (start + 1)
    · refine List.Pairwise.cons (fun d hd => ?_) (ih (start + 1))
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self start) (drawProjection_position_ge (start + 1) log d hd)
    · exact ih (start + 1)

theorem checkpointDraws_pairwise {n last : UInt64} {xs : List Leap.Host.CheckpointDraw}
    (run : Leap.Host.CheckpointDraws n xs last) :
    xs.Pairwise (fun a b => ∀ x y, a.reply = some x → b.reply = some y → x.toNat < y.toNat) := by
  induction run with
  | nil => exact .nil
  | @cons n event mid later last call tail ih =>
    refine List.Pairwise.cons (fun d hd x y hx hy => ?_) ih
    rw [hx] at call
    obtain ⟨rfl, _⟩ := Leap.Host.drawCheckpoint_success call
    exact (tail.bounds.2 d hd y hy).1

/-- Along the draw replay from the initial counter, a later linearized draw issues a larger owner. -/
theorem _root_.Leap.Host.DrawReplay.linearize_owner_lt {p : Nat} {s : Leap.Host.DrawState p}
    {log : List (Option (Leap.Host.DrawEvent p))} (run : Leap.Host.DrawReplay (Leap.Host.DrawState.initial p) log s)
    {i j : Nat} (hij : i < j) {r₁ r₂ : Leap.Host.DrawRecord p}
    (h₁ : log[i]? = some (some (.linearize r₁))) (h₂ : log[j]? = some (some (.linearize r₂)))
    {a b : UInt64} (ha : r₁.answer = some a) (hb : r₂.answer = some b) : a.toNat < b.toNat := by
  have m₁ := Leap.Host.drawProjection_mem h₁ 0
  have m₂ := Leap.Host.drawProjection_mem h₂ 0
  have pw := (drawProjection_pairwise 0 log).and (checkpointDraws_pairwise (run.checkpointDraws 0))
  have hne : (⟨0 + i, r₁.answer⟩ : Leap.Host.CheckpointDraw) ≠ ⟨0 + j, r₂.answer⟩ := by
    intro h
    have := congrArg Leap.Host.CheckpointDraw.position h
    simp at this
    omega
  rcases pairwise_mem_order pw m₁ m₂ hne with ⟨-, h⟩ | ⟨hpos, -⟩
  · exact h a b ha hb
  · simp at hpos
    omega

/-- Every saved activation, and every parent one names, was issued before the ticket counter. -/
def TicketsBelow {A : ABI} {p : Nat} {code : CodeTable A} (a : Activations code p) : Prop :=
  ∀ lane sv, sv ∈ a.stack lane →
    sv.activation.ticket.serial < a.nextTicket ∧ ∀ par, sv.parent = some par → par.ticket.serial < a.nextTicket

theorem ticketsBelow_empty {A : ABI} {p : Nat} (code : CodeTable A) :
    TicketsBelow (Activations.empty code (p := p)) := by
  intro _ _ h
  cases h

/-- One stack step keeps every ticket below the counter. -/
theorem _root_.Leap.Host.Occurrence.ActivationStep.ticketsBelow {A : ABI} {p : Nat} {code : CodeTable A} {s t : Activations code p}
    {l : Label A p} (h : ActivationStep s l t) (hs : TicketsBelow s) : TicketsBelow t := by
  have mono : s.nextTicket ≤ t.nextTicket := h.current.monotone
  intro lane sv hsv
  by_cases hl : lane = l.activation.lane
  · subst hl
    have step := h.current
    have old : ∀ x ∈ s.stack l.activation.lane,
        x.activation.ticket.serial < t.nextTicket ∧ ∀ par, x.parent = some par → par.ticket.serial < t.nextTicket :=
      fun x hx => ⟨Nat.lt_of_lt_of_le (hs _ x hx).1 mono, fun par hp => Nat.lt_of_lt_of_le ((hs _ x hx).2 par hp) mono⟩
    generalize s.stack l.activation.lane = before at step old
    generalize t.stack l.activation.lane = after at step hsv
    generalize s.nextTicket = n at step mono
    generalize t.nextTicket = m at step mono old ⊢
    generalize l.bracket = br at step
    cases step with
    | other => exact old sv hsv
    | callerDrop => cases hsv
    | enter fresh =>
      simp only [List.mem_singleton] at hsv
      subst hsv
      exact ⟨by simp [Saved.start]; omega, by simp [Saved.start]⟩
    | leave => cases hsv
    | beginSite _ fresh _ =>
      rcases List.mem_cons.mp hsv with rfl | hsv
      · refine ⟨by simp [Saved.start]; omega, ?_⟩
        intro par hp
        simp only [Saved.start, Option.some.injEq] at hp
        subst hp
        exact (old _ (List.mem_cons_self ..)).1
      · rcases List.mem_cons.mp hsv with rfl | hsv
        · have h := old _ (List.mem_cons_self ..)
          exact h
        · exact old sv (List.mem_cons_of_mem _ hsv)
    | returnSite =>
      rcases List.mem_cons.mp hsv with rfl | hsv
      · have h := old _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        exact h
      · exact old sv (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hsv))
    | returnCatchErr =>
      rcases List.mem_cons.mp hsv with rfl | hsv
      · have h := old _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        exact h
      · exact old sv (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hsv))
    | returnOnceLockGetOrInit =>
      rcases List.mem_cons.mp hsv with rfl | hsv
      · have h := old _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        exact h
      · exact old sv (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hsv))
    | draw =>
      rcases List.mem_cons.mp hsv with rfl | hsv
      · have h := old _ (List.mem_cons_self ..)
        exact h
      · exact old sv (List.mem_cons_of_mem _ hsv)
    | onceLockInit => exact old sv hsv
    | enterThread fresh =>
      simp only [List.mem_singleton] at hsv
      subst hsv
      exact ⟨by simp [Saved.start]; omega, by simp [Saved.start]⟩
    | leaveThread => cases hsv
  · rw [h.otherLanes lane hl] at hsv
    exact ⟨Nat.lt_of_lt_of_le (hs _ sv hsv).1 mono, fun par hp => Nat.lt_of_lt_of_le ((hs _ sv hsv).2 par hp) mono⟩

variable {b : BuildIdentity} {H : Host sessionABI}

/-- Every state of a run keeps its tickets below the counter. -/
theorem Run.ticketsBelow (r : Run b H) : ∀ j, j ≤ r.log.length → TicketsBelow (r.states j).activations := by
  intro j hj
  induction j with
  | zero =>
    rw [r.start.act]
    exact ticketsBelow_empty _
  | succ j ih =>
    exact (r.step j (by omega)).stack.ticketsBelow (ih (by omega))

/-- The ticket counter never decreases along a run. -/
theorem Run.nextTicket_mono (r : Run b H) {i j : Nat} (hij : i ≤ j) (hj : j ≤ r.log.length) :
    (r.states i).activations.nextTicket ≤ (r.states j).activations.nextTicket := by
  induction j, hij using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ j _ ih =>
    exact Nat.le_trans (ih (by omega)) (r.step j (by omega)).stack.current.monotone

/-- A label whose draw event is a linearization is a `draw` label, and the record names the label's activation. -/
theorem drawEvent_linearize {A : ABI} {p : Nat} {l : Label A p} {rec : DrawRecord p}
    (h : l.drawEvent = some (.linearize rec)) :
    ∃ ticket arg answer, l.observation = .draw ticket arg answer ∧
      rec = ⟨⟨l.activation.lane, l.activation.ticket, ticket, arg⟩, answer⟩ := by
  obtain ⟨act, obs⟩ := l
  cases obs with
  | draw ticket arg answer =>
    simp only [Label.drawEvent, Option.some.injEq, DrawEvent.linearize.injEq] at h
    exact ⟨ticket, arg, answer, rfl, h.symm⟩
  | returnSite r =>
    obtain ⟨site, arg, val, t⟩ := r
    cases site <;> simp [Label.drawEvent] at h
  | _ => simp [Label.drawEvent] at h

/-- A draw linearized for a public call comes after that call's entry: the call's activation is issued at its entry,
and a draw can only name a live activation as its parent. -/
theorem Run.linearize_after_enter (r : Run b H) {e L : Nat} {owner : Activation r.p} {c : Call}
    {args : SessionArgs c} {rec : DrawRecord r.p}
    (he : r.log[e]? = some ⟨owner, .enterABI c args⟩)
    (hL : (r.log.map Label.drawEvent)[L]? = some (some (.linearize rec)))
    (hpar : rec.call.parent = owner.ticket) : e < L := by
  obtain ⟨hle, hlabel⟩ := List.getElem?_eq_some_iff.mp he
  rw [List.getElem?_map] at hL
  obtain ⟨l, hl, hev⟩ := Option.map_eq_some_iff.mp hL
  obtain ⟨hLt, hlL⟩ := List.getElem?_eq_some_iff.mp hl
  obtain ⟨ticket, arg, answer, hobs, rfl⟩ := drawEvent_linearize hev
  -- the parent's ticket is below the counter at the draw
  have live : (r.states L).activations.stack l.activation.lane ≠ [] ∧
      l.activation.ticket.serial < (r.states L).activations.nextTicket := by
    have step := (r.step L hLt).stack
    rw [hlL] at step
    obtain ⟨act, obs⟩ := l
    simp only at hobs
    subst hobs
    obtain ⟨f, stack, hs⟩ := step.draw_is_live
    have below := r.ticketsBelow L (by omega) act.lane _ (by rw [hs]; exact List.mem_cons_self ..)
    exact ⟨by rw [hs]; simp, below.2 act rfl⟩
  -- the call's ticket equals the counter at its entry
  have fresh : owner.ticket.serial = (r.states e).activations.nextTicket := by
    have step := (r.step e hle).stack.current
    rw [hlabel] at step
    simp only [Label.bracket] at step
    generalize (r.states e).activations.stack owner.lane = s₁ at step
    generalize (r.states (e + 1)).activations.stack owner.lane = s₂ at step
    generalize (r.states (e + 1)).activations.nextTicket = n₂ at step
    cases step with
    | enter hf => exact hf
  have hparent : l.activation.ticket = owner.ticket := hpar
  by_contra hnot
  have hLe : L ≤ e := Nat.le_of_not_lt hnot
  have mono := r.nextTicket_mono hLe (by omega)
  rw [hparent] at live
  omega

/-- The activation stacks follow the run's log from any position to its end. -/
theorem Run.activationsFrom (r : Run b H) : ∀ j, j ≤ r.log.length →
    ActivationReplay (r.states j).activations (r.log.drop j) (r.states r.log.length).activations := by
  intro j hj
  induction h : r.log.length - j generalizing j with
  | zero =>
    have hjl : j = r.log.length := by omega
    subst hjl
    rw [List.drop_length]
    exact .nil _
  | succ n ih =>
    have hj' : j < r.log.length := by omega
    rw [List.drop_eq_getElem_cons hj']
    exact .cons (r.step j hj').stack (ih (j + 1) (by omega) (by omega))

/-- The activation stacks follow the whole log. -/
theorem Run.activations (r : Run b H) :
    ActivationReplay (r.states 0).activations r.log (r.states r.log.length).activations := by
  simpa using r.activationsFrom 0 (Nat.zero_le _)

/-- While a call holds input `iid` exclusively, no other public call that uses `iid` enters: the caller's borrowing
discipline. -/
theorem Run.no_enter_while_exclusive (r : Run b H) (hc : r.WellBehavedCaller)
    {owner : Activation r.p} {prior inner later : List (Label sessionABI r.p)}
    {c : Call} {args : SessionArgs c} {ret : CallReturn c} {out : SessionWriteback c args ret} {iid : InputId}
    (hlog : r.log = prior ++ ⟨owner, .enterABI c args⟩ :: (inner ++ ⟨owner, .leaveABI c args ret out⟩ :: later))
    (hacc : receiverAccess c = .exclusive iid)
    {l : Label sessionABI r.p} {c' : Call} {args' : SessionArgs c'} (hl : l ∈ inner)
    (hobs : l.observation = .enterABI c' args')
    (hacc' : receiverAccess c' = .exclusive iid ∨ receiverAccess c' = .shared iid) : False := by
  obtain ⟨hdisj, hbr⟩ := wellBehavedCaller_session hc
  have hno := inner_no_owner_abi hbr r.activations hlog
  obtain ⟨xs, ys, rfl⟩ := List.append_of_mem hl
  have hxsNo : ∀ l' ∈ xs, l'.activation = owner → l'.isABI = false :=
    fun l' hl' => hno l' (List.mem_append_left _ hl')
  have hOwnerIn : (owner, receiverAccess c) ∈ OpenPublic (prior ++ ⟨owner, .enterABI c args⟩ :: xs) := by
    rw [show prior ++ ⟨owner, .enterABI c args⟩ :: xs =
      (prior ++ [⟨owner, .enterABI c args⟩]) ++ xs by simp [List.append_assoc]]
    rw [OpenPublic_append]
    exact openPublic_mem_preserved openPublic_mem_of_enter hxsNo
  have hPref : (prior ++ ⟨owner, .enterABI c args⟩ :: xs) ++ [l] <+: r.log := by
    rw [hlog]
    exact ⟨ys ++ ⟨owner, .leaveABI c args ret out⟩ :: later, by simp [List.append_assoc]⟩
  have hd := hdisj.1 _ l hPref c' args' hobs
  rw [hacc] at hOwnerIn
  rcases hacc' with he | hs
  · rw [he] at hd
    exact (hd.2 owner).1 hOwnerIn
  · rw [hs] at hd
    exact hd.2 owner hOwnerIn

/-- A well-behaved host's transition satisfies the reference row of its label. -/
theorem WellBehavedHost.refStep {A : ABI} {H : Host A} (hH : WellBehavedHost H) {p : Nat}
    {atom : AtomicExecution p} {pos : Nat} {s t : CellState p} {l : Label A p} (h : H.cell atom pos s l t) :
    RefStep atom pos s l t := by
  cases hg : l.group
  · exact hH.memory atom pos s l t hg h
  · exact hH.threads atom pos s l t hg h
  · exact hH.unwinding atom pos s l t hg h
  · exact hH.sync atom pos s l t hg h
  · exact hH.limits atom pos s l t hg h
  · exact hH.files atom pos s l t hg h
  · exact hH.refcount atom pos s l t hg h
  · exact hH.boundary atom pos s l t hg h

/-- On a well-behaved host, the checkpoint draws follow the run's log from any position to its end. -/
theorem Run.drawReplayFrom (hH : WellBehavedHost H) (r : Run b H) : ∀ j, j ≤ r.log.length →
    DrawReplay (r.states j).cells.draws ((r.log.drop j).map Label.drawEvent) (r.states r.log.length).cells.draws := by
  intro j hj
  induction h : r.log.length - j generalizing j with
  | zero =>
    have hjl : j = r.log.length := by omega
    subst hjl
    rw [List.drop_length]
    exact .nil _
  | succ n ih =>
    have hj' : j < r.log.length := by omega
    rw [List.drop_eq_getElem_cons hj', List.map_cons]
    have tail := ih (j + 1) (by omega) (by omega)
    have d := (hH.refStep (r.step j hj').cells).draw
    unfold DrawAt at d
    cases e : r.log[j].drawEvent with
    | none =>
      rw [e] at d
      exact .skip (d ▸ tail)
    | some ev =>
      rw [e] at d
      exact .cons d tail

/-- On a well-behaved host, the checkpoint draws of a run replay from the initial counter. -/
theorem Run.drawReplay (hH : WellBehavedHost H) (r : Run b H) :
    DrawReplay (DrawState.initial r.p) (r.log.map Label.drawEvent) (r.states r.log.length).cells.draws := by
  have h := r.drawReplayFrom hH 0 (Nat.zero_le _)
  rw [r.start.draws] at h
  simpa using h

/-- Same-input order of draws (F1 across calls): a draw returned inside a call that holds `iid` exclusively is issued
below every draw linearized for a later call on `iid`. -/
theorem Run.sameInput_owner_lt (hH : WellBehavedHost H) (r : Run b H) (hc : r.WellBehavedCaller)
    {owner₁ : Activation r.p} {prior inner later : List (Label sessionABI r.p)}
    {c₁ : Call} {args₁ : SessionArgs c₁} {ret₁ : CallReturn c₁} {out₁ : SessionWriteback c₁ args₁ ret₁}
    {iid : InputId}
    (hlog : r.log = prior ++ ⟨owner₁, .enterABI c₁ args₁⟩ :: (inner ++ ⟨owner₁, .leaveABI c₁ args₁ ret₁ out₁⟩ :: later))
    (hacc₁ : receiverAccess c₁ = .exclusive iid)
    {e₂ : Nat} {owner₂ : Activation r.p} {c₂ : Call} {args₂ : SessionArgs c₂}
    (he₂ : r.log[e₂]? = some ⟨owner₂, .enterABI c₂ args₂⟩) (hacc₂ : receiverAccess c₂ = .exclusive iid)
    (hafter : prior.length < e₂)
    {d₁ : Nat} {rec₁ : DrawRecord r.p} (hd₁ : (r.log.map Label.drawEvent)[d₁]? = some (some (.returned rec₁)))
    (hin₁ : d₁ < prior.length + 1 + inner.length)
    {L₂ : Nat} {rec₂ : DrawRecord r.p} (hL₂ : (r.log.map Label.drawEvent)[L₂]? = some (some (.linearize rec₂)))
    (hpar₂ : rec₂.call.parent = owner₂.ticket)
    {a b' : UInt64} (ha : rec₁.answer = some a) (hb : rec₂.answer = some b') : a.toNat < b'.toNat := by
  have run := r.drawReplay hH
  obtain ⟨L₁, hL₁lt, hL₁⟩ := run.returned_has_linearization hd₁
  have hL₂gt := r.linearize_after_enter he₂ hL₂ hpar₂
  -- the second call enters after the first returns
  have hleave : prior.length + 1 + inner.length < e₂ := by
    by_contra hnot
    have hle : e₂ ≤ prior.length + 1 + inner.length := Nat.le_of_not_lt hnot
    rw [hlog] at he₂
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · -- inside the first call's span: the caller's borrowing forbids it
      have hk : e₂ - prior.length - 1 < inner.length := by omega
      have hget : (prior ++ ⟨owner₁, .enterABI c₁ args₁⟩ :: (inner ++ ⟨owner₁, .leaveABI c₁ args₁ ret₁ out₁⟩ :: later))[e₂]? =
          inner[e₂ - prior.length - 1]? := by
        rw [List.getElem?_append_right (by omega), show e₂ - prior.length = (e₂ - prior.length - 1) + 1 by omega,
          List.getElem?_cons_succ, List.getElem?_append_left hk]
        simp
      rw [hget] at he₂
      exact r.no_enter_while_exclusive hc hlog hacc₁ (List.mem_of_getElem? he₂) rfl (.inl hacc₂)
    · -- at the first call's return: not an entry
      subst heq
      rw [List.getElem?_append_right (by omega), show prior.length + 1 + inner.length - prior.length =
        inner.length + 1 by omega, List.getElem?_cons_succ, List.getElem?_append_right (by omega),
        Nat.sub_self, List.getElem?_cons_zero] at he₂
      simp at he₂
  exact run.linearize_owner_lt (by omega : L₁ < L₂) hL₁ hL₂ ha hb

/-- Every owner a run's draw returns is nonzero: the counter starts at zero and a successful draw issues a value above
it. -/
theorem Run.returned_owner_pos (hH : WellBehavedHost H) (r : Run b H) {d : Nat} {rec : DrawRecord r.p} {o : UInt64}
    (hd : (r.log.map Label.drawEvent)[d]? = some (some (.returned rec))) (ho : rec.answer = some o) :
    0 < o.toNat := by
  have run := r.drawReplay hH
  obtain ⟨L, -, hL⟩ := run.returned_has_linearization hd
  have bounds := (run.checkpointDraws 0).bounds
  have mem := drawProjection_mem hL 0
  exact (bounds.2 _ mem o ho).1

/-- Draws a run returns at two different positions issue different owners. -/
theorem Run.returned_owners_ne (hH : WellBehavedHost H) (r : Run b H) {d₁ d₂ : Nat} (hne : d₁ ≠ d₂)
    {rec₁ rec₂ : DrawRecord r.p} {o₁ o₂ : UInt64}
    (h₁ : (r.log.map Label.drawEvent)[d₁]? = some (some (.returned rec₁)))
    (h₂ : (r.log.map Label.drawEvent)[d₂]? = some (some (.returned rec₂)))
    (ho₁ : rec₁.answer = some o₁) (ho₂ : rec₂.answer = some o₂) : o₁ ≠ o₂ := by
  have run := r.drawReplay hH
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact run.ordered_return_owners_ne h h₁ h₂ ho₁ ho₂
  · exact (run.ordered_return_owners_ne h h₂ h₁ ho₂ ho₁).symm

end Leap.EndStatement
