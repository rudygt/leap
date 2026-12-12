module

public import LeapRefinement.Host.BodyPrefix

/-! Two fine bodies that admit the same histories: after every event list, each does the same next observable thing
(the same read, the same terminal with the same payload, or silent steps forever), so the host's stack rules
(`FinishedFrom`, `Body.unwound`, `SuspendedAt`) hold of one exactly when they hold of the other. -/

@[expose] public section

namespace Leap.Host.Occurrence

variable {α : Type}

/-- `f` reaches `g` by `n` silent steps. -/
inductive Body.ReducesN (b : Body Generated.signature α) : Nat → b.Frame → b.Frame → Prop where
  | refl (f) : Body.ReducesN b 0 f f
  | step {n f g h} : b.next f = .reduce g → Body.ReducesN b n g h → Body.ReducesN b (n + 1) f h

/-- What a body does next once its silent steps end. -/
inductive Shown (α : Type) where
  | read (site : Generated.Site) (arg : Generated.Arg site)
  | done (value : α)
  | fail (error : Aeneas.Std.Error)
  | diverge
  | unwind (error : Aeneas.Std.Error)
  | abort (error : Aeneas.Std.Error)
  /-- Silent steps forever. -/
  | silent

/-- The observable step of a frame's `next`; `none` for a silent step. -/
def Next.shown {F : Type} : Next Generated.signature F α → Option (Shown α)
  | .reduce _ => none
  | .read k a _ => some (.read k a)
  | .done v => some (.done v)
  | .fail e => some (.fail e)
  | .diverge => some .diverge
  | .unwind e => some (.unwind e)
  | .abort e => some (.abort e)

/-- After the event list `evs` from its entry, `b` next does `o`: its silent steps end at a frame showing `o`, or never
end (`o = .silent`). -/
def Body.Shows (b : Body Generated.signature α) (evs : List BindEvent) (o : Shown α) : Prop :=
  ∃ f, BodyPrefix b (.running b.entry) evs (.running f) ∧
    ((∃ n g, Body.ReducesN b n f g ∧ (b.next g).shown = some o) ∨
     (o = .silent ∧ ∀ n, ∃ g, Body.ReducesN b n f g))

/-- Two bodies admit the same histories: after every event list (sites, arguments, replies and tickets), they do the
same next observable thing. -/
def Body.SameHistories (b b' : Body Generated.signature α) : Prop :=
  ∀ evs o, b.Shows evs o ↔ b'.Shows evs o


theorem Body.ReducesN.snoc {b : Body Generated.signature α} {n : Nat} {f g g' : b.Frame}
    (h : Body.ReducesN b n f g) (hg : b.next g = .reduce g') : Body.ReducesN b (n + 1) f g' := by
  induction h with
  | refl => exact .step hg (.refl _)
  | step hf _ ih => exact .step hf (ih hg)

theorem BodyPrefix.congr_events {b : Body Generated.signature α} {i j : CursorState b.Frame} {xs ys : List BindEvent}
    (h : BodyPrefix b i xs j) (he : xs = ys) : BodyPrefix b i ys j := he ▸ h

theorem Body.ReducesN.toPrefix {b : Body Generated.signature α} {n : Nat} {f g : b.Frame}
    (h : Body.ReducesN b n f g) : BodyPrefix b (.running f) [] (.running g) := by
  induction h with
  | refl => exact .stop _
  | step hf _ ih => exact .reduce hf ih

/-- A prefix that ends waiting ends with the `enter` of the read its last running frame makes. -/
theorem BodyPrefix.waiting_split {b : Body Generated.signature α} {i final : CursorState b.Frame}
    {evs : List BindEvent} (h : BodyPrefix b i evs final) :
    ∀ f t, final = .waiting f t → (i = .waiting f t ∧ evs = []) ∨
      ∃ evs0 k a resume, evs = evs0 ++ [.enter t k a] ∧ BodyPrefix b i evs0 (.running f) ∧
        b.next f = .read k a resume := by
  induction h with
  | stop => intro f t he; exact .inl ⟨he, rfl⟩
  | reduce hst _ ih =>
    intro f t he
    rcases ih f t he with ⟨he', -⟩ | ⟨evs0, k, a, resume, rfl, hp, hr⟩
    · cases he'
    · exact .inr ⟨evs0, k, a, resume, rfl, .reduce hst hp, hr⟩
  | @enter f0 k a resume t0 xs final hst _ ih =>
    intro f t he
    rcases ih f t he with ⟨he', rfl⟩ | ⟨evs0, k', a', resume', rfl, hp, hr⟩
    · cases he'
      exact .inr ⟨[], k, a, resume, rfl, .stop _, hst⟩
    · exact .inr ⟨.enter t0 k a :: evs0, k', a', resume', rfl, .enter hst hp, hr⟩
  | leave hst _ ih =>
    intro f t he
    rcases ih f t he with ⟨he', -⟩ | ⟨evs0, k, a, resume, rfl, hp, hr⟩
    · cases he'
    · exact .inr ⟨_, k, a, resume, by simp, .leave hst hp, hr⟩

/-- Frame transport for the split: a saved frame of one body after an event list has a counterpart of the other after
the same list, running or waiting alike, waiting on the same ticket. -/
theorem Body.SameHistories.prefix {b b' : Body Generated.signature α} (h : Body.SameHistories b b')
    {evs : List BindEvent} {s : CursorState b.Frame} (hp : BodyPrefix b (.running b.entry) evs s) :
    ∃ s' : CursorState b'.Frame, BodyPrefix b' (.running b'.entry) evs s' ∧
      ∀ t, (∃ f, s = .waiting f t) ↔ (∃ f', s' = .waiting f' t) := by
  classical
  -- a frame either shows some step after finitely many silent ones, or reduces silently forever
  have shows_of_running : ∀ {c : Body Generated.signature α} {xs : List BindEvent} {f : c.Frame},
      BodyPrefix c (.running c.entry) xs (.running f) → ∃ o, c.Shows xs o := by
    intro c xs f hpf
    by_cases hall : ∀ n, ∃ g, Body.ReducesN c n f g
    · exact ⟨.silent, f, hpf, .inr ⟨rfl, hall⟩⟩
    · push Not at hall
      obtain ⟨n, hn⟩ := hall
      -- the first step at which the chain cannot continue shows something
      have : ∃ m g, Body.ReducesN c m f g ∧ (c.next g).shown ≠ none := by
        by_contra hno
        push Not at hno
        have hext : ∀ m, ∃ g, Body.ReducesN c m f g := by
          intro m
          induction m with
          | zero => exact ⟨f, .refl f⟩
          | succ m ih =>
            obtain ⟨g, hg⟩ := ih
            have hs := hno m g hg
            cases hnx : c.next g with
            | reduce g' => exact ⟨g', hg.snoc hnx⟩
            | _ => simp [hnx, Next.shown] at hs
        obtain ⟨g, hg⟩ := hext n
        exact hn g hg
      obtain ⟨m, g, hg, hsh⟩ := this
      obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp hsh
      exact ⟨o, f, hpf, .inl ⟨m, g, hg, ho⟩⟩
  cases s with
  | running f =>
    obtain ⟨o, ho⟩ := shows_of_running hp
    obtain ⟨f', hp', -⟩ := (h evs o).mp ho
    refine ⟨.running f', hp', fun t => ⟨?_, ?_⟩⟩
    · rintro ⟨_, he⟩; cases he
    · rintro ⟨_, he⟩; cases he
  | waiting f t =>
    rcases hp.waiting_split f t rfl with ⟨he, -⟩ | ⟨evs0, k, a, resume, rfl, hp0, hread⟩
    · cases he
    · have hsh : b.Shows evs0 (.read k a) := ⟨f, hp0, .inl ⟨0, f, .refl f, by simp [hread, Next.shown]⟩⟩
      obtain ⟨f0', hp0', hrest⟩ := (h evs0 (.read k a)).mp hsh
      rcases hrest with ⟨n, g', hg', hsh'⟩ | ⟨hne, -⟩
      · cases hnx : b'.next g' with
        | read k' a' resume' =>
          simp only [hnx, Next.shown, Option.some.injEq] at hsh'
          cases hsh'
          refine ⟨.waiting g' t, by simpa using (hp0'.append hg'.toPrefix).append (.enter (t := t) hnx (.stop (.waiting g' t))), fun t' => ?_⟩
          constructor
          · rintro ⟨_, he⟩; cases he; exact ⟨g', rfl⟩
          · rintro ⟨_, he⟩; cases he; exact ⟨f, rfl⟩
        | _ => simp [hnx, Next.shown] at hsh'
      · cases hne

/-- A finish after an event list is shown after it. -/
theorem Body.finished_iff_shows {b : Body Generated.signature α} {evs : List BindEvent} {v : α} :
    b.finished evs v ↔ b.Shows evs (.done v) := by
  constructor
  · rintro ⟨f, hp, hd⟩
    exact ⟨f, hp, .inl ⟨0, f, .refl f, by simp [hd, Next.shown]⟩⟩
  · rintro ⟨f, hp, ⟨n, g, hg, hsh⟩ | ⟨hne, -⟩⟩
    · cases hnx : b.next g with
      | done v' =>
        simp only [hnx, Next.shown, Option.some.injEq, Shown.done.injEq] at hsh
        subst hsh
        exact ⟨g, hp.append hg.toPrefix |>.congr_events (by simp), hnx⟩
      | _ => simp [hnx, Next.shown] at hsh
    · cases hne

/-- An unwind after an event list is shown after it. -/
theorem Body.unwound_iff_shows {b : Body Generated.signature α} {evs : List BindEvent} {e : Aeneas.Std.Error} :
    b.unwound evs e ↔ b.Shows evs (.unwind e) := by
  constructor
  · rintro ⟨f, hp, hd⟩
    exact ⟨f, hp, .inl ⟨0, f, .refl f, by simp [hd, Next.shown]⟩⟩
  · rintro ⟨f, hp, ⟨n, g, hg, hsh⟩ | ⟨hne, -⟩⟩
    · cases hnx : b.next g with
      | unwind e' =>
        simp only [hnx, Next.shown, Option.some.injEq, Shown.unwind.injEq] at hsh
        subst hsh
        exact ⟨g, hp.append hg.toPrefix |>.congr_events (by simp), hnx⟩
      | _ => simp [hnx, Next.shown] at hsh
    · cases hne

theorem Body.SameHistories.finished_iff {b b' : Body Generated.signature α} (h : Body.SameHistories b b')
    {evs : List BindEvent} {v : α} : b.finished evs v ↔ b'.finished evs v := by
  rw [Body.finished_iff_shows, Body.finished_iff_shows]; exact h evs _

theorem Body.SameHistories.unwound_iff {b b' : Body Generated.signature α} (h : Body.SameHistories b b')
    {evs : List BindEvent} {e : Aeneas.Std.Error} : b.unwound evs e ↔ b'.unwound evs e := by
  rw [Body.unwound_iff_shows, Body.unwound_iff_shows]; exact h evs _

end Leap.Host.Occurrence
