module

public import LeapRefinement.Host.FineReplies

/-! (B) at `pagesGet` in a session run: with no super `OnceLock` cell ever allocated, none exists at any state, so
no fine `Pages::get` returns and no returned call's coarse cursor holds a `pagesGet` reply. -/

@[expose] public section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Result Kernel Leap.Statement Leap.Host Leap.Host.Occurrence Leap.Host.Generated

/-- No super `OnceLock` entry exists. -/
def SuperNone {p : Nat} (s : CellState p) : Prop :=
  ∀ k c, s.onceLocks.entries k .super c = none

theorem OnceLockState.set_page_super {p : Nat} (s : OnceLockState p) (k : PageRecordKind) (id : Nat)
    (v : Option (OnceLockCell p (OnceLockLevel.page.Value k))) (k' : PageRecordKind) (c : Nat) :
    (s.set k .page id v).entries k' .super c = s.entries k' .super c := by
  unfold OnceLockState.set
  by_cases hk : k' = k
  · subst hk; simp
  · simp [hk]

theorem OnceLockState.alloc_page_super {p : Nat} (s : OnceLockState p) (k : PageRecordKind) (k' : PageRecordKind)
    (c : Nat) : (s.alloc k .page).entries k' .super c = s.entries k' .super c := by
  unfold OnceLockState.alloc
  exact OnceLockState.set_page_super _ _ _ _ _ _

set_option maxHeartbeats 4000000 in
/-- A cell effect that allocates no super cell keeps every super entry absent. -/
theorem cellEffect_superNone {A : ABI} {p pos : Nat} {s t : CellState p} {l : Label A p} {preds : List Nat}
    (heff : CellEffect s l pos t preds)
    (hnot : ∀ k a v tk, l.observation ≠ .returnSite ⟨.onceLockNew k .super, a, v, tk⟩)
    (hs : SuperNone s) : SuperNone t := by
  obtain ⟨th, td, tt, tol, tm, tf⟩ := t
  obtain ⟨act, obs⟩ := l
  cases obs
  case envFile e =>
    obtain ⟨_, -, ht, -⟩ := heff
    intro k c
    have := congrArg (fun st : CellState p => st.onceLocks.entries k .super c) ht
    simp only at this
    rw [this]; exact hs k c
  case returnSite r =>
    obtain ⟨tls, -, heff⟩ := heff
    obtain ⟨site, arg, val, tk⟩ := r
    cases site
    case onceLockNew k0 lv =>
      cases lv
      · exact absurd rfl (hnot k0 arg val tk)
      · obtain ⟨-, ht, -⟩ := heff
        simp only [CellState.mk.injEq] at ht
        obtain ⟨-, -, -, rfl, -, -⟩ := ht
        intro k c
        rw [OnceLockState.alloc_page_super]
        exact hs k c
    case onceLockGetMut k0 =>
      obtain ⟨h1, -⟩ := heff
      rw [hs] at h1
      cases h1
    case onceLockGetMutBack k0 =>
      obtain ⟨-, ⟨held, h1⟩, -⟩ := heff
      rw [hs] at h1
      cases h1
    case onceLockTake k0 =>
      obtain ⟨-, -, ht, -⟩ := heff
      simp only [CellState.mk.injEq] at ht
      obtain ⟨-, -, -, rfl, -, -⟩ := ht
      intro k c
      rw [OnceLockState.set_page_super]
      exact hs k c
    case mutexNew m =>
      intro k c
      cases m <;> (unfold SiteEffect at heff; aesop)
    case send k0 =>
      intro k c
      obtain ⟨tx, v⟩ := arg
      unfold SiteEffect at heff
      aesop
    case spawn =>
      intro k c
      obtain ⟨x, start⟩ := arg
      unfold SiteEffect at heff
      cases val <;> aesop
    all_goals unfold SiteEffect at heff
    all_goals intro k c
    all_goals unfold SuperNone at hs
    all_goals aesop
  case onceLockInit t0 k0 lv c0 val =>
    obtain ⟨tls, -, heff⟩ := heff
    cases lv
    · obtain ⟨h1, -⟩ := heff
      rw [hs] at h1
      cases h1
    · obtain ⟨-, ht, -⟩ := heff
      simp only [CellState.mk.injEq] at ht
      obtain ⟨-, -, -, rfl, -, -⟩ := ht
      intro k c
      rw [OnceLockState.set_page_super]
      exact hs k c
  all_goals obtain ⟨tls, -, heff⟩ := heff
  all_goals intro k c
  all_goals unfold SuperNone at hs
  all_goals aesop

/-- The reference row keeps every super entry absent at a label that allocates no super cell. -/
theorem refStep_superNone {A : ABI} {p : Nat} {atom : AtomicExecution p} {pos : Nat} {s t : CellState p}
    {l : Label A p} (h : RefStep atom pos s l t)
    (hnot : ∀ k a v tk, l.observation ≠ .returnSite ⟨.onceLockNew k .super, a, v, tk⟩) (hs : SuperNone s) :
    SuperNone t := by
  obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := h
  split at heff
  · intro k c
    rw [heff.2.2.1]
    exact hs k c
  · exact cellEffect_superNone heff hnot hs

variable {b : BuildIdentity} {H : Host sessionABI}

/-- No label of the run returns a super `OnceLock` allocation. -/
def Run.NoSuperAlloc (r : Run b H) : Prop :=
  ∀ (j : Nat) (hj : j < r.log.length) (owner : Activation r.p) (k : PageRecordKind)
    (a : Generated.Arg (.onceLockNew k .super)) (v : Generated.Reply (.onceLockNew k .super)) (t : Nat),
    r.log[j] ≠ ⟨owner, .returnSite ⟨.onceLockNew k .super, a, v, t⟩⟩

/-- With no super allocation, no super entry exists at any state of the run. -/
theorem Run.superEntries_none (hH : WellBehavedHost H) (r : Run b H) (hno : r.NoSuperAlloc) :
    ∀ m, m ≤ r.log.length → ∀ k c, (r.states m).cells.onceLocks.entries k .super c = none := by
  intro m
  induction m with
  | zero =>
    intro _ k c
    rw [r.start.onceLocks]
    rfl
  | succ m ih =>
    intro hm
    have hml : m < r.log.length := by omega
    refine refStep_superNone (hH.refStep (r.step m hml).cells) ?_ (ih (by omega))
    intro k a v tk heq
    apply hno m hml r.log[m].activation k a v tk
    rw [← heq]

/-- A fine `Pages::get` returning on replies none of which is a super `get_or_init` reply of its kind: impossible. Its
body reads the super `get_or_init` before any return. -/
theorem pagesGet_needs_super (k : PageRecordKind) {p : storage.page_cache.Pages k.Elem} {i : Usize}
    {q mid : Cursor Generated.signature} {v : k.Elem}
    (h : (Twin.fineOp (.pagesGet k) (p, i)).eval (Twin.fineOp (.pagesGet k) (p, i)).entry q = ok (v, mid))
    (hq : AllReplies (fun x : ReplyAt Generated.signature =>
      ∀ a w t, x ≠ ⟨.onceLockGetOrInit k .super, a, w, t⟩) q) : False := by
  cases k <;> (
    obtain ⟨_, -, h⟩ := FinePages.gbind_lift_ok h
    obtain ⟨_, -, h⟩ := FinePages.gbind_lift_ok h
    obtain ⟨_, -, h⟩ := FinePages.gbind_lift_ok h
    obtain ⟨_, -, h⟩ := FinePages.gbind_lift_ok h
    obtain ⟨_, -, h⟩ := FinePages.gbind_lift_ok h
    obtain ⟨a4, mid', hr, -⟩ := FinePages.gbind_ok h
    obtain ⟨t, rfl⟩ := gread_ok hr
    exact hq _ List.mem_cons_self _ _ _ rfl)

/-- With no super entry at any state, no reply an activation consumed is a super `get_or_init` reply. -/
theorem Run.cursor_noSuperGet (hH : WellBehavedHost H) (r : Run b H) (hno : r.NoSuperAlloc) {j : Nat}
    (hj : j ≤ r.log.length) (owner : Activation r.p) :
    AllReplies (fun x : ReplyAt Generated.signature => ∀ k a w t, x ≠ ⟨.onceLockGetOrInit k .super, a, w, t⟩)
      (cursorFor owner (r.log.take j)) := by
  intro x hx k a w t hxe
  subst hxe
  obtain ⟨l, hl, hdr⟩ := List.mem_filterMap.1 hx
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hl
  simp only [List.length_take] at hp
  have hpl : p < r.log.length := by omega
  rw [List.getElem_take] at hdr
  have hnone := r.superEntries_none hH hno p (Nat.le_of_lt hpl)
  have hcell := hH.refStep (r.step p hpl).cells
  generalize hlp : r.log[p] = l at hcell hdr
  obtain ⟨act, obs⟩ := l
  cases obs
  case returnSite rep =>
    simp only [directReply] at hdr
    split at hdr
    · cases hdr
      obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := hcell
      split at heff
      · simp [Label.group, Site.group] at *
      · obtain ⟨tls, -, heff⟩ := heff
        obtain ⟨h1, -⟩ := heff
        rw [hnone] at h1
        cases h1
    · cases hdr
  all_goals simp [directReply] at hdr

/-- On a run with no super allocation, a coarse cursor realized on any activation's replies holds no `pagesGet` reply.
-/
theorem Run.realized_noPagesGet (hH : WellBehavedHost H) (r : Run b H) (hno : r.NoSuperAlloc) {j : Nat}
    (hj : j ≤ r.log.length) (owner : Activation r.p) {cs : Cursor pureSignature} {rest : Cursor Generated.signature}
    (hreal : RealizedBy Twin.fineOp (cursorFor owner (r.log.take j)) cs rest) :
    AllReplies (fun x : ReplyAt pureSignature => ∀ k, x.site ≠ .pagesGet k) cs := by
  refine RealizedBy.allReplies (fun key a q v mid run hq t k' hk => ?_) hreal (r.cursor_noSuperGet hH hno hj owner)
  cases hk
  obtain ⟨p, i⟩ := a
  exact pagesGet_needs_super k' run (fun x hx => hq x hx k')

end Leap.EndStatement
