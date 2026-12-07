import Layered.Check.BaseTransport
import Layered.Check.HolderTransport
import Layered.Check.NativeVerdicts
import Layered.Check.PooledVerdicts
import Layered.Check.VerifierFrameTheorem
import LeapRefinement.Image.FreezeThaw

/-!
# The base verdict holder of a thawed input

`freeze_within` pools the verdicts under the view context's key, records them over the context's
terms, and seals and shares the term, level, name and name-key tables; `thaw` shares those bases
again and builds arenas over them, and installs the recorded verdicts as its base verdicts
(`freeze_within_parts`, `thaw_parts`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.EndStatement Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

/-- The names and name-key bases a returning `freeze_tables` gives are what `seal_shared` gives on
the environment's arenas. -/
theorem freeze_tables_bases {ev ev' : env.Environment}
    {names : storage.Base (alloc.sync.Arc Str)} {keys : storage.Base env.NameKey}
    {nm : storage.Map (alloc.sync.Arc Str) U32} {ni : storage.Map env.NameKey U32}
    {decls : storage.Map U32 (alloc.sync.Arc env.Decl)}
    (h : env.Environment.freeze_tables ev = Result.ok (some (names, keys, nm, ni, decls), ev')) :
    (∃ a, verified_arena.Arena.seal_shared ev.names = Result.ok (some names, a)) ∧
      ∃ a, verified_arena.Arena.seal_shared ev.name_keys = Result.ok (some keys, a) := by
  unfold env.Environment.freeze_tables at h
  obtain ⟨_, -, h0⟩ := bind_eq_ok h
  split at h0
  · simp at h0
  obtain ⟨_, -, h1⟩ := bind_eq_ok h0
  split at h1
  · simp at h1
  obtain ⟨⟨o, a⟩, ho, h2⟩ := bind_eq_ok h1
  simp only [uncurry_apply_pair] at h2
  split at h2
  · rename_i n0 hn0
    obtain ⟨⟨o1, a1⟩, ho1, h3⟩ := bind_eq_ok h2
    simp only [uncurry_apply_pair] at h3
    split at h3
    · rename_i k0 hk0
      obtain ⟨_, -, h4⟩ := bind_eq_ok h3
      obtain ⟨_, -, h5⟩ := bind_eq_ok h4
      obtain ⟨_, -, h6⟩ := bind_eq_ok h5
      obtain ⟨_, -, h7⟩ := bind_eq_ok h6
      obtain ⟨_, -, h8⟩ := bind_eq_ok h7
      have h9 := Result.ok_injective h8
      simp only [Prod.mk.injEq, Option.some.injEq] at h9
      obtain ⟨⟨rfl, rfl, -⟩, -⟩ := h9
      exact ⟨⟨a, ho⟩, a1, ho1⟩
    · simp at h3
  · simp at h2

/-- `Frozen::renew_pages` renews each table's base. -/
theorem frozen_renew_bases {x y : snapshot.thaw.Frozen} (h : snapshot.thaw.Frozen.renew_pages x = Result.ok y) :
    storage.Base.renew_pages x.nodes = Result.ok y.nodes ∧ storage.Base.renew_pages x.levels = Result.ok y.levels ∧
      storage.Base.renew_pages x.names = Result.ok y.names ∧
      storage.Base.renew_pages x.name_keys = Result.ok y.name_keys ∧ y.verdicts = x.verdicts := by
  unfold snapshot.thaw.Frozen.renew_pages at h
  obtain ⟨b, hb, h0⟩ := bind_eq_ok h
  obtain ⟨_, -, h1⟩ := bind_eq_ok h0
  obtain ⟨b2, hb2, h2⟩ := bind_eq_ok h1
  obtain ⟨b3, hb3, h3⟩ := bind_eq_ok h2
  obtain ⟨b4, hb4, h4⟩ := bind_eq_ok h3
  obtain ⟨_, -, h5⟩ := bind_eq_ok h4
  obtain ⟨_, -, h6⟩ := bind_eq_ok h5
  obtain ⟨_, -, h7⟩ := bind_eq_ok h6
  obtain ⟨_, -, h8⟩ := bind_eq_ok h7
  cases Result.ok_injective h8
  exact ⟨hb, hb2, hb3, hb4, rfl⟩

/-- A refused branch of a freeze returns no frozen product. -/
macro "refused_freeze" h:ident : tactic =>
  `(tactic| first
    | (simp at $h:ident; done)
    | (obtain ⟨_, -, hh⟩ := Leap.Refinement.Fixpoint.bind_eq_ok $h; simp at hh))

/-- A returning freeze took the view context, pooled under its key, recorded over its terms, and
froze the sealed and shared tables with the recorded verdicts, renewed over its budget. -/
theorem freeze_within_parts {input : parse.Input} {budget : Usize}
    {fr : alloc.sync.Arc snapshot.thaw.Frozen}
    (h : snapshot.thaw.freeze_within input budget = Result.ok (.Ok fr)) :
    ∃ (c : alloc.sync.Arc synthetic.Context) (input1 : parse.Input) (known : nbe.Known)
      (verdicts : NativeVerdicts) (ops : Slice U32) (t : term.Terms) (verdicts1 : NativeVerdicts)
      (fr0 : snapshot.thaw.Frozen),
      (fr = fr0 ∨ snapshot.thaw.Frozen.renew_pages fr0 = Result.ok fr) ∧
      parse.views.Input.context input = Result.ok (c, input1) ∧
      synthetic.Context.impl.known c = Result.ok known ∧
      parse.Input.pooled_verdicts input1 known = Result.ok verdicts ∧
      native.record input1.t input1.env c verdicts ops = Result.ok (t, verdicts1) ∧
      (∃ a, verified_arena.Arena.seal_shared t.scope.nodes = Result.ok (some fr0.nodes, a)) ∧
      (∃ a, verified_arena.Arena.seal_shared t.u.levels = Result.ok (some fr0.levels, a)) ∧
      (∃ a, verified_arena.Arena.seal_shared input1.env.names = Result.ok (some fr0.names, a)) ∧
      (∃ a, verified_arena.Arena.seal_shared input1.env.name_keys = Result.ok (some fr0.name_keys, a)) ∧
      fr0.verdicts = (known, verdicts1) := by
  unfold snapshot.thaw.freeze_within at h
  obtain ⟨r, -, h0⟩ := bind_eq_ok h
  split at h0
  swap
  · simp at h0
  obtain ⟨_, -, h1⟩ := bind_eq_ok h0
  split at h1
  · refused_freeze h1
  obtain ⟨_, -, h2⟩ := bind_eq_ok h1
  split at h2
  · refused_freeze h2
  obtain ⟨_, -, h3⟩ := bind_eq_ok h2
  split at h3
  · refused_freeze h3
  obtain ⟨_, -, h4⟩ := bind_eq_ok h3
  split at h4
  · refused_freeze h4
  obtain ⟨_, -, h5⟩ := bind_eq_ok h4
  split at h5
  · refused_freeze h5
  obtain ⟨_, -, h6⟩ := bind_eq_ok h5
  split at h6
  · refused_freeze h6
  obtain ⟨⟨context, input1⟩, hctx, h7⟩ := bind_eq_ok h6
  simp only [uncurry_apply_pair] at h7
  obtain ⟨c0, hc0, h8⟩ := bind_eq_ok h7
  simp only [lift, alloc.sync.Arc.deref] at hc0
  cases Result.ok_injective hc0
  obtain ⟨known, hknown, h9⟩ := bind_eq_ok h8
  obtain ⟨verdicts, hpool, h10⟩ := bind_eq_ok h9
  obtain ⟨operations, -, h11⟩ := bind_eq_ok h10
  obtain ⟨c1, hc1, h12⟩ := bind_eq_ok h11
  simp only [lift, alloc.sync.Arc.deref] at hc1
  cases Result.ok_injective hc1
  obtain ⟨⟨t, verdicts1⟩, hrec, h13⟩ := bind_eq_ok h12
  simp only [uncurry_apply_pair] at h13
  obtain ⟨⟨o, a⟩, hno, h14⟩ := bind_eq_ok h13
  simp only [uncurry_apply_pair] at h14
  split at h14
  · refused_freeze h14
  obtain ⟨⟨o1, a1⟩, -, h15⟩ := bind_eq_ok h14
  simp only [uncurry_apply_pair] at h15
  split at h15
  · refused_freeze h15
  obtain ⟨⟨o2, a2⟩, hlv, h16⟩ := bind_eq_ok h15
  simp only [uncurry_apply_pair] at h16
  split at h16
  · refused_freeze h16
  obtain ⟨⟨o3, i⟩, -, h17⟩ := bind_eq_ok h16
  simp only [uncurry_apply_pair] at h17
  split at h17
  · refused_freeze h17
  obtain ⟨⟨o4, e⟩, hft, h18⟩ := bind_eq_ok h17
  simp only [uncurry_apply_pair] at h18
  split at h18
  · refused_freeze h18
  rename_i t1
  obtain ⟨names, keys, nm, ni, decls⟩ := t1
  obtain ⟨⟨an, hn⟩, ak, hk⟩ := freeze_tables_bases hft
  try simp only [uncurry_apply_pair] at h18
  obtain ⟨⟨views, input2⟩, -, h19⟩ := bind_eq_ok h18
  simp only [uncurry_apply_pair] at h19
  obtain ⟨_, -, h20⟩ := bind_eq_ok h19
  obtain ⟨_, -, h21⟩ := bind_eq_ok h20
  obtain ⟨_, -, h22⟩ := bind_eq_ok h21
  obtain ⟨_, -, h23⟩ := bind_eq_ok h22
  split at h23
  · obtain ⟨frozen, hren, h24⟩ := bind_eq_ok h23
    obtain ⟨a3, ha3, h25⟩ := bind_eq_ok h24
    have h26 := Result.ok_injective h25
    simp only [core.result.Result.Ok.injEq] at h26
    subst h26
    cases Result.ok_injective ha3
    exact ⟨context, input1, known, verdicts, _, t, verdicts1, _, .inr hren, hctx, hknown, hpool, hrec,
      ⟨a, hno⟩, ⟨a2, hlv⟩, ⟨an, hn⟩, ⟨ak, hk⟩, rfl⟩
  · obtain ⟨a3, ha3, h24⟩ := bind_eq_ok h23
    have h25 := Result.ok_injective h24
    simp only [core.result.Result.Ok.injEq] at h25
    subst h25
    cases Result.ok_injective ha3
    exact ⟨context, input1, known, verdicts, _, t, verdicts1, _, .inl rfl, hctx, hknown, hpool, hrec,
      ⟨a, hno⟩, ⟨a2, hlv⟩, ⟨an, hn⟩, ⟨ak, hk⟩, rfl⟩

/-- A thaw shares the frozen bases of the term, level, name and name-key tables and builds the
input's arenas over them, and installs the frozen verdicts. -/
theorem thaw_parts {fr : alloc.sync.Arc snapshot.thaw.Frozen}
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : parse.Input} (h : snapshot.thaw.thaw fr threads = Result.ok inp) :
    (∃ b, storage.Base.share fr.nodes = Result.ok b ∧ verified_arena.Arena.from_base b = Result.ok inp.t.scope.nodes) ∧
    (∃ b, storage.Base.share fr.levels = Result.ok b ∧ verified_arena.Arena.from_base b = Result.ok inp.t.u.levels) ∧
    (∃ b, storage.Base.share fr.names = Result.ok b ∧ verified_arena.Arena.from_base b = Result.ok inp.env.names) ∧
    (∃ b, storage.Base.share fr.name_keys = Result.ok b ∧
      verified_arena.Arena.from_base b = Result.ok inp.env.name_keys) ∧
    inp.base_verdicts = fr.verdicts := by
  unfold snapshot.thaw.thaw at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  iterate 6 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
  obtain ⟨a2, ha2, h⟩ := bind_eq_ok h
  iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨b3, hb3, h⟩ := bind_eq_ok h
  obtain ⟨a3, ha3, h⟩ := bind_eq_ok h
  obtain ⟨b4, hb4, h⟩ := bind_eq_ok h
  obtain ⟨a4, ha4, h⟩ := bind_eq_ok h
  iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨e, he, h⟩ := bind_eq_ok h
  obtain ⟨input1, hv, h⟩ := bind_eq_ok h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold parse.Input.thaw_views at hv
  obtain ⟨_, -, hv⟩ := bind_eq_ok hv
  cases Result.ok_injective hv
  unfold env.Environment.from_loaded at he
  simp only [lift, alloc.sync.Arc.new, bind_ok] at he
  obtain ⟨_, -, he⟩ := bind_eq_ok he
  cases Result.ok_injective he
  refine ⟨⟨b, hb, ha⟩, ⟨b2, hb2, ha2⟩, ⟨b3, hb3, ha3⟩, ⟨b4, hb4, ha4⟩, ?_⟩
  simp only [BuiltinClone] at hp
  exact (Result.ok_injective hp).symm

theorem known_of_impl {c : synthetic.Context} {k : nbe.Known} (h : synthetic.Context.impl.known c = Result.ok k) :
    k = c.known := by
  unfold synthetic.Context.impl.known at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  exact (Result.ok_injective h).symm

/-- A frozen table keeps the source arena's reads, renewed or not. -/
theorem BaseKeeps.frozen {T : Type} {a : verified_arena.Arena T} {b b' : storage.Base T}
    (h : BaseKeeps a b) (hr : b' = b ∨ storage.Base.renew_pages b = Result.ok b') : BaseKeeps a b' := by
  rcases hr with rfl | hr
  · exact h
  · exact h.renew hr

/-- The base verdicts of a thawed input hold. `freeze_within` pools the verdicts under the view
context's key, records them over the context's terms, and freezes the recorded pair; `thaw` installs
it over tables that extend the recorded terms' and the context's environment's, so the holder the
record gives grows to the thawed input.

Its premises:
- host assumption: the `Arc::get_mut` contract at `storage.Base` (`arc`);
- session facts at the view context the freeze takes (`hctx`), among them the in-memory term, level,
  name and name-key arenas whose layouts the transport reads, and a declaration map without a flat
  part. -/
theorem freeze_thaw_base_holder (arc : ArcBaseGetMutLaw) {input : parse.Input} {budget : Usize}
    {fr : alloc.sync.Arc snapshot.thaw.Frozen}
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner} {inp : parse.Input}
    (hctx : ∀ c input1, parse.views.Input.context input = Result.ok (c, input1) →
      ∃ rows, StoreOK input1.t.u.levels input1.t.scope ∧ LevelArenaWF input1.t.u.levels ∧ InstOK input1.t ∧
        EnvOK input1.t input1.env c rows ∧ nbe.Known.new input1.env c = Result.ok c.known ∧
        KnownResolutions input1.env c c.known ∧ DeclsClosed input1.t input1.env ∧
        HolderOK input1.t input1.env input1.base_verdicts.1 input1.base_verdicts.2 ∧
        (∀ s ∈ input1.stores.val, HolderOK input1.t input1.env s.verdict_known s.native) ∧
        InMemoryArenaWF input1.env.name_keys ∧ input1.env.decls.flat = none)
    (hf : snapshot.thaw.freeze_within input budget = Result.ok (.Ok fr))
    (ht : snapshot.thaw.thaw fr threads = Result.ok inp) :
    HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2 := by
  obtain ⟨c, input1, known, verdicts, ops, t, verdicts1, fr0, hfr, hc, hk, hp, hrec, ⟨a, hno⟩, ⟨a2, hlv⟩,
    ⟨an, hnm⟩, ⟨ak, hky⟩, hver⟩ := freeze_within_parts hf
  have henv := Leap.Image.context_env hc
  obtain ⟨rows, hs, hl, hi, he, hkn, hr, hcl, hbase, hpool, hkw, hdf⟩ := hctx c input1 hc
  cases known_of_impl hk
  have hv := pooled_verdicts_ok hr.headsAt hbase hpool hp
  obtain ⟨hs', hl', -, -, -, -, hv', -, -⟩ :=
    record_frame_verdicts (verifierFrame_of_base arc) hs hl hi he hkn hr hcl hv hrec
  have hold : HolderOK t input1.env c.known verdicts1 := hv'.holder hr
  -- the frozen tables keep the recorded terms' and the context environment's reads
  have hfr' : ∀ {T : Type} (sel : snapshot.thaw.Frozen → storage.Base T), (∀ x y,
      snapshot.thaw.Frozen.renew_pages x = Result.ok y → storage.Base.renew_pages (sel x) = Result.ok (sel y)) →
      sel fr = sel fr0 ∨ storage.Base.renew_pages (sel fr0) = Result.ok (sel fr) := by
    intro T sel hsel
    rcases hfr with rfl | hren
    · exact .inl rfl
    · exact .inr (hsel _ _ hren)
  have kn := (BaseKeeps.seal_shared arc (InMemoryArenaWF.layout hs'.terms.wf.nodes).1 (InMemoryArenaWF.layout hs'.terms.wf.nodes).2 hno).frozen
    (hfr' (·.nodes) fun _ _ h => (frozen_renew_bases h).1)
  have kl := (BaseKeeps.seal_shared arc (InMemoryArenaWF.layout hl'.mem).1 (InMemoryArenaWF.layout hl'.mem).2 hlv).frozen
    (hfr' (·.levels) fun _ _ h => (frozen_renew_bases h).2.1)
  have kN := (BaseKeeps.seal_shared arc (InMemoryArenaWF.layout he.namesWF).1
    (InMemoryArenaWF.layout he.namesWF).2 hnm).frozen
    (hfr' (·.names) fun _ _ h => (frozen_renew_bases h).2.2.1)
  have kK := (BaseKeeps.seal_shared arc (InMemoryArenaWF.layout hkw).1 (InMemoryArenaWF.layout hkw).2 hky).frozen
    (hfr' (·.name_keys) fun _ _ h => (frozen_renew_bases h).2.2.2.1)
  obtain ⟨⟨bn, hbn, han⟩, ⟨bl, hbl, hal⟩, ⟨bN, hbN, haN⟩, ⟨bK, hbK, haK⟩, hbv⟩ := thaw_parts ht
  have enodes := ((kn.share hbn).from_base han).1
  have elevels := ((kl.share hbl).from_base hal).1
  have enames := ((kN.share hbN).from_base haN).2
  have ekeys := ((kK.share hbK).from_base haK).2
  -- the thawed declarations are looked up as the context environment's
  have hfd : fr.decls = input1.env.decls := by
    rw [henv]
    rcases Leap.Image.freeze_decls hf with h | h
    · exact h
    · unfold Leap.Image.renewDecls storage.Map.renew_pages at h
      rw [← henv, hdf] at h
      rw [henv] at h
      exact (Result.ok_injective h).symm
  have hrows : RowsKept input1.env inp.env := by
    intro m d hd
    refine ⟨d, ?_, RowKept.refl d⟩
    rw [Leap.Image.thaw_decls ht, hfd]
    exact hd
  have hverd : inp.base_verdicts = (c.known, verdicts1) := by
    rw [hbv, ← hver]
    rcases hfr with rfl | hren
    · rfl
    · exact (frozen_renew_bases hren).2.2.2.2
  rw [hverd]
  exact hold.grow enodes elevels ekeys enames hrows

#print axioms freeze_thaw_base_holder

end Layered.Check
