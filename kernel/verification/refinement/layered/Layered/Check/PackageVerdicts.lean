import Layered.Check.PackageContext
import Layered.Check.PooledVerdicts
import Layered.Check.NativeVerdicts
import Layered.Nbe.Physical.InitEngine

/-! # The verdict map recorded before a package is installed -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe.Physical

namespace Layered.Check

private theorem seed_loop (P : U32 → Prop)
    (xs : List (U32 × Bool)) (inp rest : parse.Input) (store out : nbe.Store)
    (h : parse.Input.package_store_loop inp store ⟨xs⟩ = ok (rest, out))
    (hc : ∀ n, (n, true) ∈ store.native.contents.entries → P n)
    (hb : ∀ n, (n, true) ∈ xs → P n) :
    rest = inp ∧ out = { store with native := out.native } ∧
      (∀ n, (n, true) ∈ out.native.contents.entries → P n) := by
  induction xs generalizing store with
  | nil =>
    rw [parse.Input.package_store_loop] at h
    simp only [std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
      bind_ok] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, rfl, hc⟩
  | cons p xs ih =>
    obtain ⟨k, v⟩ := p
    rw [parse.Input.package_store_loop] at h
    simp only [std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
      nbe.Store.verdicts, bind_ok] at h
    obtain ⟨⟨entry, back⟩, hent, h⟩ := bind_eq_ok h
    obtain ⟨⟨b, set⟩, hins, h⟩ := bind_eq_ok h
    have seeded : ∀ n, (n, true) ∈ (back (set b)).contents.entries → P n := by
      unfold std.collections.hash.map.HashMap.entry at hent
      rw [KernelModel.search_identity _ Leap.Refinement.Models.eqSpec_u32] at hent
      simp only [bind_ok] at hent
      split at hent
      · rename_i stored old hfind
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hent)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hins)
        have hmem := List.mem_of_find?_eq_some hfind
        intro n hn
        obtain ⟨⟨m, w⟩, hm, he⟩ := List.mem_map.mp hn
        have hmn := (Prod.mk.inj he).1
        subst n
        have hw := (Prod.mk.inj he).2
        by_cases same : m = stored
        · simp only [same, ↓reduceIte] at hw
          exact hc m (by simpa only [same, ← hw] using hmem)
        · simp only [same, ↓reduceIte] at hw
          exact hc m (by simpa only [← hw] using hm)
      · split at hent
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hent)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hins)
          intro n hn
          rcases List.mem_cons.mp hn with he | hold
          · cases he; exact hb _ (List.mem_cons_self ..)
          · exact hc n (List.mem_filter.mp hold).1
        · simp at hent
    obtain ⟨same, shape, hv⟩ := ih { store with native := back (set b) } h seeded (fun n hn => hb n (List.mem_cons_of_mem _ hn))
    exact ⟨same, shape, hv⟩

/-- The selected store keeps the value fields returned by `for_context`. The base supplies
missing bindings only when its whole key matches the captured context. -/
theorem package_store_frame {inp rest : parse.Input} {ctx : synthetic.Context} {store : nbe.Store}
    (res : KnownResolutions inp.env ctx ctx.known)
    (checks : HolderOK inp.t inp.env inp.checks.verdict_known inp.checks.native)
    (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (h : parse.Input.package_store inp ctx = ok (store, rest)) :
    ∃ fresh selected, nbe.Store.Insts.CoreDefaultDefault.default = ok fresh ∧
      rest = { inp with checks := fresh } ∧ nbe.Store.for_context inp.checks ctx = ok selected ∧
      store = { selected with native := store.native } ∧ store.verdict_known = ctx.known ∧
      VerdictsOK inp.t inp.env ctx store.native ∧ HolderOK inp.t inp.env store.verdict_known store.native := by
  classical
  unfold parse.Input.package_store at h
  obtain ⟨⟨old, fresh⟩, ht, h⟩ := bind_eq_ok h
  unfold core.mem.take at ht
  obtain ⟨_, hf, ht⟩ := bind_eq_ok ht
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ht)
  obtain ⟨selected, hs, h⟩ := bind_eq_ok h
  obtain ⟨k, hk, h⟩ := bind_eq_ok h
  unfold synthetic.Context.impl.known at hk
  obtain ⟨_, _, hk⟩ := bind_eq_ok hk
  cases Result.ok_injective hk
  obtain ⟨key, valid, holder⟩ := for_context_verdicts res checks hs
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  rw [Layered.Nbe.verdict_known_eq] at hb
  cases Result.ok_injective hb
  split at h
  · rename_i eq
    obtain ⟨it, hit, h⟩ := bind_eq_ok h
    obtain ⟨⟨i, seeded⟩, hseed, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hiter := KernelModel.map_iter_spec inp.base_verdicts.2
    change std.collections.hash.map.HashMap.iter _ = ok it at hit
    rw [hit, WP.spec_ok] at hiter
    obtain ⟨same, shape, hv⟩ := seed_loop (NativeMatch inp.t inp.env ctx) _ _ _ _ _ hseed valid
      (fun n hn => base ctx (by rw [← of_decide_eq_true eq]; exact res.headsAt) n (hiter.1.subset hn))
    have stored : seeded.verdict_known = ctx.known := (congrArg nbe.Store.verdict_known shape).trans key
    exact ⟨_, _, hf, same, hs, shape, stored, hv, stored ▸ (VerdictsOK.holder hv res)⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨_, _, hf, rfl, hs, rfl, key, valid, holder⟩

/-- Every positive verdict of `s'` comes from `s` or from the base verdicts `base`, each under a key equal to
`s'`'s. Negative verdicts are unconstrained: receipts are owed only for positive entries (`VerdictsOK`). -/
def VerdictsFrom (s' s : nbe.Store) (base : nbe.Known × NativeVerdicts) : Prop :=
  ∀ m, (m, true) ∈ s'.native.contents.entries →
    ((m, true) ∈ s.native.contents.entries ∧ s'.verdict_known = s.verdict_known) ∨
    ((m, true) ∈ base.2.contents.entries ∧ s'.verdict_known = base.1)

theorem VerdictsFrom.refl (s : nbe.Store) (base : nbe.Known × NativeVerdicts) : VerdictsFrom s s base :=
  fun _ hm => .inl ⟨hm, rfl⟩

theorem VerdictsFrom.trans {s'' s' s : nbe.Store} {base : nbe.Known × NativeVerdicts}
    (h2 : VerdictsFrom s'' s' base) (h1 : VerdictsFrom s' s base) : VerdictsFrom s'' s base := fun m hm => by
  rcases h2 m hm with ⟨hm', hk⟩ | hb
  · rcases h1 m hm' with ⟨hm0, hk'⟩ | ⟨hb0, hk'⟩
    · exact .inl ⟨hm0, hk.trans hk'⟩
    · exact .inr ⟨hb0, hk.trans hk'⟩
  · exact .inr hb

theorem VerdictsFrom.of_eq {s' s : nbe.Store} (base : nbe.Known × NativeVerdicts) (hn : s'.native = s.native)
    (hk : s'.verdict_known = s.verdict_known) : VerdictsFrom s' s base := fun _ hm => .inl ⟨by rw [← hn]; exact hm, hk⟩

/-- The store `package_store` (`parse.rs:1928-1945`) selects has the context's key, and its positive verdicts
come from the input's checking store under an equal key, or from the base verdicts under the base key. -/
theorem package_store_from {inp rest : parse.Input} {ctx : synthetic.Context} {store : nbe.Store}
    (h : parse.Input.package_store inp ctx = ok (store, rest)) :
    store.verdict_known = ctx.known ∧ VerdictsFrom store inp.checks inp.base_verdicts := by
  classical
  unfold parse.Input.package_store at h
  obtain ⟨⟨old, fresh⟩, ht, h⟩ := bind_eq_ok h
  unfold core.mem.take at ht
  obtain ⟨_, hf, ht⟩ := bind_eq_ok ht
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ht)
  obtain ⟨selected, hs, h⟩ := bind_eq_ok h
  obtain ⟨k, hk, h⟩ := bind_eq_ok h
  unfold synthetic.Context.impl.known at hk
  obtain ⟨_, _, hk⟩ := bind_eq_ok hk
  cases Result.ok_injective hk
  obtain ⟨k', _, vs, hk', _, _, kept, cleared, hsel⟩ := Layered.Nbe.store_for_context_spec hs
  unfold synthetic.Context.impl.known at hk'
  obtain ⟨_, _, hk'⟩ := bind_eq_ok hk'
  cases Result.ok_injective hk'
  have hselk : selected.verdict_known = ctx.known := by rw [hsel]
  have hselFrom : VerdictsFrom selected inp.checks inp.base_verdicts := fun m hm => by
    by_cases eq : inp.checks.verdict_known = ctx.known
    · rw [hsel] at hm
      simp only at hm
      rw [kept eq] at hm
      exact .inl ⟨hm, hselk.trans eq.symm⟩
    · have clear := KernelModel.map_clear_spec inp.checks.native
      rw [cleared eq, WP.spec_ok] at clear
      rw [hsel] at hm
      simp only at hm
      rw [clear] at hm
      cases hm
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  rw [Layered.Nbe.verdict_known_eq] at hb
  cases Result.ok_injective hb
  split at h
  · rename_i eq
    obtain ⟨it, hit, h⟩ := bind_eq_ok h
    obtain ⟨⟨i, seeded⟩, hseed, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hiter := KernelModel.map_iter_spec inp.base_verdicts.2
    change std.collections.hash.map.HashMap.iter _ = ok it at hit
    rw [hit, WP.spec_ok] at hiter
    have hbk : ctx.known = inp.base_verdicts.1 := of_decide_eq_true eq
    obtain ⟨-, shape, hv⟩ := seed_loop (fun m => ((m, true) ∈ inp.checks.native.contents.entries ∧
        ctx.known = inp.checks.verdict_known) ∨
        ((m, true) ∈ inp.base_verdicts.2.contents.entries ∧ ctx.known = inp.base_verdicts.1)) _ _ _ _ _ hseed
      (fun n hn => (hselFrom n hn).imp (fun h => ⟨h.1, hselk.symm.trans h.2⟩) (fun h => ⟨h.1, hselk.symm.trans h.2⟩))
      (fun n hn => .inr ⟨hiter.1.subset hn, hbk⟩)
    have stored : seeded.verdict_known = ctx.known := (congrArg nbe.Store.verdict_known shape).trans hselk
    exact ⟨stored, fun m hm => by rw [stored]; exact hv m hm⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨hselk, hselFrom⟩

/-- Taking the stage checker installs the default store in the input. Base seeding
changes only the native map of the selected checker. -/
theorem package_store_fields {inp taken : parse.Input} {ctx : synthetic.Context} {store : nbe.Store}
    (h : parse.Input.package_store inp ctx = ok (store, taken)) :
    ∃ fresh selected, nbe.Store.Insts.CoreDefaultDefault.default = ok fresh ∧
      taken = { inp with checks := fresh } ∧ nbe.Store.for_context inp.checks ctx = ok selected ∧
      store = { selected with native := store.native } := by
  unfold parse.Input.package_store at h
  obtain ⟨⟨old, fresh⟩, ht, h⟩ := bind_eq_ok h
  unfold core.mem.take at ht
  obtain ⟨_, hf, ht⟩ := bind_eq_ok ht
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ht)
  obtain ⟨selected, hs, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b with
  | false =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨_, _, hf, rfl, hs, rfl⟩
  | true =>
    obtain ⟨⟨xs⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨i, seeded⟩, hseed, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨same, shape, _⟩ := seed_loop (fun _ => True) xs _ _ _ _ hseed (by simp) (by simp)
    exact ⟨_, _, hf, same, hs, shape⟩

/-- The operation slice and mutable verdict borrow at the single package recording call. -/
theorem record_package_verdicts_fields {inp out : parse.Input}
    (h : parse.Input.record_package_verdicts inp = ok out) :
    ∃ ctx u store taken ops hm back,
      parse.views.Input.context inp = ok (ctx, u) ∧
      parse.Input.package_store u (alloc.sync.Arc.deref ctx) = ok (store, taken) ∧
      parse.Input.visible_operations taken = ok ops ∧ nbe.Store.verdicts store = ok (hm, back) ∧
      native.record taken.t taken.env (alloc.sync.Arc.deref ctx) hm (alloc.vec.Vec.deref ops) =
        ok (out.t, out.checks.native) ∧
      out = { u with t := out.t, checks := back out.checks.native } := by
  unfold parse.Input.record_package_verdicts at h
  obtain ⟨⟨ctx, u⟩, hctx, h⟩ := bind_eq_ok h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨store, taken⟩, hstore, h⟩ := bind_eq_ok h
  obtain ⟨ops, hops, h⟩ := bind_eq_ok h
  simp only [nbe.Store.verdicts, bind_ok] at h
  obtain ⟨⟨t, vs⟩, hrec, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨_, _, _, shape, _⟩ := package_store_fields hstore
  exact ⟨ctx, u, store, taken, ops, _, _, hctx, hstore, hops, rfl, hrec, by rw [shape]⟩

/-- Recording runs once on the operations resolved by the captured input. Its result keeps the
context-cache update and the value fields selected for this generation. -/
theorem record_package_verdicts_frame (vf : VerifierFrame) {inp out : parse.Input} {rows}
    (hs : StoreOK inp.t.u.levels inp.t.scope) (hl : LevelArenaWF inp.t.u.levels) (hi : InstOK inp.t)
    (cached : KnownResolutions inp.env inp.context inp.context.known)
    (hc : DeclsClosed inp.t inp.env)
    (checks : HolderOK inp.t inp.env inp.checks.verdict_known inp.checks.native)
    (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (h : parse.Input.record_package_verdicts inp = ok out) :
    ∃ ctx u store taken ops,
      parse.views.Input.context inp = ok (ctx, u) ∧ parse.Input.package_store u ctx = ok (store, taken) ∧
      parse.Input.visible_operations taken = ok ops ∧
      native.record taken.t taken.env ctx store.native (alloc.vec.Vec.deref ops) = ok (out.t, out.checks.native) ∧
      out = { u with t := out.t, checks := { store with native := out.checks.native } } ∧
      (EnvOK inp.t inp.env ctx rows → StoreOK out.t.u.levels out.t.scope ∧ LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧
      EnvOK out.t inp.env ctx rows ∧ arenaCell out.t.scope.nodes = arenaCell inp.t.scope.nodes ∧
      arenaCell out.t.u.levels = arenaCell inp.t.u.levels ∧ VerdictsOK out.t inp.env ctx out.checks.native ∧
      HolderOK out.t inp.env out.checks.verdict_known out.checks.native ∧
      arenaVals out.t.scope.«meta» = arenaVals inp.t.scope.«meta» ∧ PackingKeep inp.t out.t) := by
  unfold parse.Input.record_package_verdicts at h
  obtain ⟨⟨ctx, u⟩, hctx, h⟩ := bind_eq_ok h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨⟨store, taken⟩, hstore, h⟩ := bind_eq_ok h
  obtain ⟨ops, hops, h⟩ := bind_eq_ok h
  simp only [nbe.Store.verdicts, bind_ok] at h
  obtain ⟨⟨t, vs⟩, hrec, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨ushape, _, res, _⟩ := input_context_fields cached hctx
  have ut : u.t = inp.t := by rw [ushape]
  have ue : u.env = inp.env := by rw [ushape]
  have uc : u.checks = inp.checks := by rw [ushape]
  have ub : u.base_verdicts = inp.base_verdicts := by rw [ushape]
  obtain ⟨_, _, _, shape, hsel, _, key, valid, _⟩ :=
    package_store_frame res (by simpa only [ut, ue, uc] using checks) (by simpa only [ut, ue, ub] using base) hstore
  refine ⟨ctx, u, store, taken, ops, hctx, hstore, hops, hrec, by rw [shape], ?_⟩
  intro envAt
  have ht : taken.t = inp.t := (congrArg parse.Input.t shape).trans ut
  have he : taken.env = inp.env := (congrArg parse.Input.env shape).trans ue
  rw [ht, he] at hrec
  rw [ut, ue] at valid
  rw [ue] at res
  obtain ⟨_, _, _, hk, _⟩ := Layered.Nbe.store_for_context_spec hsel
  have dead : ctx.live = false := by
    cases hb : ctx.live <;> simp [synthetic.Context.impl.known, hb] at hk ⊢
  have known : nbe.Known.new inp.env ctx = ok ctx.known := by simp [nbe.Known.new, synthetic.known, dead]
  obtain ⟨hs', hl', hi', he', hn, hlev, hv, hm, pk⟩ :=
    record_frame_verdicts vf hs hl hi envAt known res hc valid hrec
  exact ⟨hs', hl', hi', he', hn, hlev, hv, key ▸ hv.holder res, hm, pk⟩

/-- The block header captures its context and records receipts before either recursor path
checks closedness and literal support. -/
theorem check_block_recorded {inp out : parse.Input} {inds ctors header recs rows}
    (vf : VerifierFrame) (hs : StoreOK inp.t.u.levels inp.t.scope) (hl : LevelArenaWF inp.t.u.levels)
    (hi : InstOK inp.t) (live : EnvOK inp.t inp.env synthetic.Context.LIVE rows)
    (cached : CachedContextOK inp) (closed : DeclsClosed inp.t inp.env)
    (unpacked : inp.env.name_map.flat = none) (route : SpellingRouteTotal inp)
    (checks : HolderOK inp.t inp.env inp.checks.verdict_known inp.checks.native)
    (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (h : inductive.check_block inp inds ctors header recs = ok (.Ok (), out)) :
    ∃ recorded ctx u store taken ops afterLiterals,
      parse.Input.record_package_verdicts inp = ok recorded ∧
      parse.views.Input.context inp = ok (ctx, u) ∧ parse.Input.package_store u ctx = ok (store, taken) ∧
      parse.Input.visible_operations taken = ok ops ∧
      native.record taken.t taken.env ctx store.native (alloc.vec.Vec.deref ops) =
        ok (recorded.t, recorded.checks.native) ∧
      recorded = { u with t := recorded.t, checks := { store with native := recorded.checks.native } } ∧
      inp.generations.val ≤ recorded.generations.val ∧ CachedContextOK recorded ∧
      (recorded.context = inp.context ∨ inp.generations.val < recorded.context.generation.val) ∧
      StoreOK recorded.t.u.levels recorded.t.scope ∧ LevelArenaWF recorded.t.u.levels ∧ InstOK recorded.t ∧
      EnvOK recorded.t inp.env ctx rows ∧ arenaCell recorded.t.scope.nodes = arenaCell inp.t.scope.nodes ∧
      arenaCell recorded.t.u.levels = arenaCell inp.t.u.levels ∧ VerdictsOK recorded.t inp.env ctx recorded.checks.native ∧
      HolderOK recorded.t inp.env recorded.checks.verdict_known recorded.checks.native ∧
      inductive.check_block_closed recorded (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) recs = ok (.Ok ()) ∧
      inductive.check_block_literals recorded (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) recs =
        ok (.Ok (), afterLiterals) := by
  unfold inductive.check_block at h
  obtain ⟨recorded, hr, h⟩ := bind_eq_ok h
  obtain ⟨ctx, u, store, taken, ops, capture, select, operations, record, shape, continuation⟩ :=
    record_package_verdicts_frame vf hs hl hi cached.1 closed checks base hr
  obtain ⟨_, same, _, generations, choice⟩ := input_context_fields cached.1 capture
  obtain ⟨_, _, clean⟩ := input_context_cached cached capture
  obtain ⟨hs', hl', hi', he', hn, hlev, hv, holder, -⟩ := continuation
    (input_context_envOK live cached unpacked route capture)
  obtain ⟨r, checked, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
    obtain ⟨⟨r, next⟩, literals, h⟩ := bind_eq_ok h
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok _ =>
      exact ⟨recorded, ctx, u, store, taken, ops, next, hr, capture, select, operations, record, shape,
        by rw [shape]; exact generations, by rw [shape]; exact clean, by rw [shape, ← same]; exact choice,
        hs', hl', hi', he', hn, hlev, hv, holder, checked, literals⟩

/-- Every live engine over the terms `t`, the environment `ev` and the known names `kn` has a ghost under
which the store `s` satisfies the store invariant in the engine's world. -/
def StoreInvAt (t : term.Terms) (ev : env.Environment) (kn : nbe.Known) (s : nbe.Store) : Prop :=
  ∀ en : nbe.Engine, en.t = t → en.env = ev → en.context = synthetic.Context.LIVE → en.known = kn →
    ∃ G, StoreInv (engineWorld en) G s ev

/-- The recorded package keeps the value store and installs a map justified in the live checker world. -/
theorem StoreInvAt.recorded {inp recorded : parse.Input} {kn : nbe.Known}
    (h : StoreInvAt inp.t inp.env kn inp.checks)
    (shape : recorded = { inp with t := recorded.t, checks := { inp.checks with native := recorded.checks.native } })
    (hn : arenaCell recorded.t.scope.nodes = arenaCell inp.t.scope.nodes)
    (hl : arenaCell recorded.t.u.levels = arenaCell inp.t.u.levels)
    (hv : VerdictsOK recorded.t inp.env synthetic.Context.LIVE recorded.checks.native) :
    StoreInvAt recorded.t inp.env kn recorded.checks := by
  intro en ht he hc hk
  let src := { en with t := inp.t }
  obtain ⟨G, hs⟩ := h src rfl he hc hk
  have hn' : arenaCell en.t.scope.nodes = arenaCell inp.t.scope.nodes := ht ▸ hn
  have hl' : arenaCell en.t.u.levels = arenaCell inp.t.u.levels := ht ▸ hl
  have hw : engineWorld en = engineWorld src := by
    have hm : ∀ n, NativeMatch en.t en.env en.context n ↔ NativeMatch inp.t en.env en.context n :=
      fun _ => ⟨NativeMatch.of_equal_cells hn'.symm hl'.symm, NativeMatch.of_equal_cells hn' hl'⟩
    classical
    let levelAt (cells : Nat → Option level_ast.Univ) (l : U32) :=
      if h : ∃ u, Layered.Nbe.LvlEval cells l u then some h.choose else none
    have sameLevels := congrArg levelAt hl'
    unfold engineWorld
    congr 1
    · funext e; exact congrFun hn' e.val
    · funext l; exact congrFun hl' l.val
    · funext n; simp only [src, hm, engineView, nbe.View.name]
  rw [← hw] at hs
  have guard : NativeOK (engineWorld en) ⟨recorded.checks, inp.env⟩ :=
    VerdictsOK.nativeOK_for (by rw [ht, he, hc]; exact hv)
  have heq := congrArg parse.Input.checks shape
  change recorded.checks = { inp.checks with native := recorded.checks.native } at heq
  rw [heq] at guard ⊢
  exact ⟨G, hs.transport (hnat := guard) (by cases hs.clearable; constructor <;> assumption)
    (fun _ _ p => p) rfl rfl (fun _ _ p => p) hs.cache.scopes hs.scopesValid hs.scopesBound hs.lastScopeValid⟩

/-- A reset starts fresh value storage and copies both fields identifying the native receipts. -/
theorem reset_keeping_verdicts_spec {before after : nbe.Store}
    (hs : nbe.Store.reset_keeping_verdicts before = ok after) :
    (∃ fresh, nbe.Store.Insts.CoreDefaultDefault.default = ok fresh ∧
      after = { fresh with native := before.native, verdict_known := before.verdict_known }) ∧
    (∀ W ev, NativeOK W ⟨after, ev⟩ → StoreInv W Ghost.init after ev) := by
  unfold nbe.Store.reset_keeping_verdicts at hs
  obtain ⟨⟨old, replacement⟩, htake, hs⟩ := bind_eq_ok hs
  unfold core.mem.take at htake
  obtain ⟨_, _, htake⟩ := bind_eq_ok htake
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htake)
  obtain ⟨fresh, hf, hs⟩ := bind_eq_ok hs
  cases Result.ok_injective hs
  refine ⟨⟨fresh, hf, rfl⟩, ?_⟩
  intro W ev hn
  have hs0 := (store_default_inv (W := W) (env := ev) hf).1
  exact hs0.transport (hnat := hn) (by cases hs0.clearable; constructor <;> assumption)
    (fun _ _ h => h) rfl rfl (fun _ _ h => h) hs0.cache.scopes hs0.scopesValid hs0.scopesBound hs0.lastScopeValid

/-- Finishing a package clears value storage while preserving the map, its key,
and the receipts for that key. -/
theorem finish_package_ok {inp inp' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.finish_package inp r = Result.ok (.Ok (), inp')) :
    r = .Ok () ∧
    inp'.t = inp.t ∧
    inp'.env = inp.env ∧
    inp'.jobs = inp.jobs ∧
    inp'.pending = inp.pending ∧
    inp'.pending_batch = inp.pending_batch ∧
    inp'.stores = inp.stores ∧
    inp'.views = inp.views ∧
    inp'.transaction = inp.transaction ∧
    inp'.transaction_failed = inp.transaction_failed ∧
    inp'.context = inp.context ∧
    inp'.generations = inp.generations ∧ inp'.context_reset = inp.context_reset ∧
    inp'.checks.native = inp.checks.native ∧ inp'.checks.verdict_known = inp.checks.verdict_known ∧
    (∀ W' ev', NativeOK W' ⟨inp'.checks, ev'⟩ → StoreInv W' Ghost.init inp'.checks ev') ∧
    (HolderOK inp.t inp.env inp.checks.verdict_known inp.checks.native →
      HolderOK inp'.t inp'.env inp'.checks.verdict_known inp'.checks.native) := by
  unfold parse.Input.finish_package at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases r with
  | Err e =>
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    cases hinj.1
  | Ok u =>
    cases u
    obtain ⟨i, _, h⟩ := bind_eq_ok h
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨_, rfl⟩ := hinj
    obtain ⟨⟨fresh, hf, rfl⟩, guarded⟩ := reset_keeping_verdicts_spec hs
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, guarded, id⟩

#print axioms record_package_verdicts_frame
#print axioms finish_package_ok

end Layered.Check
