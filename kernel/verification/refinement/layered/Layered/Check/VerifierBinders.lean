import Layered.Check.TermsPrivExt
import Layered.Check.VerifierTermStep
import Layered.Check.SchemaCert

/-! Framing the reverse binder loop of a native verifier schema. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

def InNodes (t : term.Terms) (e : U32) : Prop := e.val < arenaLen t.scope.nodes

theorem nodes_mono {t u : term.Terms} (wf : StoreOK t.u.levels t.scope) (ext : TermsPrivExt t u)
    {e : U32} (h : InNodes t e) : InNodes u e :=
  Nat.lt_of_lt_of_le h (arenaLen_le_of_extends wf.terms.nodesWF ext.1.terms.nodesWF ext.nodesExt)

private theorem verifier_binder {v w : native.Verifier} {p dom b i : U32}
    (call : native.Verifier.pi v p dom b = ok (i, w) ∨ native.Verifier.lam v p dom b = ok (i, w))
    (base : TermsPrivExt v.en.t v.en.t) (hd : InNodes v.en.t dom) (hb : InNodes v.en.t b) :
    w = { v with en := { v.en with t := w.en.t } } ∧ TermsPrivExt v.en.t w.en.t ∧ InNodes w.en.t i ∧
      ArenaExtends v.en.t.scope.«meta» w.en.t.scope.«meta» ∧ w.en.t.u = v.en.t.u := by
  obtain ⟨d, rd⟩ := base.1.terms.decodes dom hd
  rcases call with h | h <;> simp only [native.Verifier.pi, native.Verifier.lam] at h
  all_goals
    obtain ⟨⟨body, t⟩, ab, rest⟩ := bind_eq_ok h
    obtain ⟨⟨j, t'⟩, node, rest⟩ := bind_eq_ok rest
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective rest)
    obtain ⟨ext, bound⟩ := terms_abstract_free_priv_ext base hb ab
    obtain ⟨e, re⟩ := ext.1.terms.decodes body bound
    have abMeta := terms_abstract_free_meta_ext base.1.terms.metasWF ext.1.terms.metasWF ab
  · obtain ⟨growth, bodyBound⟩ := terms_node_priv_ext (r := .pi d e) ext node ⟨d, e, rfl, rd.mono ext.nodesExt, re⟩
    exact ⟨rfl, growth, bodyBound, abMeta.trans (terms_node_meta_ext ext.1.terms.metasWF growth.1.terms.metasWF node),
      (terms_node_scope node).u.trans (abstract_free_scope ab).u⟩
  · obtain ⟨growth, bodyBound⟩ := terms_node_priv_ext (r := .lam d e) ext node ⟨d, e, rfl, rd.mono ext.nodesExt, re⟩
    exact ⟨rfl, growth, bodyBound, abMeta.trans (terms_node_meta_ext ext.1.terms.metasWF growth.1.terms.metasWF node),
      (terms_node_scope node).u.trans (abstract_free_scope ab).u⟩

theorem holds_loop_frame (ctx : Slice (U32 × U32)) :
    ∀ v pi l r i (out : native.Verifier × U32 × U32 × U32),
    native.Verifier.holds_loop ctx v pi l r i = ok out →
    TermsPrivExt v.en.t v.en.t → InNodes v.en.t pi → InNodes v.en.t l → InNodes v.en.t r →
    (∀ pair ∈ ctx.val, InNodes v.en.t pair.2) →
    out.1 = { v with en := { v.en with t := out.1.en.t } } ∧ TermsPrivExt v.en.t out.1.en.t ∧
    ArenaExtends v.en.t.scope.«meta» out.1.en.t.scope.«meta» ∧ out.1.en.t.u = v.en.t.u := by
  partial_induct native.Verifier.holds_loop
  intro rec ih v pi l r i out call base hp hl hr doms
  dsimp only at call
  split at call
  · obtain ⟨i', _, call⟩ := bind_eq_ok call
    obtain ⟨⟨p, dom⟩, index, call⟩ := bind_eq_ok call
    simp only [index, bind_ok, uncurry_apply_pair] at call
    obtain ⟨⟨pi', a⟩, buildPi, call⟩ := bind_eq_ok call
    obtain ⟨⟨l', b⟩, buildL, call⟩ := bind_eq_ok call
    obtain ⟨⟨r', c⟩, buildR, call⟩ := bind_eq_ok call
    have mem : (p, dom) ∈ ctx.val := List.mem_of_getElem? (slice_index_val index)
    have hd := doms _ mem
    obtain ⟨fa, ea, hp', ma, ua⟩ := verifier_binder (.inl buildPi) base hd hp
    obtain ⟨fb, eb, hl', mb, ub⟩ := verifier_binder (.inr buildL) (TermsPrivExt.of_base ea.1 ea.2.1 ea.2.2.1)
      (nodes_mono base.1 ea hd) (nodes_mono base.1 ea hl)
    have ab := ea.trans eb
    obtain ⟨fc, ec, hr', mc, uc⟩ := verifier_binder (.inr buildR) (TermsPrivExt.of_base eb.1 eb.2.1 eb.2.2.1)
      (nodes_mono base.1 ab hd) (nodes_mono base.1 ab hr)
    have abc := ab.trans ec
    obtain ⟨tail, ext, md, ud⟩ := ih c pi' l' r' i' out call (TermsPrivExt.of_base ec.1 ec.2.1 ec.2.2.1)
      (nodes_mono ea.1 (eb.trans ec) hp') (nodes_mono eb.1 ec hl') hr'
      (fun arg h => nodes_mono base.1 abc (doms arg h))
    exact ⟨by conv_lhs => rw [tail, fc, fb, fa], abc.trans ext, ((ma.trans mb).trans mc).trans md,
      ud.trans (uc.trans (ub.trans ua))⟩
  · cases Result.ok_injective call
    exact ⟨rfl, base, .refl _, rfl⟩

/-- Physical state shared by consecutive schemas in one verifier engine. -/
structure VerifierState (rows : U32 → Option env.Decl) (G : Ghost) (Δ : Ctx) (en : nbe.Engine) : Prop where
  inv : Inv (natFree (engineWorld en)) G Δ en
  store : StoreOK en.t.u.levels en.t.scope
  levels : LevelArenaWF en.t.u.levels
  inst : InstOK en.t
  envOK : EnvOK en.t en.env en.context rows
  known : KnownOK en.env en.context en.known
  noNodes : en.nodes.val = []
  noMeta : en.«meta».val = []
  noLocals : en.locals.val = []

/-- The checker used by the verifier starts over the recorded store, in a closed checking frame. -/
theorem verifier_state_new {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {kn hb depth en}
    {rows : U32 → Option env.Decl} (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels)
    (inst : InstOK t) (envOK : EnvOK t ev ctx rows) (known : nbe.Known.new ev ctx = ok kn)
    (resolutions : KnownResolutions ev ctx kn) (call : nbe.Engine.without_native t ev ctx hb depth = ok en) :
    ∃ G Δ, VerifierState rows G Δ en ∧ Δ.params = [] ∧ Δ.unsafe_ = false ∧ Δ.partial_ = false ∧
      Δ.depth = 0 ∧ Δ.context = 0 ∧ en.t = t ∧ en.env = ev ∧ en.context = ctx ∧ en.known = kn := by
  obtain ⟨G, Δ, inv, params, safe, total, _, _, _, zero, context, _⟩ :=
    verifier_engine_inv store levels inst envOK known resolutions call
  unfold nbe.Engine.without_native at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨start, created, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  obtain ⟨ht, he, hc, hk, nodes, metas, locals, _⟩ := engine_new_fields created
  have sameKnown := Result.ok_injective (hk.symm.trans known)
  refine ⟨G, Δ, ?_, params, safe, total, zero, context, ht, he, hc, sameKnown⟩
  exact ⟨inv, ht ▸ store, ht ▸ levels, ht ▸ inst, ht ▸ he ▸ hc ▸ envOK,
    he ▸ hc ▸ sameKnown ▸ resolutions.knownOK, nodes, metas, locals⟩

theorem VerifierState.empty_table {rows G Δ en} (state : VerifierState rows G Δ en) :
    ∀ lid, G.locals Δ.context lid = none := by
  intro lid
  cases h : G.locals Δ.context lid with
  | none => rfl
  | some l =>
    obtain ⟨_, found, _⟩ := state.inv.extra.openLocals lid l h
    rw [state.noLocals] at found
    cases found

/-- A returning schema keeps the verifier ready for the next one and yields its certificate in the returned world. -/
theorem holds_verifier_state {v out : native.Verifier} {ctx : Slice (U32 × U32)} {ty lhs rhs : U32}
    {rows G Δ} (state : VerifierState rows G Δ v.en)
    (ht : ty.val < arenaLen v.en.t.scope.nodes) (hl : lhs.val < arenaLen v.en.t.scope.nodes)
    (hr : rhs.val < arenaLen v.en.t.scope.nodes)
    (domains : ∀ pair ∈ ctx.val, pair.2.val < arenaLen v.en.t.scope.nodes)
    (call : native.Verifier.holds v ctx ty lhs rhs = ok (some (), out)) :
    ∃ built pi l r G', native.Verifier.holds_loop ctx v ty lhs rhs (Slice.len ctx) = ok (built, pi, l, r) ∧
      out.en.t = built.en.t ∧ TermsPrivExt v.en.t out.en.t ∧
      ArenaExtends v.en.t.scope.«meta» out.en.t.scope.«meta» ∧ out.en.t.u = v.en.t.u ∧ VerifierState rows G' Δ out.en ∧
      WorldExtends (natFree (engineWorld v.en)) (natFree (engineWorld out.en)) ∧
      SchemaCert (natFree (engineWorld out.en)) G'.locals Δ pi l r := by
  obtain ⟨built, pi, l, r, wrap, checks⟩ := holds_certificate call
  obtain ⟨same, ext, metaGrowth, sameU⟩ := holds_loop_frame ctx v ty lhs rhs _ (built, pi, l, r) wrap
    (TermsPrivExt.of_base state.store state.levels state.inst) ht hl hr domains
  change built = { v with en := { v.en with t := built.en.t } } at same
  have enEq : built.en = { v.en with t := built.en.t } := congrArg native.Verifier.en same
  have nodes : NodeOverlayOK v.en := fun k x h => by simp [state.noNodes] at h
  have metas : MetaOverlayOK v.en := fun k x h => by simp [state.noMeta] at h
  obtain ⟨inv, grow⟩ := verifier_term_step state.inv state.store state.levels state.envOK state.known
    nodes metas ext.1 ext.2.1 ext.nodesExt ext.levelsExt (fun k x h => by simp [state.noMeta] at h)
  rw [← enEq] at inv grow
  obtain ⟨G', post, cert⟩ := checks _ _ _ inv
  have worldEq := engineWorld_congr post.sameT post.sameEnv post.sameSynContext post.sameKnown
  have env' : EnvOK built.en.t built.en.env built.en.context rows := by
    conv in built.en.env => rw [enEq]
    conv in built.en.context => rw [enEq]
    exact state.envOK.grow ext.nodesExt state.levels.mem ext.2.1.mem ext.levelsExt
  refine ⟨built, pi, l, r, G', wrap, post.sameT, post.sameT.symm ▸ ext, post.sameT.symm ▸ metaGrowth, by rw [post.sameT]; exact sameU, ?_, worldEq.symm ▸ grow,
    worldEq.symm ▸ cert⟩
  exact {
    inv := worldEq.symm ▸ post.inv
    store := post.sameT.symm ▸ ext.1
    levels := post.sameT.symm ▸ ext.2.1
    inst := post.sameT.symm ▸ ext.2.2.1
    envOK := post.sameT.symm ▸ post.sameEnv.symm ▸ post.sameSynContext.symm ▸ env'
    known := by rw [post.sameEnv, post.sameSynContext, post.sameKnown, enEq]; exact state.known
    noNodes := by rw [post.sameNodes, enEq]; exact state.noNodes
    noMeta := by rw [post.sameMeta, enEq]; exact state.noMeta
    noLocals := by rw [post.sameLocalsVec, enEq]; exact state.noLocals }

end Layered.Check
