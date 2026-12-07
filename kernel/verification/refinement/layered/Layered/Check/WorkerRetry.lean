import Layered.Check.FlushFrames
import Layered.Check.NativeVerdicts
import Layered.Check.GenerateStages
import Layered.Check.Transaction
import Layered.Check.ValidateAllDeps
import Layered.Check.QuoteInv
import Layered.Check.HolderTransport

/-! # The verdict-map writeback between two worker attempts -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

private theorem EnvOK.closed_root {t ev ctx rows m d root} (env : EnvOK t ev ctx rows)
    (row : lookupDeclInMap ev.decls m = Result.ok (some d)) (member : root ∈ declRoots d) : TermClosed t root := by
  have indexed := Result.ok_injective ((env.table.map m).symm.trans row)
  rcases List.mem_cons.mp member with rfl | body
  · exact env.tyClosed m d indexed
  · cases kind : d.kind <;> simp only [kind] at body
    case Definition v hints =>
      obtain rfl := List.mem_singleton.mp body
      exact env.valueClosed m d _ hints indexed kind
    case Recursor np ni nm nmin rules k ind =>
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp body
      exact env.rhsClosed m d np ni nm nmin rules k ind r indexed kind hr
    all_goals contradiction

private theorem NodeBelow.back {a b : verified_arena.Arena expr_ast.Node} {root e : U32}
    (growth : ArenaExtends a b) {raw} (decoded : RawTermDenotes (arenaCell a) root raw)
    (below : NodeBelow (arenaCell b) root e) :
    NodeBelow (arenaCell a) root e ∧ ∃ x, arenaCell a e.val = some x := by
  suffices NodeBelow (arenaCell a) root e ∧ ∃ r, RawTermDenotes (arenaCell a) e r by
    obtain ⟨path, _, denotes⟩ := this
    exact ⟨path, rawTermDenotes_cell denotes⟩
  induction below with
  | root => exact ⟨.root, _, decoded⟩
  | child _ cell child ih =>
    obtain ⟨path, _, parent⟩ := ih
    obtain ⟨x, old⟩ := rawTermDenotes_cell parent
    have eq := Option.some.inj ((growth _ _ old).symm.trans cell)
    subst x
    exact ⟨.child path old child, decode_child parent old child⟩

/-- Diagnostic readback can append nodes between attempts. Every declaration root already
decodes before the append, so the appended nodes introduce no new literal or constant dependency. -/
theorem DeclsClosed.grow {t t' ev ctx rows} (closed : DeclsClosed t ev) (env : EnvOK t ev ctx rows)
    (growth : ArenaExtends t.scope.nodes t'.scope.nodes) : DeclsClosed t' ev where
  partialShape := closed.partialShape
  blockMeta := closed.blockMeta
  consts := by
    intro m d row root member n h
    obtain ⟨_, denotes, _⟩ := env.closed_root row member
    exact closed.consts m d row root member n (constReach_back growth h denotes)
  nat := by
    intro m d row root member e k below cell
    obtain ⟨_, denotes, _⟩ := env.closed_root row member
    obtain ⟨path, x, old⟩ := below.back growth denotes
    exact closed.nat m d row root member e k path (old.trans ((growth _ _ old).symm.trans cell))
  str := by
    intro m d row root member e x below cell
    obtain ⟨_, denotes, _⟩ := env.closed_root row member
    obtain ⟨path, _, old⟩ := below.back growth denotes
    exact closed.str m d row root member e x path (old.trans ((growth _ _ old).symm.trans cell))

/-- The state handed to authorization after diagnostic readback carries the actual
verdicts and the value invariant of the same ghost that witnesses empty locals. -/
theorem worker_readback_store {rows G Δ G'} {en out : nbe.Engine}
    (outer : OuterOK rows en) (post : QuotePost rows G Δ en out G') (empty : out.locals.val = [])
    (closed : DeclsClosed en.t en.env) (holder : HolderOK en.t en.env en.s.verdict_known en.s.native) :
    DeclsClosed out.t out.env ∧ HolderOK out.t out.env out.s.verdict_known out.s.native ∧
    StoreInv (engineWorld out) G' out.s out.env ∧ ∀ lid, G'.locals out.s.context.val lid = none := by
  refine ⟨?_, ?_, post.inv.toStoreInv, ?_⟩
  · rw [post.env]
    exact closed.grow outer.env post.xN
  · rw [post.env, post.verdictKnown, post.native]
    exact holder.grow post.xN post.xL (.refl _) (.refl _) (fun _ d hd => ⟨d, hd, RowKept.refl d⟩)
  · intro lid
    rw [post.inv.frame.context]
    cases h : G'.locals Δ.context lid with
    | none => rfl
    | some l =>
      obtain ⟨_, lookup, _⟩ := post.inv.extra.openLocals _ _ h
      rw [empty] at lookup
      cases lookup

/-- Authorization resumes the worker at the same readable cells. The map returned by
the verifier is installed on the actual saved store, preserving the ghost for its locals. -/
theorem worker_retry_writeback (vf : VerifierFrame)
    {t out : term.Terms} {ev ctx rows} {s : nbe.Store} {op verdict vs back updated} {G : Ghost}
    (hs : StoreOK t.u.levels t.scope) (hl : LevelArenaWF t.u.levels) (hi : InstOK t)
    (envOK : EnvOK t ev ctx rows) (dead : ctx.live = false)
    (known : nbe.Known.new ev ctx = Result.ok ctx.known)
    (resolutions : KnownResolutions ev ctx ctx.known) (closed : DeclsClosed t ev)
    (receipts : VerdictsOK t ev ctx s.native) (key : s.verdict_known = ctx.known)
    (store : StoreInv (staticWorld t ev ctx ctx.known) G s ev)
    (locals : ∀ lid, G.locals s.context.val lid = none)
    (take : nbe.Store.verdicts s = Result.ok (vs, back))
    (authorize : native.authorized t ev ctx vs op = Result.ok (verdict, out, updated)) :
    let resumed := back updated
    StoreOK out.u.levels out.scope ∧ LevelArenaWF out.u.levels ∧ InstOK out ∧
    arenaVals out.scope.nodes = arenaVals t.scope.nodes ∧
    arenaVals out.scope.«meta» = arenaVals t.scope.«meta» ∧ arenaVals out.u.levels = arenaVals t.u.levels ∧
    SameFork t.scope.nodes out.scope.nodes ∧ SameFork t.scope.«meta» out.scope.«meta» ∧
    SameFork t.u.levels out.u.levels ∧ EnvOK out ev ctx rows ∧ DeclsClosed out ev ∧
    staticWorld out ev ctx ctx.known = staticWorld t ev ctx ctx.known ∧
    resumed.generation = s.generation ∧ resumed.verdict_known = ctx.known ∧
    HolderOK out ev resumed.verdict_known resumed.native ∧
    StoreInv (staticWorld out ev ctx ctx.known) G resumed ev ∧
    ∀ lid, G.locals resumed.context.val lid = none := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective take)
  obtain ⟨hs', hl', hi', nvals, mvals, lvals, nf, mf, lf, -⟩ :=
    vf _ _ _ _ _ _ _ _ _ _ hs hl hi envOK known resolutions closed receipts authorize
  have nodes := arenaCell_agree hs.terms.nodesWF hs'.terms.nodesWF nvals
  have levels := arenaCell_agree hl.mem hl'.mem lvals
  have env' : EnvOK out ev ctx rows := envOK_of_cells_eq envOK rfl rfl rfl envOK.namesWF
    rfl (fun _ => rfl) (congrFun nodes) (arenaLen_agree hl.mem hl'.mem lvals)
  have world := staticWorld_congr_env_cells (kn := ctx.known) dead envOK env' (congrFun nodes)
    (congrFun levels) (fun _ => rfl) (fun _ => rfl)
  have fresh := (authorized_verdicts vf hs hl hi envOK known resolutions closed receipts authorize).1
  refine ⟨hs', hl', hi', nvals, mvals, lvals, nf, mf, lf, env', closed.of_cells nodes,
    world, rfl, key, key ▸ fresh.holder resolutions, ?_, locals⟩
  apply store.mono_world_with_native (world ▸ WorldExtends.refl _)
  exact VerdictsOK.nativeOK_static fresh

end Layered.Check
