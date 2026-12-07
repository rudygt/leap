import Layered.Check.FlushFrames
import Layered.Check.InputBuilders
import Layered.Check.RecordedStore

/-! Transporting pooled stores and their readers across term, name and declaration growth. -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (arenaCell arenaLen)
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

private theorem lvlEval_det {src : Nat → Option level_ast.Univ} {l : U32} {u₁ u₂ : Lvl}
    (h₁ : LvlEval src l u₁) (h₂ : LvlEval src l u₂) : u₁ = u₂ := by
  induction h₁ generalizing u₂ with
  | zero hc => cases h₂ with
    | zero _ => rfl
    | param hc2 | succ hc2 _ | max hc2 _ _ | imax hc2 _ _ => rw [hc] at hc2; cases hc2
  | param hc => cases h₂ with
    | param hc2 => rw [hc] at hc2; cases hc2; rfl
    | zero hc2 | succ hc2 _ | max hc2 _ _ | imax hc2 _ _ => rw [hc] at hc2; cases hc2
  | succ hc _ ih => cases h₂ with
    | succ hc2 h2' => rw [hc] at hc2; cases hc2; rw [ih h2']
    | zero hc2 | param hc2 | max hc2 _ _ | imax hc2 _ _ => rw [hc] at hc2; cases hc2
  | max hc _ _ iha ihb => cases h₂ with
    | max hc2 ha2 hb2 => rw [hc] at hc2; cases hc2; rw [iha ha2, ihb hb2]
    | zero hc2 | param hc2 | succ hc2 _ | imax hc2 _ _ => rw [hc] at hc2; cases hc2
  | imax hc _ _ iha ihb => cases h₂ with
    | imax hc2 ha2 hb2 => rw [hc] at hc2; cases hc2; rw [iha ha2, ihb hb2]
    | zero hc2 | param hc2 | succ hc2 _ | max hc2 _ _ => rw [hc] at hc2; cases hc2

private theorem worldExtends_staticWorld_dead
    {t₀ t₁ : term.Terms} {ev₀ ev₁ : env.Environment} {ctx : synthetic.Context}
    {rows₀ rows₁ : U32 → Option env.Decl}
    (hE₀ : EnvOK t₀ ev₀ ctx rows₀) (hE₁ : EnvOK t₁ ev₁ ctx rows₁)
    (hxN : ArenaExtends t₀.scope.nodes t₁.scope.nodes)
    (hxL : ArenaExtends t₀.u.levels t₁.u.levels)
    (hxNm : ArenaExtends ev₀.names ev₁.names)
    (hSub : ∀ n d, rows₀ n = some d → rows₁ n = some d)
    (hAuthMono : ∀ n, NativeMatch t₀ ev₀ ctx n →
      NativeMatch t₁ ev₁ ctx n) :
    WorldExtends (staticWorld t₀ ev₀ ctx ctx.known) (staticWorld t₁ ev₁ ctx ctx.known) := by
  have hLvlEvalMono : ∀ l u, LvlEval (arenaCell t₀.u.levels) l u → LvlEval (arenaCell t₁.u.levels) l u := by
    intro l u hl
    induction hl with
    | zero hc => exact .zero (hxL _ _ hc)
    | param hc => exact .param (hxL _ _ hc)
    | succ hc _ ih => exact .succ (hxL _ _ hc) ih
    | max hc _ _ iha ihb => exact .max (hxL _ _ hc) iha ihb
    | imax hc _ _ iha ihb => exact .imax (hxL _ _ hc) iha ihb
  have hIdxMono : ∀ (n : U32) (s : Str),
      (do
        let a ← env.Environment.impl.names ev₀
        let i ← lift (UScalar.cast .Usize n)
        let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
        Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s →
      (do
        let a ← env.Environment.impl.names ev₁
        let i ← lift (UScalar.cast .Usize n)
        let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
        Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s := by
    intro n s h0
    simp only [env.Environment.impl.names, lift, bind_ok] at h0 ⊢
    obtain ⟨a1, ha1, h0⟩ := bind_eq_ok h0
    cases Result.ok_injective h0
    unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get at ha1 ⊢
    have hg0 : verified_arena.Arena.try_get ev₀.names (UScalar.cast .Usize n) =
        Result.ok (arenaCell ev₀.names (UScalar.cast .Usize n).val) := by
      rw [arena_try_get_eq_append _ hE₀.namesWF, arenaCell_eq_append hE₀.namesWF]
    have hg1 : verified_arena.Arena.try_get ev₁.names (UScalar.cast .Usize n) =
        Result.ok (arenaCell ev₁.names (UScalar.cast .Usize n).val) := by
      rw [arena_try_get_eq_append _ hE₁.namesWF, arenaCell_eq_append hE₁.namesWF]
    unfold verified_arena.Arena.try_get at hg0 hg1
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at hg0 hg1 ha1 ⊢
    rw [hg0] at ha1
    rw [hg1]
    simp only [bind_ok, core.option.Option.expect, ofOption] at ha1 ⊢
    cases hc : arenaCell ev₀.names (UScalar.cast .Usize n).val with
    | none => rw [hc] at ha1; simp at ha1
    | some v =>
      rw [hc] at ha1
      have hveq : v = a1 := Result.ok_injective ha1
      subst hveq
      rw [hxNm _ _ hc]
      simp only [bind_ok]
  have hDeclSide : ∀ (ev : env.Environment) (rs : U32 → Option env.Decl), EnvRows ev rs →
      ∀ n d,
        (do
          let r ← env.Environment.get ev n
          match r with
          | core.result.Result.Ok val => Result.ok (core.result.Result.Ok (E := nbe.Failure) val)
          | core.result.Result.Err e => do
            let e1 ← nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.«from» e
            Result.ok (core.result.Result.Err (T := env.Decl) e1)) = Result.ok (.Ok d) ↔
        rs n = some d := by
    intro ev rs hr n d
    constructor
    · intro h
      obtain ⟨r, hget, h⟩ := bind_eq_ok h
      cases r with
      | Ok v =>
        have hv := core.result.Result.Ok.inj (Result.ok_injective h)
        subst hv; exact (env_get_rows hr n v).mp hget
      | Err _ =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h
    · intro hrn; rw [(env_get_rows hr n d).mpr hrn, bind_ok]
  refine ⟨fun e nd hnd => hxN e.val nd hnd, fun l v hv => hxL l.val v hv, ?_, ?_, rfl, ?_, ?_⟩
  · intro l u hl
    dsimp only [staticWorld] at hl ⊢
    split at hl
    · rename_i hex0
      split
      · rename_i hex1
        cases Option.some.inj hl
        exact congrArg some (lvlEval_det hex1.choose_spec (hLvlEvalMono l _ hex0.choose_spec))
      · rename_i hneg
        exact (hneg ⟨hex0.choose, hLvlEvalMono l _ hex0.choose_spec⟩).elim
    · cases hl
  · intro n d hd
    dsimp only [staticWorld] at hd ⊢
    split at hd
    · rename_i hex0
      have hr0 : rows₀ n = some hex0.choose := (hDeclSide ev₀ rows₀ hE₀.table n _).mp hex0.choose_spec
      have hr1 : rows₁ n = some hex0.choose := hSub n _ hr0
      split
      · rename_i hex1
        have hchEq : hex1.choose = hex0.choose := by
          have h1 := (hDeclSide ev₁ rows₁ hE₁.table n _).mp hex1.choose_spec
          rw [hr1] at h1; exact (Option.some.inj h1).symm
        rw [hchEq]; exact hd
      · rename_i hneg
        exact (hneg ⟨hex0.choose, (hDeclSide ev₁ rows₁ hE₁.table n _).mpr hr1⟩).elim
    · cases hd
  · intro n op hop
    dsimp only [staticWorld] at hop ⊢
    split at hop
    · rename_i hex0
      obtain ⟨s, hs, hno⟩ := hex0.choose_spec
      split
      · rename_i hex1
        obtain ⟨s1, hs1, hno1⟩ := hex1.choose_spec
        have hsEq : s1 = s := Result.ok_injective (hs1.symm.trans (hIdxMono n s hs))
        subst hsEq
        have hopEq : hex1.choose = hex0.choose := Option.some.inj (Result.ok_injective (hno1.symm.trans hno))
        rw [hopEq]; exact hop
      · rename_i hneg
        exact (hneg ⟨hex0.choose, s, hIdxMono n s hs, hno⟩).elim
    · cases hop
  · intro n ⟨⟨op, s, hs, hno⟩, hauth⟩
    exact ⟨⟨op, s, hIdxMono n s hs, hno⟩, hAuthMono n hauth⟩

/-- The native operation of a slot reads its name cell: two environments with the same cell there agree on it. -/
theorem staticWorld_natOp_of_cell {t0 t1 : term.Terms} {ev0 ev1 : env.Environment} {ctx0 ctx1 : synthetic.Context}
    {kn0 kn1 : nbe.Known} {n : U32} (hwf0 : InMemoryArenaWF ev0.names) (hwf1 : InMemoryArenaWF ev1.names)
    (hcn : arenaCell ev1.names n.val = arenaCell ev0.names n.val) :
    (staticWorld t1 ev1 ctx1 kn1).natOp n = (staticWorld t0 ev0 ctx0 kn0).natOp n := by
  have hIdxN : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev1.names (UScalar.cast .Usize n) =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev0.names (UScalar.cast .Usize n) := by
    unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
    have h1 : verified_arena.Arena.try_get ev1.names (UScalar.cast .Usize n) =
        Result.ok (arenaCell ev1.names (UScalar.cast .Usize n).val) := by
      rw [arena_try_get_eq_append _ hwf1, arenaCell_eq_append hwf1]
    have h2 : verified_arena.Arena.try_get ev0.names (UScalar.cast .Usize n) =
        Result.ok (arenaCell ev0.names (UScalar.cast .Usize n).val) := by
      rw [arena_try_get_eq_append _ hwf0, arenaCell_eq_append hwf0]
    unfold verified_arena.Arena.try_get at h1 h2
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h1 h2 ⊢
    rw [h1, h2, cast_u32_usize_val, hcn]
  unfold staticWorld; dsimp only
  have hNatEq :
      (∃ op s,
        (do
          let a ← env.Environment.impl.names ev1
          let i ← lift (UScalar.cast .Usize n)
          let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
          Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s ∧
        native.Op.of s = Result.ok (some op)) ↔
      (∃ op s,
        (do
          let a ← env.Environment.impl.names ev0
          let i ← lift (UScalar.cast .Usize n)
          let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
          Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s ∧
        native.Op.of s = Result.ok (some op)) := by
    constructor <;> rintro ⟨op, s, hs, hnat⟩ <;> refine ⟨op, s, ?_, hnat⟩ <;>
      (obtain ⟨a, ha, hs⟩ := bind_eq_ok hs; cases Result.ok_injective ha
       obtain ⟨i, hi, hs⟩ := bind_eq_ok hs; cases Result.ok_injective hi
       obtain ⟨a1, ha1, hs⟩ := bind_eq_ok hs)
    · rw [hIdxN] at ha1; rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha1, bind_ok]; exact hs
    · rw [← hIdxN] at ha1; rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha1, bind_ok]; exact hs
  split
  · rename_i h1
    split
    · rename_i h2
      obtain ⟨s1, hs1, hn1⟩ := h1.choose_spec
      obtain ⟨s2, hs2, hn2⟩ := h2.choose_spec
      obtain ⟨_, ha, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective ha
      obtain ⟨_, hi, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective hi
      obtain ⟨_, ha1, hs1⟩ := bind_eq_ok hs1
      obtain ⟨_, ha', hs2⟩ := bind_eq_ok hs2; cases Result.ok_injective ha'
      obtain ⟨_, hi', hs2⟩ := bind_eq_ok hs2; cases Result.ok_injective hi'
      obtain ⟨_, ha1', hs2⟩ := bind_eq_ok hs2
      rw [hIdxN] at ha1; rw [ha1] at ha1'; cases Result.ok_injective ha1'
      rw [hs1] at hs2; cases Result.ok_injective hs2
      rw [hn1] at hn2; rw [Option.some.inj (Result.ok_injective hn2)]
    · rename_i h2; exact (h2 (hNatEq.mp h1)).elim
  · rename_i h1
    split
    · rename_i h2; exact (h1 (hNatEq.mpr h2)).elim
    · rfl

/-- A pooled or returned store eligible before a call that grows the terms, the names and the rows, and moves the cached
context and the queued jobs only to a fresh generation or to readers that were eligible before, is eligible after it. A
batch in flight afterwards was in flight before, read at its own environment, so its jobs move with the terms alone;
that move needs the level arenas well formed on both sides. -/
theorem StorePoolEntryOK.extend
    {inp inp' : parse.Input} {rows rows' : U32 → Option env.Decl} {s : nbe.Store}
    (hE : EnvOK inp.t inp.env inp.context rows)
    (hE' : EnvOK inp'.t inp'.env inp'.context rows')
    (hxN : ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes)
    (hxL : ArenaExtends inp.t.u.levels inp'.t.u.levels)
    (hxNm : ArenaExtends inp.env.names inp'.env.names)
    (hxK : ArenaExtends inp.env.name_keys inp'.env.name_keys)
    (hSub : ∀ n d, rows n = some d → rows' n = some d)
    (hGenLe : inp.generations.val ≤ inp'.generations.val)
    (hCtxStep : (inp'.context = inp.context ∧ (inp'.context_reset = false → inp.context_reset = false)) ∨
      inp.generations.val < inp'.context.generation.val)
    (hJobsStep : ∀ j ∈ inp'.jobs.val, j ∈ inp.jobs.val ∨
      (j.context = inp'.context ∧ (inp'.context = inp.context → inp.context_reset = false)))
    (hPb : ∀ pb, inp'.pending_batch = some pb →
      inp.pending_batch = some pb ∧ InMemoryArenaWF inp.t.u.levels ∧ InMemoryArenaWF inp'.t.u.levels)
    (hStoreAuth : s.generation ≠ none →
      ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
      EnvOK inp.t inp.env ctx rows → ∀ n, NativeMatch inp.t inp.env ctx n →
        NativeMatch inp'.t inp'.env ctx n)
    (entry : StorePoolEntryOK inp rows s) : StorePoolEntryOK inp' rows' s := by
  rcases entry with ⟨hgen, hhold0, hvals⟩ | ⟨tag, hsgen, hdead, hle, hhold, hnamed, hreaders⟩
  · exact Or.inl ⟨hgen, HolderOK.grow hhold0 hxN hxL (IndexExtends.of_extends hxK) (IndexExtends.of_extends hxNm)
      (rowsKept_of_rows hE.table hE'.table hSub), hvals⟩
  have hlen : arenaLen inp.env.names ≤ arenaLen inp'.env.names :=
    arenaLen_le_of_extends hE.namesWF hE'.namesWF hxNm
  -- An eligible reader of the old input carries over to the new environment in the same context.
  have transport : ∀ ctx, PoolEligible inp inp.env ctx → tag.generation = ctx.generation →
      tag = ctx ∧ ∃ (jobRows : U32 → Option env.Decl) (G : Ghost),
        (inp'.env = inp'.env → jobRows = rows') ∧ KnownOK inp'.env ctx ctx.known ∧
        EnvOK inp'.t inp'.env ctx jobRows ∧ StoreInv (staticWorld inp'.t inp'.env ctx ctx.known) G s inp'.env ∧
        (∀ lid, G.locals s.context.val lid = none) := by
    intro ctx elig same
    obtain ⟨heq, jobRows, G, hrows, hckn, hcE, hcinv, hcloc⟩ := hreaders inp.env ctx elig same
    have hjr : jobRows = rows := hrows rfl
    subst hjr heq
    have hckn' : KnownOK inp'.env tag tag.known := by
      intro slot text hsm
      have h0 := hckn slot text hsm
      unfold synthetic.resolve at h0 ⊢
      simp only [hdead, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
      exact h0
    have hcE' : EnvOK inp'.t inp'.env tag rows' :=
      envOK_change_ctx hE' (fun text n hrt hres => by
        have hres0 : synthetic.resolve inp.env tag text = Result.ok (some n) := by
          unfold synthetic.resolve at hres ⊢
          simp only [hdead, Bool.false_eq_true, ↓reduceIte] at hres ⊢
          exact hres
        exact hxNm n.val text (hcE.reservedNamed text n hrt hres0))
    have hWE := worldExtends_staticWorld_dead hcE hcE' hxN hxL hxNm hSub
      (hStoreAuth (by rw [hsgen]; simp) tag hdead hsgen hcE)
    have hcinv' : StoreInv (staticWorld inp'.t inp'.env tag tag.known) G s inp'.env :=
      storeInv_of_rows_extend (hcinv.mono_world hWE (fun n op hn hnew => by
        obtain ⟨x, hx⟩ := arenaCell_of_lt hcE.namesWF (hnamed n hn)
        exact (staticWorld_natOp_of_cell hcE.namesWF hcE'.namesWF ((hxNm _ _ hx).trans hx.symm)).symm.trans hnew))
        hcE hcE' hSub
    exact ⟨rfl, rows', G, fun _ => rfl, hckn', hcE', hcinv', hcloc⟩
  have stale : ∀ ctx : synthetic.Context, ctx.generation = inp'.context.generation → tag.generation = ctx.generation →
      inp.generations.val < inp'.context.generation.val → False := by
    intro ctx h1 h2 hlt
    have : tag.generation.val = inp'.context.generation.val := by rw [h2, h1]
    omega
  refine Or.inr ⟨tag, hsgen, hdead, Nat.le_trans hle hGenLe,
    HolderOK.grow hhold hxN hxL (IndexExtends.of_extends hxK) (IndexExtends.of_extends hxNm)
      (rowsKept_of_rows hE.table hE'.table hSub),
    fun n hn => Nat.lt_of_lt_of_le (hnamed n hn) hlen, ?_⟩
  intro reader ctx elig same
  cases elig with
  | captured hr =>
    rcases hCtxStep with ⟨hc, hreset⟩ | hlt
    · rw [hc] at same ⊢
      exact transport inp.context (.captured (hreset hr)) same
    · exact (stale inp'.context rfl same hlt).elim
  | @queued job hj =>
    rcases hJobsStep job hj with hold | ⟨hc, hnot⟩
    · exact transport job.context (.queued hold) same
    · rcases hCtxStep with ⟨hcc, _⟩ | hlt
      · rw [hc, hcc] at same ⊢
        exact transport inp.context (.captured (hnot hcc)) same
      · exact (stale job.context (by rw [hc]) same hlt).elim
  | @batch pb job hpb hj =>
    obtain ⟨hpb0, hlw, hlw'⟩ := hPb _ hpb
    obtain ⟨tagEq, jr, G, hrows, known, env, inv, empty⟩ := hreaders _ _ (.batch hpb0 hj) same
    have dead' : job.context.live = false := tagEq ▸ hdead
    have env' := env.grow hxN hlw hlw' hxL
    have hX := staticWorld_extends_grow (kn := job.context.known) dead' env env' hxN hxL (ArenaExtends.refl _)
      (ArenaExtends.refl _) (fun _ _ h => h)
    refine ⟨tagEq, jr, G, fun same' => ?_, known, env', inv.mono_world hX fun n op _ hop => ?_, empty⟩
    · funext n
      exact Result.ok_injective ((env.table.map n).symm.trans (same' ▸ hE'.table.map n))
    · exact (staticWorld_natOp_of_cell (t0 := inp.t) (t1 := inp'.t) (ctx0 := job.context) (ctx1 := job.context)
        (kn0 := job.context.known) (kn1 := job.context.known) env.namesWF env.namesWF rfl).symm.trans hop


theorem storePool_extend_rows
    {inp inp' : parse.Input} {rows rows' : U32 → Option env.Decl}
    (hE : EnvOK inp.t inp.env inp.context rows)
    (hE' : EnvOK inp'.t inp'.env inp'.context rows')
    (hxN : ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes)
    (hxL : ArenaExtends inp.t.u.levels inp'.t.u.levels)
    (hxNm : ArenaExtends inp.env.names inp'.env.names)
    (hxK : ArenaExtends inp.env.name_keys inp'.env.name_keys)
    (hSub : ∀ n d, rows n = some d → rows' n = some d)
    (hStoresEq : inp'.stores = inp.stores)
    (hGenLe : inp.generations.val ≤ inp'.generations.val)
    (hCtxStep : (inp'.context = inp.context ∧ (inp'.context_reset = false → inp.context_reset = false)) ∨
      inp.generations.val < inp'.context.generation.val)
    (hJobsStep : ∀ j ∈ inp'.jobs.val, j ∈ inp.jobs.val ∨
      (j.context = inp'.context ∧ (inp'.context = inp.context → inp.context_reset = false)))
    (hPb : inp'.pending_batch = none)
    (hStoreAuth : ∀ s ∈ inp.stores.val, s.generation ≠ none →
      ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
      EnvOK inp.t inp.env ctx rows → ∀ n, NativeMatch inp.t inp.env ctx n →
        NativeMatch inp'.t inp'.env ctx n)
    (hPool : ∀ s ∈ inp.stores.val, StorePoolEntryOK inp rows s) :
    ∀ s ∈ inp'.stores.val, StorePoolEntryOK inp' rows' s := by
  intro s hs
  rw [hStoresEq] at hs
  exact (hPool s hs).extend hE hE' hxN hxL hxNm hxK hSub hGenLe hCtxStep hJobsStep
    (fun _ h => by rw [hPb] at h; cases h) (hStoreAuth s hs)

end Layered.Check
