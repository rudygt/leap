# Stateful layer: milestone 3, simulation of inductive declarations

This document gives the high-level Lean statements and proof sketches for simulating `Input::declare(Declaration::Inductive(block))` under the [stateful layer plan](stateful-layer-plan.md) (§3.4, Milestone 3). Rust references are to `kernel/src` at `fd7185ea7f` (the `kernel/` tree of `origin/main` `5871502385`). Model interfaces are [stateful-layer-m1a.md](stateful-layer-m1a.md), [stateful-layer-m1b.md](stateful-layer-m1b.md), and [stateful-layer-m1c.md](stateful-layer-m1c.md); simulation relations are [stateful-layer-frame.md](stateful-layer-frame.md) and [stateful-layer-rep.md](stateful-layer-rep.md).

State and Lean location: [stateful-layer-plan.md](stateful-layer-plan.md) §4.

---

## 1. Entry-point wrapper (`declaration.rs`, `parse.rs`), `finish_package`, and `RepFailed`

### 1.1 Top-level simulation theorem and the §1 ↔ §2 contract

A session inductive declaration is an immediate, poisoning-mutating call (`stateful-layer-plan.md` §3.4). In addition to `Step`, `Rep`, and `RepFailed`, the simulation states `ArenasExtend s s'` so Milestone 5's `Readable` transports every prior handle denotation across the call.

```lean
/-- Uniform 3.4 simulation theorem for `Input::declare(Declaration::Inductive block)`. -/
theorem declare_inductive_sim
    {s s' : parse.Input} {k : K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock}
    {r : core.result.Result Unit error.Error}
    (hrep : Rep s k g ctr)
    (hinv : Inv k)
    (hstd : StandardQuots k.entries)
    (hrun : declaration.Input.declare s (.Inductive block) = Result.ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (r = .Ok () →
        ∃ b, DenotesInductiveBlock s block b ∧
          Step k (.declare (.inductive b.params b.types)) .ok k' ∧ Rep s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ d, Step k (.declare d) .err k') ∧ k' = { k with failed := true } ∧ RepFailed s' k' g' ctr)
```

The denotation of the block is a conclusion on acceptance, not a premise: the kernel validates the submitted block, and a refused argument need not denote anything, so a refusal is `Step.declareRefused` at an arbitrary declaration. In Lean this is the inductive case of `declare_sim` (`L/Stateful/Inductive.lean`), which covers all seven kinds of declaration. `declare_sim` is about the source call and is `declare_body_sim` at the device reply of `Arc::get_mut`; `declare_body_sim` is stated for every reply that satisfies `ArcReplyOK`. `StandardQuots k.entries` (`src/LeapRefinement/Statement/ConsistencyBridge.lean`) says that every quotient entry carries its standard name. It holds on a single-process input, where the kernel accepts a quotient only under its primitive name, and the accepting conclusion of `declare_sim` gives it for the new entry.

At `fd7185ea7f`, `struct Input` (`parse.rs:349-411`) has S1, S2, and S3 in place: there is no `pending`, `pending_batch`, `defer_submit`, `dep_graph`, `context_source`, `context_reset`, or `checks` field; `package_verdicts : (Known, FxHashMap<Name, bool>)` replaces `checks` (`:370`); and `rollback` calls `refresh_context(true)` (`parse/transaction.rs:607`) and `clear_checking_stores()` (`:582, 617-620`). Consequently, `RepCaches` replaces `checksShape`/`checksHolder` by `packageHolder : HolderOK s.t s.env s.package_verdicts.1 s.package_verdicts.2`, `RepCachesFailed` drops `contextShape` (keeping `baseHolder` and the constant-field clause `recording_deps = false ∧ env.written = none`), and `Unleased s` (`stateful-layer-frame.md:106-116`) includes `s.env.saved_decls_undo = 0#usize` (`env.rs:872, 891, 907`).

The error half of the §1 ↔ §2 contract is captured by `IndFailCore`, which is `RepFailed` before `transaction_result` flips `transaction_failed` to `true`, together with `ArenasExtend` from the entry state `s₀` (which automatically keeps `TermsPrefix` and `NamesPrefix` over every saved mark in `g.marks`):

```lean
/-- Physical core preserved by every mutation inside `inductive::add_typed` on `Err`,
before `transaction_result` sets `transaction_failed = true`. -/
def IndFailCore (s₀ : parse.Input) (k : K) (g : RepGhost) (ctr : Nat) (s : parse.Input) : Prop :=
  s.transaction_failed = false ∧
  ArenasExtend s₀ s ∧
  ∃ rows',
    RepPhysFailed s rows' ∧
    RepRowsForward s k { g with rows := rows' } ∧
    RepMarks s k { g with rows := rows' } ctr ∧
    RepCachesFailed s
```

The §1 ↔ §2 interface consists of two theorems for `inductive::add_typed` (`inductive.rs:721-761`), stated under `Rep s k g ctr` (after `identical_redeclaration` returned `Ok(false)`); the accepting one concludes the block's denotation:

```lean
/-- §2 contract on acceptance: `add_typed` installs `rs`, establishes `RowsOf` and host-parametric
`Checks` at a spelled list `sp ⊆ spelledNames`, and restores every clause of `Rep` on the new state. -/
theorem add_typed_ok
    {s s₁ : parse.Input} {k : K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock}
    (hrep : Rep s k g ctr) (hinv : Inv k)
    (hrun : inductive.add_typed s block = Result.ok (.Ok (), s₁)) :
    ∃ (b : BlockDecl) (sp : List Name) (rs : List Row) (g' : RepGhost),
      DenotesInductiveBlock s block b ∧
      sp ⊆ spelledNames ∧
      RowsOf k.entries (.inductive b.params b.types) rs ∧
      Checks sp k.entries (.inductive b.params b.types) rs ∧
      ((b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
        RefsInCone sp k.entries (.inductive b.params b.types) rs) ∧
      ArenasExtend s s₁ ∧
      Rep s₁ { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] } g' ctr

/-- §2 contract on refusal: `add_typed` preserves `IndFailCore` without needing `EnvOK`, `StoreInv`,
`DepClosed`, `LiteralAdmission`, or `HolderOK` on `package_verdicts`. -/
theorem add_typed_err
    {s s₁ : parse.Input} {k : K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock} {err : error.Error}
    (hrep : Rep s k g ctr) (hinv : Inv k)
    (hrun : inductive.add_typed s block = Result.ok (.Err err, s₁)) :
    IndFailCore s k g ctr s₁
```

*Lean names and the count.* The two signatures are the source-level `inductive_add_typed_ok` and `inductive_add_typed_err`; the body-level `inductive_add_typed_body_ok` and `inductive_add_typed_body_err` take a reply function with `ArcReplyOK` in place of the source call. The cone clause holds for a block whose types and constructors are all safe (§2.9). `add_typed` is followed by `finish_package`, which on success adds one to `s.count` with wrapping and changes nothing else (`finish_package_frame`, `parse.rs:1629`); `Rep` constrains only the saved checkpoints' `MarkOK.count` (`stateful-layer-rep.md:64`) and not the live `s.count`, so `finish_package_frame` carries `Rep` across.

### 1.2 Wrapper dispatch (`Input::declare`, `declare_inner`, `finish_package`, `transaction_result`)

*Code:* `declaration.rs:223-296`, `parse.rs:1627-1631`, `parse/transaction.rs:492-505`, `parse/views.rs:897-904, 1010-1015`.

*Proof sketch of `declare_inductive_sim` from §1.3 and §2 (`add_typed_ok`, `add_typed_err`):*

1. `transaction_ready` (`parse/transaction.rs:492-498`) reads `s.transaction_failed`, which is `false` from `Rep s k g ctr`, and returns `Ok(())` without mutating `s`.
2. `declaration.names()` (`declaration.rs:138-163`) and `fresh` (`:227`) are pure reads on `&self`.
3. `self.is_root()` (`:228`) is read before the inner call and is `false` on a session input by `RepMarks.views` (`ViewsIdle`), so `root_declaration` (`:229`) is bypassed. `self.in_module()` (`:241`, `parse/views.rs:905-907`) is read on the state the inner call leaves. It is `false` there: that state satisfies `Rep` after an acceptance and `IndFailCore` after a refusal, and both keep the views idle (`in_module_false`), so `register_installed` (`:242`) is bypassed.
4. `screen_copy_names(&names)` (`:231`, `parse/views.rs:897-904`) is read-only. If it returns `Err`, `s` is unchanged (`IndFailCore s k g ctr s` holds trivially from `Rep s k g ctr`), and `transaction_result` (`:244`) sets `transaction_failed = true`, yielding `Step.declareRefused` and `RepFailed`.
5. When `!fresh`, `check_dependency_visibility` (`:232-238`, `parse/views.rs:1010-1015`) is read-only and returns `Ok(())` unconditionally under `ViewsIdle` (`views.visible` is `true` when `views.current = none`).
6. `declare_inner` (`:257-296`) first runs `identical_redeclaration(&declaration)` (§1.3). On `Ok(true)`, `declare_inner` returns `Ok(())` with `s' = s`, `transaction_result` returns `Ok(())` unchanged, and `Step.declareIdentical` closes the goal with `k' = k` and `Rep s k g ctr`. On `Err`, `s` is unchanged and `transaction_result` poisons to `RepFailed` (`Step.declareRefused`).
7. Otherwise (`Ok(false)`), `declare_inner` calls `inductive::add_typed(self, block)` (`:294`) followed by `finish_package(result)` (`:295`, `parse.rs:1627-1631`). On `Ok(())` from `add_typed`, `finish_package` increments `s₁.count += 1` (leaving all `Rep` fields unaffected), `transaction_result` returns `Ok(())`, and `add_typed_ok` gives `Step.declareNow` (with `Immediate (.inductive …) = true`, its cone premise supplied by the cone clause of `add_typed_ok`, installing `⟨.inductive b.params b.types, rs, true, sp⟩` checked) and `Rep s' k' g' ctr`. On `Err` from `add_typed`, `finish_package` propagates `Err` without mutating `s₁`, and `transaction_result` sets `s₁.transaction_failed = true`, turning `add_typed_err`'s `IndFailCore` directly into `RepFailed s' { k with failed := true } g' ctr` and `Step.declareRefused`.

### 1.3 Identical redeclaration (`identical_redeclaration` for `Declaration::Inductive`)

*Code:* `declaration/identical.rs:18-105, 496-611`.

```lean
/-- `identical_redeclaration` on an inductive block is read-only and sound for `Model.Identical`. -/
theorem identical_inductive_sim
    {s : parse.Input} {k : K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock} {b : BlockDecl}
    {r : core.result.Result Bool error.Error}
    (hrep : Rep s k g ctr) (hden : DenotesInductiveBlock s block b)
    (hrun : declaration.identical.Input.identical_redeclaration s (.Inductive block) = Result.ok r) :
    r = .Ok true → Identical k.entries (.inductive b.params b.types)
```

*Proof sketch:* `identical_redeclaration` takes `&self` and mutates no field of `s`. For `Declaration::Inductive(block)` (`identical.rs:496-531`), the loop over `block.types` and their constructors checks duplicate-freeness via `used.insert` (`allSubmitted.Nodup`) and tracks `occupied`/`missing`: returning `Ok(true)` requires `occupied = true` (hence `allSubmitted ≠ []`) and `missing = false` (every submitted former and constructor name is in `s.env.decls`). Then `identical_type` (`:533-574`) and `identical_constructor` (`:576-611`) verify `eq.signature` (`Equal::expr` and `Equal::level` at `:18-105`, which by structural induction on the visited DAG imply equality of denoted `StructExpr`/`StructLevel` trees under `TermsPhysOK` + `NameKeysOK`), `old.partial = false`, constructor order, and metadata matching `old.identity` (`Identity::Inductive`, `Identity::Constructor`, with fallback to `Kind::Constructor` at `:594-600`).

*M2 interface requirement (`DeclIdentityOK` in `RepRows`):* Because `Model.Row` omits `Decl.identity` (`stateful-layer-m1a.md:43`), `RepRows` (`stateful-layer-rep.md` §6, placeholder #1, being written on `model-wave2`) must include a `DeclIdentityOK` clause tying each installed `d : env.Decl` in `s.env.decls` to its `identity`:
- `d.identity = some (.Inductive params indices ctors all _ _ _ unsafe_)` implies `∃ rec refl nst res idx, d.kind = .Inductive params indices ctors all rec refl nst res idx ∧ d.unsafe_ = unsafe_`;
- `d.identity = some (.Constructor induct params fields unsafe_)` implies `d.kind = .Constructor induct params fields ∧ d.unsafe_ = unsafe_`;
- `d.identity = some (.Body value true)` or `some (.Theorem _)` implies an earlier `.theorem` entry with matching `SigEq`; `some (.Body value false)` implies an earlier `.opaque` entry with matching `SigEq` and `value`.

Every installation site of `Identity::Inductive` (`inductive.rs:1453, 3832, 3856`) populates `d.kind` and `d.identity` from the same `Ind` fields (and `declare_constructors` at `:3875` leaves `d.identity = none`, using the `Kind::Constructor` fallback). Under `DeclIdentityOK` and `RepRows`, `identical_type` and `identical_constructor` directly yield `Model.Identical k.entries (.inductive b.params b.types)` (`stateful-layer-m1a.md:455-464`).

### 1.4 Package store and verdict lifecycle (`take_package_store`, `stage_store`, `return_package_verdicts`)

*Code:* `parse.rs:2684-2710`, `inductive.rs:762-773`, `nbe.rs:835-882`.

```lean
/-- `take_package_store` builds a fresh `Store` with `StorePhysOK` and `HolderOK`, growing arenas
at most monotonically (`native::record` rewinds its schema terms) and preserving `Rep` apart from
temporarily moving out `package_verdicts`. -/
theorem take_package_store_spec
    {s s₁ : parse.Input} {st : nbe.Store} {k : K} {g : RepGhost} {ctr : Nat}
    (hrep : Rep s k g ctr)
    (hrun : parse.Input.take_package_store s = Result.ok (st, s₁)) :
    ArenasExtend s s₁ ∧ s₁.env = s.env ∧
    StorePhysOK st s₁.t.scope.nodes s₁.env.names ∧
    HolderOK s₁.t s₁.env st.verdict_known st.native ∧
    Rep { s₁ with package_verdicts := s.package_verdicts } k g ctr

/-- `stage_store` preserves `StorePhysOK` and `HolderOK` across every intra-block checker stage,
resetting values/verdicts whenever `context.known()` changes and merging `base_verdicts` when
`known` matches. -/
theorem stage_store_spec
    {s : parse.Input} {st st' : nbe.Store} {ctx : synthetic.Context}
    (hphys : StorePhysOK st s.t.scope.nodes s.env.names)
    (hhold : HolderOK s.t s.env st.verdict_known st.native)
    (hbase : HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2)
    (hrun : parse.Input.stage_store s st ctx = Result.ok (st', _)) :
    StorePhysOK st' s.t.scope.nodes s.env.names ∧
    HolderOK s.t s.env st'.verdict_known st'.native ∧
    st'.verdict_known = ctx.known
```

*Proof sketch:* `take_package_store` (`parse.rs:2695-2706`) moves `s.package_verdicts` into `Store::with_verdicts` (which has empty value/env/memo tables, hence `StorePhysOK` trivially, and `HolderOK` from `RepCaches.packageHolder`), runs `stage_store` at `s.context()`, and runs `native::record` (`:2704`) over `visible_operations()`. Each `native::verify` call uses M2's `native_authorized_phys_frame` (`stateful-layer-frame.md` §3 step 6: preserves `TermsPhysOK`/`TermNamesIn` and rewinds `t` to its pre-verify checkpoint) and extends `HolderOK` by `VerdictProvenance` (with M1b's `native_row_sound` supplying the calculus equations when `nbe::Engine` later consumes a verdict). Inside `check_block_with_store`, no `Checker` method writes `store.native` or `store.verdict_known` (confirmed by exhaustive grep across `kernel/src` at `fd7185ea7f`), so `HolderOK` is preserved monotonically under arena growth and environment extension across every stage, and reset to empty whenever `context.known()` changes (`nbe.rs:849-851`). At exit of `check_block` (`inductive.rs:771`), `return_package_verdicts` (`parse.rs:2708-2710`) stores `checks.into_verdicts()` into `s.package_verdicts`, directly re-establishing `RepCaches.packageHolder` on `Ok` (and needing no invariant on `Err`, since `package_verdicts` is absent from `RepFailed`).

*Consequence for `check_all_restored` and `check_computation_rules`:* Because `Checker` never writes native verdicts and `BlockEv` does not read their outputs (§2), both `check_all_restored` (`inductive.rs:3893`) and `check_computation_rules` (`:1978`) need **only** M2's pure physical `Engine`/`Checker` frame lemma (preserving `TermsPhysOK`, `TermNamesIn`, `ArenasExtend`, `StorePhysOK`, and leaving `env` and `store.native`/`verdict_known` unchanged) on both `Ok` and `Err`.

### 1.5 Local declaration rollback: `with_saved_decls` and `guarded`

*Code:* `parse.rs:2867-2886`, `env.rs:869-911`.

```lean
/-- `with_saved_decls` on `Ok`: restores all declaration lookups, releases the save (`saved_decls_undo`/holder),
keeps outer transaction marks (`EnvJournaled`) intact, and refreshes `context`. -/
theorem with_saved_decls_ok {α : Type}
    {s s' : parse.Input} {k : K} {g : RepGhost} {ctr : Nat} {val : α}
    {f : parse.Input → Result (core.result.Result α error.Error × parse.Input)}
    (hpre : RepPhysFailed s g.rows ∧ RepMarks s k g ctr ∧ CachedContextOK s)
    (hf : ∀ s₁, SavedDeclsActive s s₁ →
      ∀ s₂, f s₁ = Result.ok (.Ok val, s₂) →
        ArenasExtend s₁ s₂ ∧ RepPhysFailedDuringSave s₂ ∧
        EnvJournaledDuringSave s₂ g.marks ∧ OuterMarksUntouched s₁ s₂)
    (hrun : parse.Input.with_saved_decls s f = Result.ok (.Ok val, s')) :
    ArenasExtend s s' ∧
    s'.transaction_failed = s.transaction_failed ∧
    EnvRows s'.env g.rows ∧
    RepPhysFailed s' g.rows ∧
    RepMarks s' k g ctr ∧
    CachedContextOK s'

/-- `with_saved_decls` on `Err`: `discard_decls` releases the save and folds any inner undo frame
into the outer transaction journal, leaving auxiliary debris in `env.decls` while preserving `IndFailCore`. -/
theorem with_saved_decls_err {α : Type}
    {s₀ s s' : parse.Input} {k : K} {g : RepGhost} {ctr : Nat} {err : error.Error}
    {f : parse.Input → Result (core.result.Result α error.Error × parse.Input)}
    (hpre : IndFailCore s₀ k g ctr s)
    (hf : ∀ s₁, SavedDeclsActive s s₁ →
      ∀ s₂, f s₁ = Result.ok (.Err err, s₂) →
        IndFailCoreDuringSave s₀ k g ctr s₂)
    (hrun : parse.Input.with_saved_decls s f = Result.ok (.Err err, s')) :
    IndFailCore s₀ k g ctr s'
```

*Proof sketch:* `env.save_decls()` (`env.rs:869-878`) takes one of two paths:
1. *Exclusive undo path* (`Arc::get_mut(&mut self.decls)` is `Some`): pushes one inner undo frame (`decls.begin()`), increments `saved_decls_undo` (`0 → 1`), and records `SavedDecls { map: None, label }`. Inside `f`, `guarded` (`parse.rs:2881-2886`) temporarily sets `transaction_failed = true` and restores the prior value on normal return (both `Ok` and `Err`). On `Ok`, `restore_decls` (`env.rs:880-896`) clears `checking_cache`, decrements `saved_decls_undo` (`1 → 0`), rolls back the inner undo frame (`decls.rollback()` — restoring every pre-save declaration lookup and preserving the snapshots described by `EnvJournaled`), and restores `decls_ledger.label`; `refresh_context(false)` (`parse.rs:2873`) then re-establishes `CachedContextOK`. On `Err`, `discard_decls` (`env.rs:898-911`) decrements `saved_decls_undo` (`1 → 0`) and commits the inner undo frame (`decls.commit()`), which merges the auxiliary insertions into the enclosing outer transaction frame so an outer `rollback` still undoes all debris cleanly (`EnvJournaled` preserved, `Unleased` restored).
2. *Shared `Arc` fallback* (`Arc::get_mut` is `None`): holds `decls_ledger` and clones `Arc::clone(&self.decls)` into `SavedDecls { map: Some(map), label }`. On `Ok`, `restore_decls` swaps `map` back, restores `label`, and releases the holder; on `Err`, `discard_decls` drops `map` and releases the holder (`Unleased` and `EnvJournaled` preserved in both cases).

At entry to the auxiliary closure, `with_saved_decls_auxiliary` uses `∀ n, lookupDeclInMap inp0.env.decls n = lookupDeclInMap inp.env.decls n`. Opening the inner journal changes the map record while preserving all these observations. On a successful return the same lookup equation holds for the restored environment. Use the pointwise premise of `AuthorizedEnvCongr` with the name-table frame to transport native authorization. Equality to the saved map itself follows on the shared branch from `saved.map = some map`.

### 1.6 Uniform `RepFailed` preservation across `add_typed` (`add_typed_err`)

Because `RepFailed` asks nothing of `EnvOK`, `StoreInv`, `CachedContextOK`, `DepClosed`, `LiteralAdmission`, `FingerprintsValidFor`, or `HolderOK` on `package_verdicts`, proving `add_typed_err` reduces to checking that each primitive mutator reachable inside `add_typed` preserves `IndFailCore`:

| Mutator class inside `add_typed` | Rust sites (`fd7185ea7f`) | Why `IndFailCore` is preserved (on `Ok` and `Err`) |
|---|---|---|
| Term, level, and name allocation (`t.node`, `t.level`, `t.subst`, `t.instantiate_levels`, `env.str_name`, `env.name`, `env.append_after`, `copy_levels`) | `inductive.rs:42-190, 1014, 1631, 2775, 2882, 3118, 3331` | M2 §1–2: monotone arena growth (`ArenasExtend`), `TermsPhysOK`, `TermNamesIn`, `NameKeysOK`, `InputUnpacked`; `env.decls` and `marks` untouched. |
| Every `Checker` stage (`check_formers_and_domains`, `check_ctors`, `eliminates_only_into_prop`, `recursor_declarations`, `check_occurrences`, `check_original_ctors`, `check_all_restored`, `check_computation_rules`, `Nested::bind`) | `inductive.rs:1236, 1254, 1272, 1297, 1987, 2819, 2845, 2869, 3573` | M2 pure physical `Engine`/`Checker` frame lemma (`stateful-layer-frame.md` §3): uses the physical input and store invariants, plus the names bound for a checker built from the cached context (§2.2) and preserves `TermsPhysOK`, `TermNamesIn`, `ArenasExtend`, `StorePhysOK`, leaving `env` untouched. |
| Row installation & replacement (`insert_decl`, `replace` → `env.insert_arc`, `env.put`, `refresh_context`) | `parse.rs:2852-2863`, `inductive.rs:1468, 1974, 2173, 3842, 3871, 3883, 3889` | Every inserted `Decl` uses in-range names/terms/levels (`DeclNamesIn`), so `EnvRows`, `EnvNamesIn`, `EnvJournaled`, `InputUnpacked`, `Unleased`, and `env.written = none` are preserved; `refresh_context` writes only `context`/`generations` (absent from `RepFailed`). |
| Auxiliary generation (`with_saved_decls`) | `inductive.rs:3783`, `parse.rs:2867-2878` | §1.5 (`with_saved_decls_ok` / `with_saved_decls_err`). |
| Zero-rank check (`check_zero_rank`) | `inductive.rs:2488-2516` | Allocates only terms (never names, `debug_assert_eq!` at `:2514`) and calls `input.t.rewind(t_cp)` at `:2513` on both `Ok` and `Err`; since `t_cp` is at or above `s₀`'s checkpoint, `ArenasExtend s₀ s'`, `TermsPhysOK`, and `TermNamesIn` hold after rewind. |
| Literal check & final dependency/builtin validation (`check_block_literals`, `validate_all`) | `inductive.rs:838-853, 1038-1055`, `parse.rs:2352-2371` | `check_string_literals` mutates only `string_package` (absent from `RepFailed`); `check_dependencies` (with `recording_deps = false` from `RepCachesFailed.constant`) only marks `dependencies` and logs each flip in `dependency_undo`, preserving `DepUndoOK` on both `Ok` and `Err`; `builtins::validate` allocates only in-range terms via `&mut input.t`. |
| Package store (`take_package_store`, `stage_store`, `return_package_verdicts`) | `inductive.rs:769-771`, `parse.rs:2684-2710` | §1.4: `native::record` preserves `TermsPhysOK`/`TermNamesIn` and rewinds `t`; `package_verdicts` is absent from `RepFailed`. |
| Error builders (`generation_error`, `package_error`, `source_error`) | `inductive.rs:1170, 1192, 2893` | Take `&Input` immutably; zero state mutation. |
| Untouched fields (`base_verdicts`, `views`, `names`/`levels`/`exprs`, `jobs`, `transaction`, `marks`, `recording_deps`, `env.written`) | — | Never written anywhere inside `add_typed`, so `baseHolder`, `ViewsIdle`, `IndexIdle`, `RepMarks`, and `RepCachesFailed.constant` carry straight through. |

Chaining these local preservation facts along `add_typed` → `check_block` → `check_block_with_store` → `generate_nested` / `generate` establishes `add_typed_err` in full, with no `GenerateNestedFrame` or `EnvOK` obligation on any `Err` branch.

---

## 2. Inductive block simulation (`inductive.rs`)

Kernel lines are at `fd7185ea7f`. *Read* in full for this section: `inductive.rs:205-272, 337-676, 677-1055, 1197-1475, 1488-1768, 2265-2288, 2366-2461, 2488-2516, 3570-3613, 3648-3898`; `check.rs:165-222, 243-262, 318-470`. The bodies of `group_order`, `check_zero_rank_inner`, `restore_recursors`, `add_auxiliary`, `check_occurrences`, `check_original_ctors` and of the recursor generator below `recursor_declarations` are cited by line range and described from [stateful-layer-m1c.md](stateful-layer-m1c.md) §2 and §2.1.

The reader's `inductive::add` with `BlockRecords::Export` is outside the call alphabet. Every statement is for `BlockRecords::Generated`; `verify_recs`, the `read_*` functions and the first test of `may_have_nested` (`:3654-3658`) are not simulated.

### 2.1 The witness

`BlockRows` and `BlockCheckEv` ask for a `syn : BlockSyn b`. Each field is the tree a named kernel value denotes at the point named; the proof computes none.

| `syn` field | Kernel value |
|---|---|
| `universes`, `recUniverses`, `elim`, `onlyProp`, `kFlag` | `ps`; `recps`, `elim`, `only_prop`, `k` of `generate_inner` (`:1282-1294`) |
| `recursive`, `reflexive`, `resultLevel`, `indexLevels` | the values `generate` returns, as `install_inductive_metadata` installs them (`:3810-3844`) |
| `unaryGadgets`, `binaryGadgets` | the `Some` entries of `Gadgets::find` (`:564-596`) at the context of the run |
| `seeds` | the constructor bodies below the `np` parameter binders |
| `containers` | on both routes, the safe former rows of `logical k.entries` reachable from `seeds` through `DExpr.constNames` and the constructors of rows already taken, each with its siblings and constructor trees. The last clause of `ContainerCatalogueT` forces this: a former a constructor mentions, such as `Nat`, must be listed whether or not it is a nested occurrence |
| `registry`, `outss` | flat route: `[]` and `seeds`. Nested route: `Nested.mapping` in order, and `Nested.ctors` after `replace_ctors` |
| `P`, `ctorParams`, `fields`, `unannotated`, `ret`, `args`, `tails`, `exits` | the locals and terms `check_ctor` and `positive` open, in the run on the block `generate` sees (the submitted block, or the expanded one) |
| `pubParams`, `pubFields`, `pubRet` | nested route: the locals of `check_original_ctors`; flat route: those of the same `check_ctor` run |
| `former`, `arity` | the submitted former types; for an auxiliary, the term `add_auxiliary` returns and the container member's index count |
| `genP`, `genSorts` | the locals `binder_locals`, `motive_infos` and `minor_premises` open in `recursor_declarations` (`:1338-1365`) |
| `restored` | flat route: the generated declarations; nested route: the result of `restore_recursors` |

That every row `containers` lists is a safe row of `logical k.entries` needs a fact about rows installed by earlier calls: a constant or projection owner occurring in the type of an installed safe former or constructor is the name of an installed safe row. Nothing in `Rep` or `Inv` gives it as they stand: the dependency marks say only that a marked node's constants are declared (`DepClosed`, `L/Check/NdjsonDeps.lean:1299-1302`), and `Checks` of the earlier block speaks only where a host exists (which an unchecked ill-typed deferred constant before the container can prevent). So `RepRows` carries it as a clause:

```lean
/-- The types of installed safe formers and constructors mention only installed safe rows. -/
def SafeBlockRefs (s : parse.Input) (rows : U32 → Option env.Decl) : Prop :=
  ∀ n d, rows n = some d → d.unsafe_ = false → (isInductive d.kind ∨ isConstructor d.kind) →
    ∀ m, MentionsName s.t d.ty m → ∃ d', rows m = some d' ∧ d'.unsafe_ = false ∧ d'.partial = false
```

It is kept by a block's own declare because S2 infers every former type (`inductive.rs:1400`, including the primaries in `nested.inds` inside `generate_auxiliary`) and S4 (N5 `check_original_ctors` on the nested route) every submitted constructor type (`inductive.rs:1542`) in a safe checker, which refuses an unsafe or partial constant (`nbe.rs:5014-5027`), an unsafe or partial projection owner (`nbe.rs:5214-5228`), and an undeclared one; the block's own formers are safe rows at exit. It is kept by rollback because a row mentions only rows installed before it or in its own block (and `RepMarksModel` / `MarkOK` holds `RepRows` at each saved mark). Every other call installs no former or constructor. Sibling formers and constructor rows of each earlier safe former (matching `params`, `nparams`, `all`, `unsafeFlag = false`, `partialFlag = false`, `rc.kind`, and closed `rc.type`) come from `Inv.rows` (`declare_inductive_sim` and `add_typed_ok` carry `Inv k` alongside `Rep`, maintained by `inv_step`).

The witness builds the group partition `gp` first: `GroupOrderOK` and `ZeroCheckNestedOK` both take it, and `ZeroCheckNestedOK`'s trigger reads the containers' nested counts from it.

### 2.2 Stage by stage

Each row is one high-level lemma: the stage returned `Ok`, so the listed clauses of `BlockLayoutPos` hold of `syn`, and at every host the listed fields of `BlockEv` exist. "Quarry" names the trunk file whose statement is closest (`L/Check/…` on `origin/kernel-metatheory`); those are stated at the trunk's pin and for the session line, and are reused for their bodies.

| # | Stage (`inductive.rs`) | Clauses of `BlockLayoutPos` | Fields of `BlockEv` | Quarry |
|---|---|---|---|---|
| S0 | front: `check_block_closed`, `check_block_literals`, `reserve_names`, `check_ind_metadata`, `check_ctor_params` with `uniform`, `reject_block_nested_names`, `check_recursor_names` (`:788-799`) | clause 1 header (safety, shared universe parameters), freshness of the submitted and primary recursor names up to the anonymous name (through `taken`), `UniformOccsOK`, closedness of the submitted trees | `universes_nodup`, `primNames_nodup` | `CheckBlock.lean` (`check_block_front_generated`), `Uniform.lean` |
| S1 | routing: `may_have_nested` (`:3648-3752`) | flat route: `ReplaceQueueAt` at `registry = []` for a catalogue of the same seeds (2.3), the catalogue from S4's `BlockSeedRefs` through `block_catalogue`; `GroupOrderOK` and `ZeroCheckNestedOK` are then vacuous | none | new |
| S2 | formers: `check_type_formers`, `check_ctor_param_domains` (`:1209-1219, 1391-1417`) | `arity`, `former` at the primaries; `indexLevels` | `fe : FormerEv` with `np_eq`, `dims_idx`, `FormerReadsT` | `TypeFormers.lean` |
| S3 | `has_recursive_ctor`, `declare_checked_inductives` (`:1250-1251`) | the `recursive` clause; the former rows' position and provisional kind | none | `GenerateInnerOk.lean` (`generate_phase2`) |
| S4 | constructors: `check_ctors` with `Fields::Positive` (`:1264`; `check_ctor :1531-1614`, `positive :438-486`) | `OpenedCtorT`, `FieldWalkAtT`, the return-spine clause, `reflexive` | `ctor : CtorEv` with exits, `dims_ctor`, `FieldReadsT`, `ExitReadsT`, `ReturnReadsT`, `RootReadsT` (expanded side) | `Ctors.lean`, `CtorFieldsWF.lean`, `CtorRecFields.lean`, `CtorTargets.lean` |
| S5 | elimination: `eliminates_only_into_prop`, `k` (`:1282-1294`) | the `onlyProp` and `kFlag` clauses | `elimination`, `support`, `inc`, `supported`, `restrictedReads` | `InductiveSoundness.lean` (`subsingleton_of_checks`), `GenerateInnerOk.lean` (`generate_phase4`) |
| S6 | recursors: `recursor_declarations`, `dependencies::check`, `declare`, `check_computation_rules`, `install_rules` (`:1305-1313`) | the generator's input in `GenRestoreOK` (`GenSortOfT` in the form of 2.7, `GenCtorOfT`, `GenInputWFT`); `GenerateViewsT` equal to the kernel's package | none: `block_wf` derives the rules; `check_computation_rules` gives the recursors' safe-row references (2.9) | `Recursors.lean`, `RecursorDeclarations.lean`, `RecursorSpec.lean`, `RecursorRow*.lean` |
| N1 | `Nested::new`, `replace_ctors` (`:2368-2461`; `replace_uncached :3094-3152`, `add_auxiliary :3167`) | `ContainerCatalogueT` (conditional on `BlockSeedRefs` from N5's check of the submitted constructors, applied to the implication returned by `block_stage_discover` for these containers and seeds), the seeds clause, `ReplaceQueueAt`, the auxiliary formers clause, `expandedRoot` | `dims_prim_ctors`, `dims_aux_ctors`, `dims_aux_nf` (with `P.denotes` on the containers' rows) | `NestedDecls.lean`, `GenerateNested.lean` |
| N2 | `group_order` (`:2669-2766`), `recursor_names` (`:2775-2800`) | `GroupOrderOK` with the `whole` clause; freshness of the auxiliary recursor names | none | new |
| N3 | `generate_auxiliary` under `with_saved_decls`: S2 to S6 on the expanded block, `check_container_levels`, `restore_recursors` (`:3596-3613`) | as S2 to S6 at the expanded block; `RestoreViewsT` with `restoreMaps`; `pkg.mapM toMemberT?` | the auxiliary half of `fe`, `ctor` at the auxiliaries, the level equation of `EntryEv` | `NestedRestore.lean`, `NestedSetSupported.lean` parts 1 and 2 |
| N4 | `check_zero_rank` (`:2488-2663`, with its free helpers at `:3350-3567`) | `ZeroCheckNestedOK` with the template clause | none | new |
| N5 | `declare_inductives`, `check_original_ctors`, `check_occurrences`, `declare_constructors` (`:3789-3796`) | the public constructor clauses (`pubRoot`, `pubParams`, `pubFields`, `pubRet`) | `pubCtor : PubCtorEv`, `dims_pub`, `nf_eq`, `PublicReadsT`, `entry : EntryEv`, `entryDecor`, `EntryReadsT`, `RootReadsT` (public side) | `GenerateNested.lean` (`OriginalCtorsFrame` and `OccurrencesFrame` become theorems) |
| N6 | `dependencies::check`, `declare(restored)`, `check_all_restored`, `check_computation_rules`, `install_rules` (`:3797-3806`) | `InstalledPackageT`, with `LevelsIn` from the generated package | none; `check_all_restored` and `check_computation_rules` give the restored recursors' safe-row references (2.9) | `GenerateNested.lean` (`generate_nested_restored_ok`) |
| S7 | `install_inductive_metadata`, `validate_all` (`:816-818`) | the former rows' final kinds (`nested`, `reflexive`); `BlockFresh` (from S0's freshness, the stage rows' names not the root handle since their insertions succeeded, and the generated names' freshness, with `blockFresh_of_freshName`); `ReservedOK` of every row; `rs.length` | none | `CheckBlock.lean` (`block_tail_ok`), `CheckBlockBasics.lean` |

Flat route: S0, S1, S2 to S6, S7, with the public constructor fields of `syn` and `pubCtor` taken from S4, since the public block and the expanded block are the same. Nested route: S0, S1, N1, N2, N3, N4, N5, N6, S7.

Beside the stage invariant of 2.4, S0 hands to the routes and the routes to S7 the input frame (`BlockInputFrame`: only the terms, the environment, the context and its generation counter, the package verdicts, the string-package flag, the dependency, level-parameter and parameter-mask memos with their work lists and undo log, and the transaction flag change), the literal admission and the entry clause of `RepCaches` (`BlockFrontOut`, `BlockRouteOk`).

`check_all_restored` and `check_computation_rules` establish no clause of `BlockLayoutPos` and no field of `BlockEv`: the recursors' types and rules are derived by `block_wf` from the generated package. Their acceptance gives the safe-row references of the recursors' types and rule right-hand sides (2.9); for the rest of the stage they need the physical frame of 1.4 alone.

`check_zero_rank` rewinds the term store to the checkpoint it took on entry (`:2511-2513`). It does not take the package store, so every handle that store holds is below the checkpoint, and the trees of the template runs are recorded in the witness before the rewind. This is a rewind site for the frame lemmas of milestone 2 in addition to those [stateful-layer-frame.md](stateful-layer-frame.md) §3 lists.

Checked against the layout (read): the constructor telescope is syntactic (`Checker::telescope`, `check.rs:322-339`), as `OpenedCtorT` says; field walks use source steps only (`expose_head`, `:492-519`), and its δ step refuses unsafe and partial definitions and a level-count mismatch, as `ExposeStepT` does; `recursive = false` gives that every exit is ordinary, because a recursive exit needs a block name in the written domain and `has_recursive_ctor` (`:1419-1433`) walks every leading domain; and a registry entry occurs in a leading domain of some expanded constructor, since `ind_app` refuses a block name in a return index (`:422-427`), so `registry ≠ []` gives `recursive = true`.

**N2, the group queue.** `Nested::group_order` uses a checked increment for each ordinary cross-group edge and refuses on overflow. On a returning path the waiting count is the natural number of pending edges. Removing the matching edges lets a group cross zero and enter the ready queue once. `nested_group_order_sim` gives distinct, in-range group indices. Prove the dependency inequalities and the `whole` clause of `GroupOrderOK` separately. The physical transfer uses the extraction with the checked increment.

**S4 and S6, row handles.** `expose_head_phys_frame`, `positive_phys_frame`, `check_ctor_phys_frame` and `check_ctors_phys_frame` take `EnvHandlesIn ck.en.t rows`. A bare constant can expose a definition’s stored value even when there are no level parameters or arguments. In S6.8, `recursor_app_check_rule_phys_frame` and `recursor_rules_preserve_types_phys_frame` need the same bound on the constructor row’s type. The stage supplies `RepPhysFailed.envHandles` at the checker’s terms by `envHandlesIn_mono_terms`. In S6.3 the loop of `minor_premises_phys_frame` iterates over `ctors.val.zip shapes.val`. The two output lists each have that zipped length.

**S6.8, the checker context.** `check_recursor_rules_phys_frame` and `check_computation_rules_phys_frame` take `ContextNamesIn s.context s.env.names`. Start `CacheTracked` at `input5` using the cached context, the idle spelling route, the unpacked name map and the physical row and key tables. Track the cache through declaration of the formers, constructors and recursors: insertion can refresh the context. The original-constructor and occurrence checks change only terms, so their frames transport the tracked cache. At `input11`, apply `cached_context_names_in` to that input’s tracked cache, spelling route, totality and physical row and key tables. In the computation-rule loop the update `{ input with t := t1 }` preserves both the context and its name arena. This supplies the premise inside `inductive_generate_nested_body_frame`.

**Name frames on a returning source run.** For `Checker.infer_sort`, thread the name frame through `infer_term`, `level_of_sort` and `export_level`. The `engine_sort_level_names_frame` contract takes `EngineTermsPhysOK en`, `NamesKeyOK rows en.t (NamesKey.of en)`, `EngineNamesCore (NamesKey.of en) en` and a successful outer `sort_level` equation. It preserves the same names key even on an inner refusal. Row 5 replays the body induction for cores that read a limit.

### 2.3 Routing

```lean
/-- When `may_have_nested` answers `false`, the discovery run of the nested route would create no
auxiliary for any catalogue of rows of the same seeds, so the flat run is the nested run with an empty
registry. -/
theorem block_stage_route_flat
    (hstage : BlockStageInv s₁ k g ctr [] cur checks)             -- the rows `cur` denotes
    (hden : DenotesBlockInputs cur inds ctors header b)             -- the submitted block
    (hwf : BlockInputsWF cur inds ctors)
    (hunivs : ∀ i₀ rest, inds = i₀ :: rest → Forall₂ (DenotesName cur) i₀.d.params ps)
    (hseeds : Forall₂ (Forall₂ (fun c seed => (c.sig.type.toOpen.toClosedDExpr).bind (peelPis b.params) = some seed))
      (b.types.map (·.ctors)) seeds)                                -- the seeds of the submitted constructors
    (hmay : inductive.may_have_nested cur inds ctors .Generated = ok false) :
    ∀ containers, ContainerCatalogueT (logical k.entries) (b.types.map (·.sig.name)) containers seeds →
      ReplaceQueueAt (containerFn containers) ((b.types.map (·.sig.name)).map .name) SessionHead.priv
        sessionLitSupport b.params (ps.map RawUniv.param) [] seeds seeds []
```

*Sketch.* `false` gives: the first former has `np` leading syntactic Πs (`:3660`), each constructor has them (`:3666-3669`), and no application node below them is a `nested_container_hit` whose parameter prefix mentions the block (`:3721-3736`). `Nested::replace_uncached` creates an auxiliary exactly at such a node, through the same function (`:2963-2969`, with `skip_containers = []` for a block's own run). `mentions` is `has_occ` on the nodes visited, with the same literal and projection-owner cases (`:3687-3695, :3744` against `:245-255`). So `ReplaceBodyAt` is the identity on every seed and the queue stays empty for every catalogue of rows of `logical k.entries` (`ContainerCatalogueT`): its containers are former rows, which the screen sees through the stage invariant's row denotation. A list that called some other head a container could make the queue allocate, so the statement is not for arbitrary `containers`; the catalogue itself comes from the acceptance of the stage that checks the submitted constructors (`BlockSeedRefs`, `block_catalogue`). The converse is not needed: when the answer is `true` the kernel runs the nested route, and `nnested = 0` is then an error (`:3775-3777`), so an accepted nested run has `registry ≠ []`.

### 2.4 The intra-call invariant

Between stages the environment is half built. The invariant is stated on the accepted path only and is private to this proof; refusals go through the frames and `IndFailCore` (1.6). Lean: `Stateful/Inductive.lean`, section "The invariant between the stages of an accepted safe block check".

The stage rows are functions of the lowered inputs: `blockFormerRow i₀ i names recursive result index` is the former row `declare_checked_inductives` inserts (`i.d` with the inductive kind, the first former's parameter count, the block's names, and the inductive identity), `blockCtorRow np c` the constructor row `declare_constructors` inserts (`c.d` with the constructor kind, identity left `none`), and `rowsAfter rows ds` inserts `ds` in order at their names, the form `foldl_update_nodup_get` reads. Consecutive stages therefore compose by equality.

`BlockStageInv s k g ctr ds cur checks` holds after a stage of an accepted run on a safe block from `s`:
- `cur` grew from `s` (`ArenasExtend s cur`), and its rows are the ghost's rows with the stage rows inserted: the failed-level core holds at `rowsAfter g.rows ds` (`RepPhysFailed`, `RepRowsForward`, `RepMarks`, `RepCachesFailed`), and every stage row is fresh in the ghost's rows (S0 `BlockFresh`);
- the semantic handoff to the next stage: every stage row is in range and closed (`DeclNamesIn`, `DeclHandlesIn`, `DeclFacts`), and the checker store is the one `stage_store` (1.4) left or one a checker left over the same terms, physically (`StorePhysOK`, `HolderOK` of its verdicts) and as a `StoreInv` at the world and ghost of the checker that left it. While the store's generation is unset or is the context's (`nbe.Store.for_context`'s keep condition), the static world of `cur`'s context extends that world (`WorldExtends`); `BlockStageInv.stage_store_inv` (proved from `stage_store_inv` and `stage_store_inv_reset`) hands the store to the next stage's `stage_store`, at the kept ghost or, when a spelling insertion (S3, S4, N5) refreshed the context, at `Ghost.init`. The base verdicts' holder is `RepCachesFailed.baseHolder`;
- the cached context is well formed and has progressed from `s`'s (`ContextProgress`), and the input is not poisoned.
`BlockStageInv.failCore` projects it onto `IndFailCore s k g ctr cur`, which is what a refusing stage hands to the frames. Acceptance at S7 takes the entry `Rep` and the installed-row witness for the positive clauses of `Rep` (rows denoted in both directions, the package holder, the jobs); the invariant does not rebuild them.

Inside `with_saved_decls` (N3), `BlockStageInvDuringSave s₀ s saved k g ctr s₁ ds cur checks` replaces the physical core by the during-save one (`RepPhysFailedDuringSave`, which carries the save mode the declaration-map borrow chose), adds the save journal (`EnvJournaledDuringSave`) and the outer fields untouched since the save at `s₁`, and keeps the same semantic handoff. The cached context stays well formed (`CachedContextOK`); its progress from the block's entry and `transaction_failed` are left out: `guarded` sets the flag and a spelling insertion may refresh the context inside the save. Its `failCore` projects onto `IndFailCoreDuringSave`.

The stage rows are: after S3, or after N5's `declare_inductives`, the formers as `Kind::Inductive` rows with no constructor or recursor row present; after `declare_constructors`, the constructors as well; inside `with_saved_decls`, the expanded block's rows, which the `Ok` return removes (1.5). Each checker stage starts from `stage_store` (1.4): values are kept only for the same context generation, and a row inserted at a spelling refreshes the context (`insert_decl_arc`, `parse.rs:2856-2863`). The one carried local context is `Checker::continuing` (`check.rs:197-219`): S4 continues S2's locals and S5 continues S4's, which is why the `params` of S2 are the `P` of S4. The generator of S6 starts a fresh local context (`:1297-1304`), so `genP` are other locals than `P`.

**The zero-rank template run holds names outside the table.** `Nested::new_template` names its auxiliaries by ids counted down from `u32::MAX` (`inductive.rs:2376-2384, 2432-2442`), which no row and no entry of the name table has, and `replace_ctors` stores constants with them in `input.t`. Between that and the rewind at `:2513` the clause `TermNamesIn` of part 1 is false, while `tmpl.bind` and the next group's `new_template` (whose `param_locals` runs the engine) still execute. The frames of N4 inside `check_zero_rank_inner` therefore use only the name-blind half of the engine frame (`EngineTermsPhysOK`, [stateful-layer-frame.md](stateful-layer-frame.md) §3): `TermsPhysOK`, the handle bounds and `TermsPrefix`, none of which mentions a name. The rewind restores the arenas of the state before the run exactly, and with them `TermNamesIn`, on `Ok` and on `Err`; the run's store is local and dropped, and an error it returns is not imported into any input. In Lean the span is a separate name-blind predicate private to the rewind proof (term prefix, kept metadata `TermsMetaKept`, `TermsPhysOK`, the scratch store's terms, nothing but the term store changed), and `check_zero_rank_restores_stage` concludes `cur' = { cur with t := cur'.t }`, the arenas equal in both directions, and `BlockStageInv` again, from the nested state's term bounds, distinct mapping keys and the result level of N1–N3.

At reservation, use the loop’s name-key equation for each primary recursor: its key has the corresponding former as parent and the component `rec`. With distinct formers and compact interning disabled, `reserved_recursor_names_nodup` gives distinct primary recursor handles. For a stage that installs a list of rows with distinct names, `foldl_update_nodup_get` gives the lookup of each member in the resulting map. Use `stage_store_generation` when handing a checker its store. At recursor generation, `recursor_declarations_counts` supplies `CountsBelow` for the generated rows; carry those bounds through `restore_recursors_counts` on the nested route. During auxiliary construction, use the frames of `instantiate_params` and `bind` at their calls inside `add_auxiliary_ctor` and retain the context and generation changes allowed by §1.5.

At each accepted safe block stage, including inside the declaration save, the exact stage rows satisfy `EnvOK` at `Context::LIVE`. This fact comes from the entry representation, follows term and name growth and the `RowOK` of each installed row, and supplies the environment invariant at the captured context through `input_context_envOK`. The latter reads the current cache, name-map totality from unpacked storage, and the idle spelling route. Inside the save, carry the idle view and empty local routing map through the preserved views and rebuild the route at the current input. On successful restore, transport the original environment's invariant through the retained term and name growth and the restored declaration lookups with `EnvOK.restored`.

| Stage | Supplies to the next stage |
| --- | --- |
| S0 | Successful `check_block_closed` gives closed types for the original formers and constructors. |
| S2 | Consumes closed former types and exact lookup absence of the expanded former handles. Full inference of each original type resolves every constant and projection owner, including binder domains and cached inference. This excludes references to the primary or private formers and leaves the host reading independent of its private spellings. On the saved route, the host reading waits for the cone evidence. The successful type-former and parameter-domain checks give the result and index level bounds, strictly increasing parameter indices, and `LocalsIn` for every returned local. |
| S3 | Closed former types and the S2 level bounds give `RowOK` for the installed former rows. Arena growth carries constructor closedness and the S2 local-handle bounds into S4. |
| S4 | Consumes closed constructor types, the former result bound and the continuing local-handle bounds. The recorded local slots and increasing parameter indices give the incoming `OpenedRun` and `ValueFree`. For each accepted constructor, `CtorCert` identifies its field count as the opened run length minus the parameter count. The run's strictly increasing U32 local indices bound its length by $2^{32}$. Use this bound for constructor insertion. The checker frame gives the all-locals bound for S5. In saved mode, the model layout and expanded host readings use N1's cone evidence and N5's exclusion of ordinary heads that alias auxiliary names. Registered private heads resolve through the expanded family roles. |
| S5 | Consumes the all-locals bound and the parameter and result denotations. The parameter denotations give free nodes and their local type slots for `VarOK`. The optional universe allocation preserves the live rows and supplies the elimination level. |
| S6 | The generator supplies closed types and rule right-hand sides. Insert the rule-free recursors and use `install_rules_ok` for the checked full rows. |
| N1 | The nested preparation keeps the expanded former and constructor types closed. Each private head is in registry scope and denotes its actual auxiliary former, whose handle is distinct from the original formers and absent from the entry's row map. Original former handles are absent as well. Conditional on the seed references, copy, substitution, replacement and binding trace ordinary heads, including projection owners, to submitted syntax or predecessor rows in the entry cone. The captured spellings supply the predecessor rows needed by literals. |
| N2 | `set_nested_count` leaves the type and name handles fixed. `recursor_names` grows the name tables. The expanded closedness, registry scope, exact former absence and conditional cone provenance carry to N3. |
| N3 | The save starts with the same declaration reads, including absence of the expanded former handles. The expanded run supplies the physical S2–S6 facts at its own rows. The model layout and expanded readings can use the seed references and the public constructor replay after restore. The restore recovers the original live rows over the grown arenas and carries the private spelling witnesses to N5. |
| N5 | Consumes closed original types and N3's level denotations. The original constructor telescope check supplies the field-count bound by the S4 argument. Its full inference runs after restore with only the original formers installed, so every submitted constructor constant and projection owner resolves without the auxiliary families. This excludes aliases of their private spellings throughout the submitted constructor types. The new former and constructor rows extend the live invariant. |
| N6 | N3 supplies the closed restored types and right-hand sides through `restore_recursors_ok`. Its `RowOK` facts grow with the arenas to N6, which inserts the rule-free rows and installs the checked rules. |
| S7 | The metadata update and validation carry the live environment invariant into the returned representation. |

### 2.5 The evidence at every host

`Checks` asks `BlockCheckEv P (b.rename ν) (rs.map (·.rename ν))` at every host `(P, ν)` of the cone with `RecStable ν rs`. For a safe block, under the antecedent that the renamed row names are unbound at `P`:

1. *Layout.* `blockLayoutPos_hosts` carries `BlockLayoutPos (logical k.entries) b syn rs` to `P.rows` at `syn' := (syn.keep inCone).rename ν`, so the evidence is built at `syn'`.
2. *Evidence.* `BlockEv P (b.rename ν) syn'` is built from one ghost log of the run: each engine result of S2, S4, S5, N3 and N5 with its form and footprint. `Layered/Nbe`'s soundness holds for every logical world that agrees with the run's physical world on the footprint, and a logical world holds no names. For a host, the logical world is `P.E` with the map "kernel name id ↦ `P.ρ.coord (ν.f n)` for the model name `n` the id denotes"; agreement on the footprint is `Hosts P ν (cone …)` with `Rep`'s row denotation, `ν.fixed` for the spelled names, and `HolderOK` for the verdicts. Each logged result is then a judgment in `P.E`.
3. *The three worlds.* A stage runs in the environment with the stage rows, not in `P.E`. Per host, the physical world after the formers are declared agrees with the family-axiom world `fe.pubEnv` (primaries only; N5) or `fe.expEnv` (primaries and auxiliaries; S4, S5, N3), under the names `primNames` and `priv`. A former row without constructor or recursor rows is used by the engine only as a constant of its type: it is weak-head normal (`check.rs:431-455`) and no ι-rule fires without a recursor row, which is what an axiom of that type is. On the nested route the auxiliaries are real interned names in the kernel (`auxiliary_name`, `:3118`) and go to `priv a`, chosen by `exists_fresh_names (P.rows.map (·.name) ++ blockRowNames …)`.

```lean
theorem stage_world_agrees (hmid : Mid s stage cur checks) (hhost : Hosts P ν (cone sp k.entries d rs)) :
    WorldAgreesC (stageWorld cur) g (footprintOf stage) (logicalOf P ν fe stage priv)
```

`sp` is the spelled names resolved in the context at entry, fixed before any row of the block is installed.

### 2.6 Unsafe blocks

`BlockUnsafeLayout` has no lookups and `BlockCheckEv` is vacuous. The run is the same code with `unsafe_ = true`: `check_ctor` classifies fields by `recursive_argument` (`:536-554`), which uses the engine's `whnf`, and nothing of its result enters the layout. Owed: the row positions, kinds and flags, the recursor names `T.rec` and `T₀.rec_{a+1}`, the count `nst` (`Nested.mapping.len()`, and `0` on the flat route), and `ReservedOK`, which refuses every reserved name for an unsafe row. No `BlockSyn` is built.

The header checks each former and constructor against the first former’s unsafe flag. At a successful `generate_inner`, apply `generate_inner_flags` with that common flag and the input declaration lookups. Its `WritesU` conclusion says that every resulting row is either the very same row at the same input key or has the common flag. Freshness excludes the first alternative for new block rows. The constructor and recursor declaration lemmas give the flags of the generated members, and `install_inductive_metadata_flags` carries the result through metadata installation. The nested case also needs the flag of each restored row, and both routes need the independent positions and kinds required by `BlockUnsafeLayout`.

### 2.7 What this milestone needs changed in milestone 1c

**The former's telescope.** `GenSortOfT` with `TeleOpensT` (`Model/Inductive/Generate.lean:35-39, 258-262` on `origin/model-m1c` `f745a67175`) is not what the kernel does, in three ways:

- It strips gadgets from every parameter and index domain before making the local (`type_former_telescope :1658, :1681`, `binder_locals :1701`, `index_locals :1724`, `param_locals :2282`), while `TeleOpensT.peel` records the domain as written. A former `Π (α : outParam (Type u)), …` has the generator binder `Type u`; every class with an `outParam` parameter is such a block.
- Where the remaining type is not syntactically a Π it calls `Checker::whnf` (`:1652, :1685, :1700, :1720`; `check.rs:392-411`), which evaluates with the full engine and returns a read-back term certified by conversion only (`certify`, `check.rs:413-427`). `ExposeStepT` allows β, ζ and δ source steps.
- The generator's parameters come from the first former (`binder_locals` on `inds[0]`, `:1351`). A later former's parameter domains are compared with them by conversion (`:1663-1670`), so they need not be the same trees.

The theory reads little of the clause (measured, `git grep` on `origin/model-m1c`): that the binders are images under `toGen` (`RecRows.lean:954, 973`, `Hosts.lean:4793, 4815`), and that a former built from `.pi`, `.sort` and variables alone has binders of the same kind (`Corresp.lean:1691`, used at the first former). The typed tie between the binders and `fe.params`, `fe.indices` is `FormerReadsT`. The replacement:

```lean
/-- The syntactic cases of `is_whnf` that need no row (`check.rs:431-455`). -/
def OpenTermH.isWhnfShape : OpenTermH Hd → Bool
  | .pi _ _ | .lam _ _ | .sort _ | .free _ | .bound _ | .natLit _ | .strLit _ => true
  | _ => false

/-- The kernel's opening of a former. A Π is peeled; its binder's type is the domain stripped of
gadgets, of which the layout keeps only that a domain built from `.pi`, `.sort` and variables is
unchanged. A term of another shape may be replaced by the weak head normal form the engine certified,
about which the layout says nothing. -/
inductive FormerOpensT : OpenTerm → List OpenBinderT → OpenTerm → Prop where
  | done {x} : FormerOpensT x [] x
  | reduce {x y bs z} : x.isWhnfShape = false → FormerOpensT y bs z → FormerOpensT x bs z
  | peel {A A' B i bs z} : (A.Simple → A' = A) →
      FormerOpensT (B.substOne (.free i) 0) bs z →
      FormerOpensT (.pi A B) ((i, A') :: bs) z

def GenSortOfT {k : Nat} (isFirst : Bool)
    (genP : List (OpenBinderH GenHead)) (former : OpenTerm) (s : GenSortT k) : Prop :=
  ∃ (P' idx : List OpenBinderT) (l : ULevel),
    P'.map Prod.fst = genP.map Prod.fst ∧
    (isFirst = true → P'.map OpenBinderT.toGen = genP) ∧
    idx.map OpenBinderT.toGen = s.indices ∧
    FormerOpensT former (P' ++ idx) (.sort l)
```

`GenRestoreOK` calls it with `isFirst := (j.val == 0)`. It has no row lookup and no gadget list, so it commutes with a renaming and with `syn.keep` as it stands; a peel stated with `UnannotatesT` would not, because the pruned gadget lists of `syn.keep` need the names of the domain in the cone, and nothing constrains the term after a `reduce`. `teleOpensT_simple_binders` keeps its statement: `reduce` cannot start from a term built from `.pi`, `.sort` and variables, and a peel leaves such a domain unchanged. On the kernel's side the peel's condition holds because `unannotated` changes only an application (`:615-624`). At a later former the ids of `P'` are the generator's, because `instantiate_pis` substitutes the generator's parameter locals (`:1709-1714`, `:1737`). The trunk's flat refinement avoided this clause with the coverage restriction `FormersLiteral` (`L/Check/InductiveObligations.lean:154`), which this route does not keep.

**Transport over a row list.** Milestone 6's `rowsOf_rename` carries the layout to `logical before'`, which is not a `Pred`'s rows when entries are unchecked. `blockLayoutPos_hosts` (`Model/Inductive/Hosts.lean:5748`) is therefore stated for a row list `rows'` with `∀ r ∈ cone sp before (.inductive b.params b.types) rs, r.rename ν ∈ rows'`, and the `Pred` form is its corollary.

### 2.8 Size

| Part | Fable | Astra |
|---|---|---|
| Wrapper (section 1) | 400–800 | 500–900 |
| Flat route (S0 to S7) | 3,500–6,500 | 3,500–6,000 |
| Nested route (N1 to N6) | 4,500–8,500 | 4,500–8,000 |
| Evidence at every host (2.5) | 1,200–2,500 | 1,000–2,000 |

Basis of Fable's ranges: the trunk files named in 2.2 total about 30,000 lines for the session-line statements; the stage bodies are reusable, and the frames on refused runs, `CacheTracked` and the cut bookkeeping are not needed. Basis of Astra's ranges (total 9,500–16,900): wrapper adds `Equal` DAG soundness for `identical_redeclaration`, `take_package_store`/`stage_store`/`return_package_verdicts`, `with_saved_decls` dual-path, and the `IndFailCore` mutator chain; flat and nested routes reuse the trunk stage bodies while adding `may_have_nested_false`, `ContainerCatalogueT` closure, `group_order`, `check_zero_rank`, and making `check_all_restored`/`check_computation_rules` physical-only; host evidence reuses `Layered/Nbe`'s `WorldAgreesC` across the three worlds `P.E`, `fe.pubEnv`, `fe.expEnv`.

### 2.9 The names in the installed rows (`RefsInCone`)

`K.Step.declareNow` asks, for a safe block, `RefsInCone sp k.entries d rs` ([stateful-layer-m1a.md](stateful-layer-m1a.md)): a name a row of the block refers to is a row of the block, a name `d` mentions, a name of `sp`, or the name of a row of `cone sp k.entries d []`. The layout cannot give this: `FormerOpensT.reduce` and `peel` leave the reduced telescope free, and it reaches the recursor rows through `GenSortOfT` and `InstalledPackageT`. The stage log of §2.5 records the engine results. The proof must track the origin of each surviving name through those results and the generator.

```lean
theorem add_typed_refs_in_cone
    (hrep : Rep s k g ctr) (hok : add_typed s block = ok (.Ok (), s'))
    (hden : DenotesInductiveBlock s block b)
    (hsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true)
    (hrows : InstalledBlockRows s' k rs g g') :
    RefsInCone (blockEntrySpellings k) k.entries (.inductive b.params b.types) rs
```

`blockEntrySpellings k` is the canonical list of spellings at S0. `InstalledBlockRows` relates `rs` to the fresh public rows of the successful result by row denotation and the final row table. The route and metadata witnesses supply this correspondence independently of the flag and cone proofs.

1. *Formers and constructors.* Their types are the submitted ones (`SigEq`), so a name in them is in `d.mentions`; their kinds name rows of the block (`ctors`, `all`, `ind`).
2. *Physical footprints.* The `RecursorDependencyWalkSound` statement gives a direct hit or a physical path from a submitted former or constructor through the dependency worklist. Separately, `footprintClosed` uses `GenKnownMatch` and an engine `Derives` judgment to put names of the output in `CFootprint W g K`, the closure of the inputs and context spellings under physical `CRowEdge` edges. Passing from this closure to the model cone requires tracing the rows that contribute surviving names. Each predecessor on the resulting logical path must have both flags clear. The path can cross a pending row, since `logical k.entries` filters by the two flags independently of `Entry.checked`. The stage argument carries the path across the arena extensions and spelling refreshes in §2.4. The inputs are terms of the block, earlier outputs and stage heads. Entry spellings come from S0, and a refresh can add stage heads, including private auxiliaries during nested generation. [Engine footprint](../../kernel/verification/refinement/layered/Layered/Nbe/Sound/PreLemmas.lean) · [Physical row edges](../../kernel/verification/refinement/layered/Layered/Nbe/CTermNames.lean) · [Logical rows](../../kernel/verification/refinement/theory/Model/Syntax.lean)
3. *Reductions outside the engine.* `expose_head` (`inductive.rs:492-519`) does β, ζ and δ steps only; a δ step reads a safe definition row, which is a `Row.refs` edge from a name the term already has. It runs on the checker's term store, so each safe, non-partial definition it can unfold needs its logical row denoted at those terms. For a definition declared before the call that is its row denotation at the input, carried along the checker's extension of the arenas. The block's own stage rows, auxiliary ones included, are formers and constructors by the stage classification, and a δ step unfolds none of them. That the checker's context is not live is a separate condition of the engine's closure invariant and plays no part in the denotation. `unannotated`, `subst`, `instantiate_levels` and `abstract_free` add no constant.
4. *Nested occurrences.* A registry entry's container is the head of an occurrence in a constructor type after `expose_head`, so its former row is reached; its constructor rows are reached from the former (`ctors`), and their types by a further edge. The expanded roots are those types instantiated at the entry's abstracted parameters.
5. *Generation and restoration.* A pure lemma on the model's generator: every constant of `GenerateViewsT syn.genP syn.genSorts …` is a family, constructor or recursor head of the package or a constant of `syn.genP` or `syn.genSorts`; `RestoreViewsT` sends a private head to a row name of the block or to a constructor name of its container (`ctorNames`, read from the container's former row in `GenRestoreOK`), and `toMemberT?` succeeds only when no private head is left. `InstalledPackageT` relates the installed rows to the restored ones up to levels, so they have the same constants.

The two Lean lemmas are `block_installed_syntax_safe_refs` and `block_installed_refs_in_cone` in `Layered/Stateful/BlockFootprint.lean`. The provenance lemma concludes `RefsInCone sp k.entries d rs` directly. Its four alternatives use an installed block head, a submitted mention, an S0 spelling, or a row in `cone sp k.entries d []`. The path characterization of the fourth alternative follows separately by reading the iterations of `coneStep`, which expand only rows of `logical k.entries`. [Model cone](../../kernel/verification/refinement/theory/Model/Host.lean) · [Declare step](../../kernel/verification/refinement/theory/Model/Step.lean)

The flag proof follows full inference over the installed syntax. `type_former_telescope` checks the reduced domains with `infer_sort(a, true)` or `checked_local`. The generator checks reopened binder domains, `check_ctor` checks the constructor type and field domains, and `minor_premise` checks the assembled premise. `recursor_rules_preserve_types` checks each final recursor type, including those with no rules, and `RecursorApp.check_rule` checks the application containing the stored RHS. The nested route also checks the restored type and RHSs in `restored_types`. At the five explicit calls to `Checker::whnf` in `inductive.rs` (lines 545, 1652, 1685, 1720, 2117), the checker runs `reduce` and then `certify` (`check.rs:392-426`). For a changed reduct `certify` runs `infer_sort(e, true)`, `infer_sort(w, true)` and `defeq(e, w)` in the checker's mode; that certification is evidence used in (i). When the reduct equals its input the input's evidence carries over. `expose_head` (defined at `inductive.rs:492`, called at `:454`) is a separate, uncertified syntactic step at the head: β of a head lambda, ζ of a head `let`, or δ of a definition with both flags clear, with no ι and nothing under a binder; the binder domains it exposes are then checked by `checked_local`. The passage from this evidence to all installed syntax remains to be proved, and the origin of each surviving name (ii) is a separate argument. Full inference reaches `check_constant` or the checking branch of `projection_type`, and both test `unsafe_` and `partial`. A constant-inference cache hit reuses the test only at the same scope stamp. `ConstInferOK` and `ScopeStoreOK` relate that stamp to the tested flags. The unfolded-value cache has its own body provenance in `CacheOK.unfolded`. The recursors' references come from the accepted `check_computation_rules` of S6 and N6: each recursor is checked by a fresh checker at its own flag, and `computation_rules_safe_heads` reads, at every constant head and projection owner of a safe recursor's type and rule right-hand sides, a row with both flags clear. [Inductive checker](../../kernel/src/inductive.rs) · [Engine](../../kernel/src/nbe.rs) · [Scope invariants](../../kernel/verification/refinement/layered/Layered/Nbe/Physical/Inv.lean) · [Unfolded-value invariant](../../kernel/verification/refinement/layered/Layered/Nbe/Physical/CacheOK.lean)

For provenance, a δ step has the body edge `Kind.refs (.definition v _) = v.mentions`. An ι step uses the earlier recursor's rule RHS and constructor edges. `RulesOK` retains evaluation of the keyed RHS on a cache hit. The lookup in the current recursor supplies rule membership, and the generation argument supplies the logical path to that recursor. K and structure η use the recursor-to-former and former-to-constructor edges, with structure η retaining the former as the projection owner. Generation reads back reduced source domains. K and η can also copy parameters from a major premise’s inferred type into a term consumed by a rule. If one of these parameters survives, follow its type computation. A contributing predecessor constant must be on the logical path, with `Row.type` supplying the signature edge. Projection reduction selects a constructor argument or retains the owner and subject. A quotient step applies the existing eliminator function to the representative from its major premise and the remaining arguments. Literal expansion and native results use the corresponding spellings. The proof must establish that any earlier row furnishing a new emitted reference has a logical path; the evaluator can inspect rows during reduction before the full-inference walk tests the surviving names. [Engine](../../kernel/src/nbe.rs) · [Model reference edges](../../kernel/verification/refinement/theory/Model/Host.lean)

The following typed-declaration fixtures leave the alias pending and inspect the recursor at the block's declare result. The dependent example uses a safe `Index : Type → Type → Type`.

| Fixture | Unsafe or partial `Exotic` | Safe `Exotic` |
| --- | --- | --- |
| `FormerTy := Exotic → Type` | Block refused, no recursor | Block accepted, recursor type mentions `Family` and `Exotic` |
| `FormerTy := (fun A : Type => A → Type) Exotic` | Block refused, no recursor | Block accepted, recursor type mentions `Family` and `Exotic` |
| `FormerTy := (fun E : Type => (A : Type) → Index A E → Type) Exotic` | Block refused, no recursor | Block accepted, recursor type mentions `Family`, `Exotic`, and `Index` |
| `FieldTy := Exotic`, `Family.mk : FieldTy → Family` | Block accepted, then `flush` refuses `FieldTy` | Block accepted and `flush` succeeds |

In the first three fixtures, the safe block's submitted former type is `FormerTy`. The unsafe and partial variants both reach `check_constant` when `type_former_telescope` checks the exposed index domain. In the safe variants `Family` is an installed block head, and the extra names `Exotic` and, where present, `Index` have cone paths through the pending definition's body. All three safe variants flush successfully. In the constructor-field fixture, all three recursor types and rule RHSs mention `Family`, `Family.mk`, and `FieldTy`. The first two are block heads, and `FieldTy` is a submitted mention. The later refusal of the pending alias in the flagged variants is a separate step.

The following runs exercise unsafe recursor and structure cases. In the recursor rows `U` is unsafe with `leaf : U` and `mk : (C → U) → U`, where `C := Nat`, unless the row says otherwise; the generated rule RHS for `mk` mentions `C` in the domain of its induction-hypothesis lambda. Each run declares a pending safe `FormerTy` and then the safe block `Family : FormerTy`.

| `FormerTy` | Block's declare |
|---|---|
| `U.rec (fun _ => Type 1) Type (fun f ih => Pred ih → Type) (U.mk (fun _ => U.leaf))`, also with the induction hypothesis applied inside `Pred` | Refused, unsafe `U.rec` |
| `U.rec … (fun f ih => (x : Nat) → ih x) (U.mk …)`, the hypothesis applied at the head under a binder | Refused, unsafe `U.rec` |
| `mk : (C → D → U) → U`, minor `fun f ih => Pred (ih c0) → Type` | Refused, unsafe `U.rec` |
| Unsafe structure `S` with a field of type `C`, pending safe `axiom s0 : S`, `S.rec (fun _ => Type 1) (fun a => Pred a → Type) s0` | Refused, naming the unsafe `S` (the projection-owner test prints the owner's name, `nbe.rs:5209-5215`) |
| `U.rec (fun _ => Type 1) (Nat → Type) (fun f ih => Type) U.leaf` | Accepted; the recursor type mentions `Family` and `Nat`; `flush` later refuses `FormerTy` |

In the refused `U.rec` rows the diagnostic names `U.rec`, and in the structure row it names `S`; an exact rejection site needs separate evidence. These refusals are consistent with read-back, which goes under binders with eager β but fires δ and ι only in `weak_head`, leaving an induction-hypothesis lambda with `U.rec` at the head of its body. The last row shows that an unsafe ι at the head can fire in an accepted declare: the name `Nat` it leaves comes from the redex's arguments, and it has a cone path through the pending body of `FormerTy`, not through the row of the recursor that reduced, and here also an S0 spelling, since its logical row is installed; the alternatives of `RefsInCone` can overlap. The general claim about the references a selected rule RHS contributes remains open. The runs are on the kernel at `d6ad1657d3`.

Size: 600 to 1,100 lines, most of it item 5.
