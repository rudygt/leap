# Stateful layer: part 1 (physical half) and the pure physical `Engine` frame lemma

This file is the second half of the Milestone 2 paper plan of the [stateful layer plan](stateful-layer-plan.md) (paired with [stateful-layer-rep.md](stateful-layer-rep.md), which gives parts 2 to 4 of `Rep` and `RepFailed`). It contains:
1. **Findings at the top (§0):** the three Rust-verified facts at frozen `origin/main` `5871502385` (`kernel/` = `fd7185ea7f`) that determine the exact minimal premises of the pure physical `Engine` frame lemma (where Rust checks handles itself and where a purely syntactic range invariant is required).
2. **Part 1, physical half (§1):** exact Lean text of `RepPhys`, `RepPhysFailed`, `TermsPhysOK`, `TermNamesIn`, `EnvNamesIn`, handle-to-tree denotation (`StructLevel`, `StructExpr`, `DenotesName`, `DenotesLevel`, `DenotesTerm`), the agreed interface `ArenasExtend` and `Denotes.mono` / `Denotes.restrict`, and the growth/rewind lemmas.
3. **Exhaustive term-store operation inventory (§2):** every term-store mutator called by `nbe::Engine`, `nbe::diagnostic`, `check::Checker`, and `error::Error::import`, with the exact Rust lines that check its arguments and its named Lean frame lemma.
4. **Paper proof of the pure physical `Engine` & `Checker` frame lemma (§3):** down to named lemmas, for **every outcome** (including panic-free `Err` runs and non-poisoning refused queries), with **no** premise on `EnvOK`, `StoreInv`, or `Context` resolution semantics.
5. **Worker forks (§4):** the same lemma on a worker's fork (`base_len > 0`) and its exact role in Milestone 4 (`Error::attach` → `Error::import`).

Existing Lean definitions and theorems are cited with their file and line on proof trunk `4a07cef17c` under `kernel/verification/refinement/`. Rust references are to the frozen `kernel/src` at `fd7185ea7f` (where `Store::for_context` at `nbe.rs:878-885` checks `generation.is_some_and(|g| g != context.generation)`).

State and Lean location: [stateful-layer-plan.md](stateful-layer-plan.md) §4.

---

## 0. Findings (where handle checks stop, and the exact minimal premises)

1. **Finding F1 — Core evaluation already preserves `out.t = en.t` unconditionally; all `Engine` term-store writes live in `export_level`, `quote`/`read_back`, `diagnostic::verdict` (the `Err` path), and `native::verify`.**
   - Every function in the core NbE evaluator mutual fixpoint (`Proof.Core.functions`: `eval`, `whnf`, `infer`, `conv`, `apply`, `project`, `iota`, `unfold`, `value_type`, `is_prop_type`, `conv_types`, `sort_level`, `check_telescope`, `check_value`, etc.) never mutates `en.t`: `Layered/Nbe/Physical/EngineTermsFrame.lean:672-707` already proves `evaluator_keeps_terms` (`output.t = input.t` with **zero premises**). Because `evaluator_keeps_terms` is `private` with two public projections (`engine_infer_terms_frame`, `engine_whnf_terms_frame`, `:692-703`), Milestone 2 exposes one 3-line public projection via `terms_from_core` per core function used (`eval`, `conv_types`, `sort_level`, `lam_domain`, `apply`, `instantiate`, `ty_value`, `fresh`, `check_telescope`, `check_value`, `is_level_zero`).
   - The only term-store mutators in `nbe.rs` (outside `#[cfg(test)]`) are `Engine::export_level` (`nbe.rs:3096-3105`, calling `self.t.level`) and `Engine::quote` / `Engine::read_back` (`nbe.rs:6582-6641, 6859-6862`, calling `export_level`, `t.node`, `t.constant`, `t.app`).
   - **Critical for the `Err` path:** every public/crate `Engine` entry point (`check_decl_type` `:6655`, `check_decl_value` `:6739`, `is_level_zero` `:6803`, `eval_term` `:6808`, `infer_term` `:6814`, `level_of_sort` `:6834`, `is_sort_zero` `:6840`, `weak_head` `:6847`, `types_agree` `:6853`, `read_back` `:6859`) returns `nbe::Result<T> = Result<T, Fail>` (`nbe.rs:36-38`, storing the `Failure` payload in `Engine::failure` at `:1367`) and ends with `diagnostic::verdict(self, r)` (`nbe/diagnostic.rs:349-367`, except `is_level_zero` which returns `bool` directly without touching `t`). On `Err(Fail)` (when `wanted` is `None`), `verdict` calls `engine.take_failure()` (`nbe.rs:2060`) → `exception` → `build_diagnostic` → `diagnostic_term` / `diagnostic_expr` (`nbe/diagnostic.rs:143-347`) and `engine.quote`, which additionally call `engine.t.instantiate_levels` (`:176`) and `engine.t.subst_many` (`:178`). By contrast, `error.attach(&mut engine.t, engine.env)` (`nbe/diagnostic.rs:363`, `error.rs:240-298, 347`) auto-reborrows `&Terms` immutably (reading through `terms.unpack(e)` at `error.rs:274`) and writes only into a fresh private `Terms::new()`, so `attach` leaves `engine.t` untouched.
   - **Native authorization (`native::authorized` / `verify`, `native.rs:134-207`):** called from `parse/query.rs:84`, `check.rs:50`, and `parse.rs` (`record`), outside `Engine`/`Checker`. `verify` constructs `Engine::without_native` (`nbe.rs:1959`) on `std::mem::take(t)`, builds schema terms directly on `verifier.en.t` (`native.rs:201, 450-509, 1996`), and then calls `t.rewind(checkpoint)` (`:205`) to restore the original arena lengths — handled in Step 6 (`native_authorized_phys_frame`).

2. **Finding F2 — `StoreOK ∧ LevelArenaWF ∧ InstOK` needs one 1-line syntactic store premise (`StoreStrIn`), not `StoreInv`.**
   - `Storage` (`scope_backend.rs:592-613`) holds 16-byte `PackedNode` records (`packed`) with side arenas `extra`, `level_args`, `wide_masks`, `nats`, `strs`, and `free_bounds` (plus `free_tail` / `free_tail_base` for unfrozen saturated nodes), read through `Storage::unpack` (`:1266`), `Storage::view_node` (`:1306`), and `Storage::meta_at` (`:1378`). `Storage::construct` (`scope_backend.rs:2516-2522`) checks `levels_before(&node, levels.len())` (`:2517`), and `Storage::node` checks `children_before(&node, self.packed.len())` and indexes `meta_at` (panicking on out-of-bounds). `verified_level_store::intern` (`verified_level_store.rs:23-43`) checks `fits(node, length)` (`:15`, called at `:25`). Therefore `t.node`, `t.level`, `t.constant`, `t.app`, `t.apps`, `t.free_variable`, `t.abstract_free`, and `t.abstract_range` can never corrupt `StoreOK ∧ LevelArenaWF ∧ InstOK` on a bad handle: a bad handle returns `None`/panics (`Result.fail`) before mutation.
   - **Unchecked boundary 1 (`Val::Str(e)` → `subst_many`):** `Engine::quote` returns `Ok(e)` directly on `Val::Str(e)` (`nbe.rs:6590`) without checking `e < en.t.node_len()`. In `diagnostic_expr` (`nbe/diagnostic.rs:156, 162, 178`), quoted values are pushed into `values` and passed to `engine.t.subst_many(e, &values)`. `Storage::set_arguments` (`scope_backend.rs:1879-1885`) writes `self.values = values` **without** checking that every element of `values` is `< self.packed.len()`. An out-of-range `Val::Str(e)` could therefore break `StoreOK.values` (`ValuesOK`, `Layered/Terms/Store.lean:85-86`) even if `subst_many` never indexes that slot.
     - **Minimal syntactic premise:** `StoreStrIn en.s en.t.scope` (`∀ v e, en.s.vals[v] = Val::Str(e) → e.val < arenaLen en.t.scope.packed`). This holds trivially for `Store::default()`, requires zero `StoreInv`, and is preserved by every `Engine` method because `Val::Str(e)` is constructed only at `nbe.rs:3380` when evaluating `Node::Str(_)` at an existing cell `e < t.node_len()`.
   - **Unchecked boundary 2 (`Terms::instantiate_levels`):** `Terms::instantiate_levels(e, &params, &levels)` (`term.rs:350-420`) stores `levels` into `self.instance_levels` without checking unused elements of `levels`, while `InstOK` (`Layered/Check/InstantiationInvariant.lean:63-65`) requires `List.Forall₂ (LvlEval (arenaCell t.u.levels)) t.instance_levels.val vals`. In `diagnostic_expr` (`nbe/diagnostic.rs:173-176`), every element of `levels` is first returned by `engine.export_level(*level)`, which guarantees `l.val < arenaLen t.u.levels` and hence `LvlEval` under `LevelArenaWF` — so `diagnostic_expr` needs no extra premise. Direct callers of `instantiate_levels` (in `inductive.rs` and `quotient.rs`) pass handles already in `t.u.levels`, matching `instantiate_levels_ok` (`Layered/Check/Instantiate.lean:1080-1088`).
   - **Unchecked boundary 3 (`Checker` locals):** `Checker::bind` (`check.rs:281-316`) and `Checker::telescope` (`:322-338`) pass `self.en.locals[i].0` and `values` into `abstract_range`/`node`/`subst_many`, so `EnginePhysOK` includes `LocalsIn en.locals en.t.scope` (every local's type and optional value handle is `< arenaLen en.t.scope.packed`).

3. **Finding F3 — `TermNamesIn` is unchecked by internal builders (`t.node`, `t.level`), so preserving it requires purely syntactic name-range and physical-table invariants (`StoreNamesIn`, `EnvRows`, `EnvNamesIn`, `NameKeysOK`, `KnownNamesIn`, `ContextNamesIn`, `ParamsNamesIn`), with zero `EnvOK`/`StoreInv` premises.**
   - Only the public builders `Input::level` (`parse.rs:787-792`) and `Input::node` (`:794-799`) assert `(name as usize) < self.name_count()`. Internal calls to `t.level` (`Univ::Param(p)`), `t.node` (`Node::Const(n, _)`, `Node::Proj(n, _, _)`), and `t.constant` do **not** check `name < env.names.len()`.
   - Every `Name` inserted into `en.t` by `Engine`, `nbe::diagnostic`, `Checker`, or `native::Verifier` comes from one of five sources:
     1. `Engine::export_level` (`nbe.rs:3096-3105`): `Univ::Param(p)` from `en.s.u.levels[l]`.
     2. `Engine::quote` (`nbe.rs:6620-6630`): `Node::Proj(n, i, se)` and `Node::Const(n, &levels)` from `Head::Proj` / `Head::Const` in `en.s.vals`.
     3. `diagnostic_term` (`nbe/diagnostic.rs:190-193`): `Node::Proj(name, index, value)` from `DiagnosticExpr::Projection(_, name, _)`, which originated from a `Node::Proj` in `en.t.scope`.
     4. `Checker::named_const` (`check.rs:470-475`) and `Engine::known` / `Engine::new` (`nbe.rs:1210-1272, 1884-1913`): `n` comes from `en.known` (initialized via `Known::new(env, context)`), `synthetic::require(env, context, text)` (which at `Context::LIVE` reads `env.name_map().get(text)`, `synthetic.rs:99-123`!), or `env.get(n)?` (which reads `checking_cache.dense_decls` when a worker snapshot has one).
     5. `native::Verifier` (`native.rs:194-203, 450-490, 1980-2000`): `n` comes from `Known::new(env, context)`, `env.decls()`, or `Closure::of(t, env, n)` (all keys/names of `env.decls` or `env.name_map`).
   - `subst_many`, `abstract_free`, `abstract_range`, and `instantiate_levels` only copy `Name` handles already present in `t.scope` and `t.u.levels`.
   - Therefore, preserving `TermNamesIn` across every `Engine`, `Checker`, and `native::authorized` call (including live-context queries/quotients and cached worker snapshots!) requires **only** the pure physical/syntactic invariants already in `RepPhysFailed` (`EnvRows en.env rows`, `EnvNamesIn rows (arenaLen en.env.names)`, `NameKeysOK en.env`) plus `StoreNamesIn`, `KnownNamesIn en.known`, `ContextNamesIn`, and `ParamsNamesIn` — with **zero `EnvOK`, zero `StoreInv`, and zero semantic `Context` resolution**.

---

## 1. Part 1, physical half (exact Lean text)

### 1.1 Existing trunk predicates reused verbatim (`4a07cef17c`)

| Predicate | Trunk location (`kernel/verification/refinement/`) | What it states |
|---|---|---|
| `arenaLen`, `arenaCell`, `strToUTF8?`, `NameKeyDenotes` | `src/LeapRefinement/Decode.lean:28-65` | Arena length/lookup through `Arena.try_get`, exact UTF-8 decoding, structural `NameKey` decoding into `Lean.Name`. |
| `InMemoryArenaWF`, `ArenaExtends`, `RawTerm`, `RawTermDenotes` | `src/LeapRefinement/Terms/Arena.lean:37-51, 483-532` | In-memory arena well-formedness (`flat = none`), cell-preserving extension, raw syntax tree decoding. |
| `LevelArenaWF` | `src/LeapRefinement/Levels/Store.lean:24-27` | `InMemoryArenaWF L ∧ LevelArenaEarlier L ∧ arenaCell L 0 = some .Zero`. |
| `ArenasOK`, `TermStoreOK` | `layered/Layered/Terms/Meta.lean:22-47` | Ported at re-pin to packed `Storage` (`packed`, `extra`, `level_args`, `wide_masks`, `nats`, `strs`, `free_bounds`, `free_tail`, `free_tail_base`; `Storage::unpack` / `meta_at` / `view_node`): every node unpacks and decodes, exact `Meta`, non-polymorphic ⇒ closed levels, all node level handles `< arenaLen L`. |
| `FreeNamesOK`, `AbstractOK`, `SubstOK`, `BlockOK`, `ValuesOK`, `StoreOK` | `layered/Layered/Terms/Store.lean:53-95` | Full `scope_backend::Storage` invariant: `TermStoreOK` plus all five caches (`free_names`, `abstract_cache`, `subst_cache`, `block_cache`, `values`) and `TermHints.min_id` lower bound (`scope_backend.rs:618-628`). |
| `InstOK` | `layered/Layered/Check/InstantiationInvariant.lean:63-65` | `Terms.instantiated` memo agrees with `instance_params` / `instance_levels` (every `l ∈ instance_levels` satisfies `LvlEval`). |
| `NameTablesOK` | `layered/Layered/Check/InternName.lean:88-95` | Parallel `names`/`name_keys`, root `""`/`.Root` at `0`, `name_map` sound, `name_intern` inverse of `name_keys`, display texts exact. The session carries `compactNone` separately. |
| `NameKeysOK` | `layered/Layered/Session/Core.lean:21-28` | `NameTablesOK`, strict parent ordering `p.val < i`, valid UTF-8 on every `.Str`, fixed spellings mapped in `name_map`. |
| `EnvRows`, `TermClosed`, `EnvOK` | `layered/Layered/Check/EnvInvariant.lean:65-100` | `decls` lookup agrees with `rows` and optional `checking_cache`; `EnvOK` adds closedness, inductive result levels, constructor field bounds, reserved-name safety. |
| `InputUnpacked` | `layered/Layered/Check/InputPrefix.lean` | `flat = none` on all trimmed arenas/maps (`packed`, `extra`, `level_args`, `wide_masks`, `nats`, `strs`, `free_bounds`, `levels`, `map`, `names`, `name_keys`, `name_map`, `name_intern`, `decls`). |
| `TermsPrefix`, `NamesPrefix` | `layered/Layered/Session/Reach.lean:137-139`, `layered/Layered/Check/EnvTransaction.lean:140-141` | List-prefix (`<+:`) of `arenaVals` for `(packed, extra, level_args, wide_masks, nats, strs, free_bounds, u.levels)` (with `Storage::unpack` preserved on every prior node index) and `(names, name_keys)`. |

### 1.2 New Milestone 2 definitions: `TermsPhysOK`, `TermNamesIn`, `EnvNamesIn`, `RepPhys`, `RepPhysFailed`

```lean
/-- Full physical invariant of `term::Terms`, all caches included (field table §3). -/
structure TermsPhysOK (t : term.Terms) : Prop where
  store  : StoreOK t.u.levels t.scope       -- Layered/Terms/Store.lean:89
  levels : LevelArenaWF t.u.levels          -- LeapRefinement/Levels/Store.lean:24
  inst   : InstOK t                         -- Layered/Check/InstantiationInvariant.lean:63

/-- Every `Name` handle occurring in a universe level node is below `nLen`. -/
def UnivNamesIn (nLen : Nat) : level_ast.Univ → Prop
  | .Param p => p.val < nLen
  | _        => True

/-- Every `Name` handle occurring in an expression node is below `nLen`. -/
def NodeNamesIn (nLen : Nat) : expr_ast.Node → Prop
  | .Const n _  => n.val < nLen
  | .Proj n _ _ => n.val < nLen
  | _           => True

structure TermNamesIn (t : term.Terms) (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop where
  levels : ∀ i u, arenaCell t.u.levels i = some u → UnivNamesIn (arenaLen names) u
  nodes : ∀ i n, termCell t.scope i = some n → NodeNamesIn (arenaLen names) n

def DeclNamesIn (nLen : Nat) (d : env.Decl) : Prop :=
  d.«name».val < nLen ∧
  (∀ p ∈ d.params.val, p.val < nLen) ∧
  match d.kind with
  | .Inductive _ _ ctors _ _ _ all _ _ =>
      (∀ c ∈ ctors.val, c.val < nLen) ∧ (∀ a ∈ all.val, a.val < nLen)
  | .Constructor parent _ _ => parent.val < nLen
  | .Recursor _ _ _ _ rules _ ind =>
      ind.val < nLen ∧ ∀ r ∈ rules.val, r.ctor.val < nLen
  | _ => True

def EnvNamesIn (rows : U32 → Option env.Decl) (nLen : Nat) : Prop :=
  ∀ n d, rows n = some d → DeclNamesIn nLen d

def DeclHandlesIn (t : term.Terms) (d : env.Decl) : Prop :=
  d.ty.val < termLen t.scope ∧
  match d.kind with
  | .Definition vh _ => vh.val < termLen t.scope
  | .Inductive _ _ _ _ _ _ _ res idx =>
      res.val < arenaLen t.u.levels ∧ idx.val < arenaLen t.u.levels
  | .Recursor _ _ _ _ rules _ _ =>
      ∀ r ∈ rules.val, r.rhs.val < termLen t.scope
  | _ => True

def EnvHandlesIn (t : term.Terms) (rows : U32 → Option env.Decl) : Prop :=
  ∀ n d, rows n = some d → DeclHandlesIn t d

def QuotKindValid (rows : U32 → Option env.Decl) : Prop :=
  ∀ n d str, rows n = some d → d.kind = .Quot str → (quotKindOfStr? str).isSome

def Unleased (s : parse.Input) : Prop :=
  s.env.decls_ledger.holders.val = [] ∧
  s.env.names_ledger.holders.val = [] ∧
  s.env.names.leases = 0#usize ∧
  s.env.name_keys.leases = 0#usize ∧
  s.t.scope.packed.leases = 0#usize ∧
  s.t.scope.extra.leases = 0#usize ∧
  s.t.scope.level_args.leases = 0#usize ∧
  s.t.scope.wide_masks.leases = 0#usize ∧
  s.t.scope.nats.leases = 0#usize ∧
  s.t.scope.strs.leases = 0#usize ∧
  s.t.scope.free_bounds.leases = 0#usize ∧
  s.t.scope.hints.heads.leases = 0#usize ∧
  s.t.scope.hints.previous.leases = 0#usize ∧
  s.t.u.levels.leases = 0#usize ∧
  s.t.u.map.leases = 0#usize ∧
  s.env.saved_decls_undo = 0#usize

structure RepPhysFailed (s : parse.Input) (rows : U32 → Option env.Decl) : Prop where
  envRows : EnvRows s.env rows
  keys : NameKeysOK s.env
  terms : TermsPhysOK s.t
  termNames : TermNamesIn s.t s.env.names
  envNames : EnvNamesIn rows (arenaLen s.env.names)
  envHandles : EnvHandlesIn s.t rows
  quotValid : QuotKindValid rows
  unpacked : InputUnpacked s
  freshBase : s.t.scope.hints.packed = none ∧ s.t.scope.base_len = 0#usize
  hintBasesUnpacked : (alloc.sync.Arc.deref s.t.scope.hints.heads.base).flat = none ∧
    (alloc.sync.Arc.deref s.t.scope.hints.previous.base).flat = none
  compactNone : s.env.compact_name_intern = none
  unleased : Unleased s
  depsTail : MemoTailClear s.dependencies

structure RepPhys (s : parse.Input) (rows : U32 → Option env.Decl) : Prop where
  core : RepPhysFailed s rows
  partialShape : PartialShape s.env
  live : EnvOK s.t s.env synthetic.Context.LIVE rows
```

`envNames` bounds name handles stored in rows. `envHandles` bounds the expression and universe handles in those same rows. `compactNone` lets string and numeric interning use the name tables. `depsTail` prevents an unallocated dependency from reading as marked when the memo grows. At a public session boundary `freshBase` fixes the packed hints and base length, and `unleased` accounts for the outstanding saves and leases. `hintBasesUnpacked` supplies the two U32 interner bases that `Storage.find_hinted` reads when a reserved signature builds its expected type. `trim_pass` visits neither hint interner. Each producer of `RepPhysFailed` must establish the field through its own construction or preservation of the hints. A worker fork uses the base length of its own frozen prefix (§4).

*Note on `stateful-layer-rep.md`:* `RepPhys` and `RepPhysFailed` match the 2-argument interface `RepPhys s g.rows` and `RepPhysFailed s g.rows` used in `stateful-layer-rep.md:25,33,49`. `ViewsIdle s g.marks.length` takes the mark count `g.marks.length` and sits alongside `RepMarks` / `Rep` / `RepFailed` (see our cross-check note on `stateful-layer-rep.md`). In `JobOK.closed`, keeping `TermClosed s.t e` (`Check/EnvInvariant.lean:80`) is right because `Layered/Nbe` consumes `TermClosed` directly, and under `RepPhysFailed` it implies `∃ tm, DenotesTerm s e tm ∧ tm.freeBound = 0` by `DenotesTerm.total_of_wf` below.

### 1.3 Handle-to-tree denotation (`DenotesName`, `DenotesLevel`, `DenotesTerm`) and the `ArenasExtend` / `Denotes.mono` interface

These structural trees are completely handle-free and independent of `K`'s declaration/row types:

```lean
/-- Handle-free structural universe level tree (parameter names resolved to `Lean.Name`). -/
inductive StructLevel where
  | zero
  | param (name : Lean.Name)
  | succ  (a : StructLevel)
  | max   (a b : StructLevel)
  | imax  (a b : StructLevel)
  deriving DecidableEq

/-- Handle-free structural expression tree (names resolved to `Lean.Name`, levels to `StructLevel`). -/
inductive StructExpr where
  | bound  (idx : Nat)
  | free   (fv : Nat)
  | sort   (l : StructLevel)
  | const  (name : Lean.Name) (us : List StructLevel)
  | app    (f a : StructExpr)
  | lam    (ty body : StructExpr)
  | pi     (ty body : StructExpr)
  | letE   (ty val body : StructExpr)
  | proj   (structName : Lean.Name) (fieldIdx : Nat) (s : StructExpr)
  | natLit (n : Nat)
  | strLit (s : String)
  deriving DecidableEq

/-- Handle `n` denotes `nm : Lean.Name` in `s.env.name_keys`. -/
def DenotesName (s : parse.Input) (n : U32) (nm : Lean.Name) : Prop :=
  NameKeyDenotes (arenaCell s.env.name_keys) n nm           -- LeapRefinement/Decode.lean:57

/-- Handle `l` denotes `u : StructLevel` in `s.t.u.levels` and `s.env.name_keys`. -/
inductive DenotesLevel (s : parse.Input) : U32 → StructLevel → Prop where
  | zero  {l} : arenaCell s.t.u.levels l.val = some .Zero → DenotesLevel s l .zero
  | param {l p nm} : arenaCell s.t.u.levels l.val = some (.Param p) → DenotesName s p nm →
      DenotesLevel s l (.param nm)
  | succ  {l a u} : arenaCell s.t.u.levels l.val = some (.Succ a) → DenotesLevel s a u →
      DenotesLevel s l (.succ u)
  | max   {l a b u v} : arenaCell s.t.u.levels l.val = some (.Max a b) →
      DenotesLevel s a u → DenotesLevel s b v → DenotesLevel s l (.max u v)
  | imax  {l a b u v} : arenaCell s.t.u.levels l.val = some (.IMax a b) →
      DenotesLevel s a u → DenotesLevel s b v → DenotesLevel s l (.imax u v)

/-- Handle `e` denotes `tm : StructExpr` in `s.t.scope` (via `storageUnpack`), `s.t.u.levels`, and `s.env.name_keys`. -/
inductive DenotesTerm (s : parse.Input) : U32 → StructExpr → Prop where
  | bound  {e i} : storageUnpack s.t.scope e.val = some (.Bound i) → DenotesTerm s e (.bound i.val)
  | free   {e v} : storageUnpack s.t.scope e.val = some (.Free v) → DenotesTerm s e (.free v.val)
  | sort   {e l u} : storageUnpack s.t.scope e.val = some (.«Sort» l) → DenotesLevel s l u →
      DenotesTerm s e (.sort u)
  | const  {e n us nm ls} : storageUnpack s.t.scope e.val = some (.Const n us) →
      DenotesName s n nm → List.Forall₂ (DenotesLevel s) (UniverseArgs.toList us) ls →
      DenotesTerm s e (.const nm ls)
  | app    {e f a tf ta} : storageUnpack s.t.scope e.val = some (.App f a) →
      DenotesTerm s f tf → DenotesTerm s a ta → DenotesTerm s e (.app tf ta)
  | lam    {e t b tt tb} : storageUnpack s.t.scope e.val = some (.Lam t b) →
      DenotesTerm s t tt → DenotesTerm s b tb → DenotesTerm s e (.lam tt tb)
  | pi     {e t b tt tb} : storageUnpack s.t.scope e.val = some (.Pi t b) →
      DenotesTerm s t tt → DenotesTerm s b tb → DenotesTerm s e (.pi tt tb)
  | letE   {e t v b tt tv tb} : storageUnpack s.t.scope e.val = some (.Let t v b) →
      DenotesTerm s t tt → DenotesTerm s v tv → DenotesTerm s b tb → DenotesTerm s e (.letE tt tv tb)
  | proj   {e n i a nm ta} : storageUnpack s.t.scope e.val = some (.Proj n i a) →
      DenotesName s n nm → DenotesTerm s a ta → DenotesTerm s e (.proj nm i.val ta)
  | natLit {e n} : storageUnpack s.t.scope e.val = some (.Nat n) → DenotesTerm s e (.natLit n.val)
  | strLit {e str} : storageUnpack s.t.scope e.val = some (.Str str) → DenotesTerm s e (.strLit str)

/-- Cell-level monotonicity of term storage (`Storage::unpack` / `Storage::meta_at`, covering the
7 packed arenas `packed`, `extra`, `level_args`, `wide_masks`, `nats`, `strs`, `free_bounds` at
frozen `fd7185ea7f`; Flag 2b-1). -/
def TermCellsExtend (t₀ t : term.Terms) : Prop :=
  (∀ i n, storageUnpack t₀.scope i = some n → storageUnpack t.scope i = some n) ∧
  (∀ i m, storageMetaAt t₀.scope i = some m → storageMetaAt t.scope i = some m)

/-- Agreed interface with `stateful-layer-rep.md` (Flag 2b-1): prefix on `arenaVals` plus
cell-level monotonicity on `TermCellsExtend` and `u.levels`/`env.names`/`env.name_keys` (so
`Denotes.mono` and `ArenasExtend.{refl, trans}` hold without `InMemoryArenaWF` premises, and survive
flat-backed M6 bases). -/
def ArenasExtend (s₀ s : parse.Input) : Prop :=
  TermsPrefix s₀.t s.t ∧ NamesPrefix s₀.env s.env ∧
  TermCellsExtend s₀.t s.t ∧
  ArenaExtends s₀.t.u.levels s.t.u.levels ∧
  ArenaExtends s₀.env.names s.env.names ∧
  ArenaExtends s₀.env.name_keys s.env.name_keys
```

### 1.4 Named denotation, growth, and rewind lemmas (paper proofs)

1. **`ArenasExtend.refl`, `ArenasExtend.trans`, `ArenasExtend.of_prefix`:**
   - `ArenasExtend.refl` and `ArenasExtend.trans` are premise-free, from `List.IsPrefix.{refl, trans}` and `ArenaExtends.{refl, trans}` (and `TermCellsExtend.{refl, trans}`).
   - Under `InMemoryArenaWF` on `s₀` and `s`, `TermsPrefix s₀.t s.t ∧ NamesPrefix s₀.env s.env` yields the `TermCellsExtend` and `ArenaExtends` halves via `arenaCell_eq_arenaVals_get?` across all 10 backing arenas (`packed`, `extra`, `level_args`, `wide_masks`, `nats`, `strs`, `free_bounds`, `u.levels`, `names`, `name_keys`), so `RepMarks.{chain, nameChain}` (kept as `arenaVals` prefixes) lifts to `ArenasExtend` using `MarkOK.phys`.
2. **`DenotesName.functional`, `DenotesLevel.functional`, `DenotesTerm.functional`:**
   - Structural induction on the first derivation; each constructor's `arenaCell` equation fixes the node tag and child handles uniquely (same pattern as `RawTermDenotes.functional`, `LeapRefinement/Terms/Arena.lean:533`).
3. **`DenotesName.inj` (distinct interned handles denote distinct `Lean.Name`s):**
   - Given `NameKeysOK s.env`, `DenotesName s n₁ nm`, and `DenotesName s n₂ nm`, induction on `nm`: at `.anonymous`, `NameTablesOK` gives `internGet s.env .Root = ok (some n₁)` and `ok (some n₂)`, so `n₁ = n₂`; at `.str p str` / `.num p k`, IH gives `p₁ = p₂`, exact UTF-8 roundtrip (`strToUTF8?` injective on `Str`) gives the same `NameKey`, and `NameTablesOK` (`intern_name` invertibility, `Check/InternName.lean:92-93`) forces `n₁ = n₂`.
4. **`DenotesName.total_of_wf`, `DenotesLevel.total_of_wf`, `DenotesTerm.total_of_wf`:**
   - `DenotesName.total_of_wf`: strong induction on `n.val < arenaLen s.env.name_keys` using `NameKeysOK.{strParent, numParent, utf8}` (`Session/Core.lean:23-25`).
   - `DenotesLevel.total_of_wf`: strong induction on `l.val < arenaLen s.t.u.levels` using `LevelArenaWF.earlier`, `TermNamesIn.levels`, and `DenotesName.total_of_wf`.
   - `DenotesTerm.total_of_wf`: from `StoreOK.terms.decodes` (`Layered/Terms/Meta.lean:29`), obtain `RawTermDenotes (storageUnpack s.t.scope) e raw`; structural induction on `RawTermDenotes` using `ArenasOK.levelsIn` (`:35`), `TermNamesIn.nodes`, `DenotesName.total_of_wf`, and `DenotesLevel.total_of_wf`.
5. **`Denotes.mono` (agreed interface with `stateful-layer-rep.md`, Flag 2b-1):**
   - Comprises `DenotesName.mono`, `DenotesLevel.mono`, `DenotesTerm.mono`: from `ArenasExtend s₀ s` alone (no `InMemoryArenaWF` premise), every `DenotesName`/`DenotesLevel`/`DenotesTerm` derivation at `s₀` lifts verbatim to `s` by structural induction using the cell-level conjuncts of `ArenasExtend` (`TermCellsExtend`, `ArenaExtends` on `u.levels` and `name_keys`).
6. **`Denotes.restrict` (rollback/rewind reflection):**
   - Assuming `ArenasExtend s₀ s`, `RepPhysFailed s₀ rows₀`, and `RepPhysFailed s rows`:
     - For `n.val < arenaLen s₀.env.name_keys`, `DenotesName s n nm → DenotesName s₀ n nm` by `denotes_restrict` (`Session/Names.lean:37-43`).
     - For `l.val < arenaLen s₀.t.u.levels`, `DenotesLevel s l u → DenotesLevel s₀ l u` by `DenotesLevel.total_of_wf` at `s₀`, lifted to `s` by `DenotesLevel.mono`, and unified by `DenotesLevel.functional`!
     - For `e.val < arenaLen s₀.t.scope.packed`, `DenotesTerm s e tm → DenotesTerm s₀ e tm` by the same 3-line argument (`DenotesTerm.total_of_wf` at `s₀` → `DenotesTerm.mono` → `DenotesTerm.functional`).
7. **Growth & rewind lemmas for `RepPhysFailed`:** (Because `FunsExternal.lean` defines `alloc.sync.Arc.get_mut _ a := ok (some a, fun o => o.getD a)` as a proof device, `ArcBaseGetMutLaw` is a proved theorem rather than a premise, and every operation below — reaching only expect-guarded `arc_exclusive_mut` or branch-confluent `env.rs:635` / `storage.rs:224` — stays on `Kernel.Funs` and applies to real returning executions via the generator's proved body-to-source transfer under `CursorContractsOK q` in [host-interface.md](host-interface.md); non-confluent branching `Arc::get_mut` and capacity readers outside these rows stay body-level.)
   - `TermsPhysOK.of_new` (`term.rs:140-142`): empty `Storage`, `[Zero]` in `Universes`, empty `instantiated` / `instance_params` / `instance_levels`.
   - `TermsPhysOK.of_freeze` (`term.rs:171-174`, `scope_backend.rs:2636-2652`): `freeze` flushes `free_tail` into `free_bounds` and moves each arena's tail into its base without changing `storageUnpack`, `meta_at`, or `arenaCell`, preserving `StoreOK`, `LevelArenaWF`, `InstOK`, `TermNamesIn`, and `InputUnpacked`.
   - `TermsPhysOK.of_rewind` (`term.rs:181-191`, `scope_backend.rs:2729`, `parse/transaction.rs:585-586`): wraps `terms_rewind_restores` (`Layered/Check/Transaction.lean:190-201`), which from `StoreOK`/`LevelArenaWF` on `t₀` and `t` plus `TermsPrefix t₀ t` restores `StoreOK` (cutting `free_bounds` at `cp.packed` and resetting/popping `TermHints` via `clear_all_if_above`), `LevelArenaWF`, `InstOK` (emptied `instantiated`), and `arenaVals` equality with `t₀`; `TermNamesIn` at `t'` follows immediately from `TermNamesIn` at `t₀` because `storageUnpack` and `u.levels` match and `env.rollback_transaction` restores `arenaLen ev'.names = arenaLen ev₀.names` (`env.rs:318-336`).
   - `NameKeysOK.of_intern` (`Session/Names.lean:52`) and `NameKeysOK.of_rollback` (wrapping `env_rollback_transaction` in `Layered/Check/EnvTransaction.lean`): preserve `NameKeysOK`, `EnvNamesIn`, and `NamesPrefix` on growth and exact `arenaVals` on rollback.
   - `Builders.phys_frame` (`parse.rs:779-800`): `str_name`/`num_name` preserve `RepPhysFailed`, `RepPhys`, and `ArenasExtend` (`TermNamesIn` and `EnvNamesIn` are monotone in `arenaLen names`); `level` (`parse.rs:787-792`) asserts `name < name_count()` on `Univ::Param` before calling `t.level`, giving `TermNamesIn.levels`; `node` (`parse.rs:794-799`) asserts `name < name_count()` on `Node::Const`/`Node::Proj` before calling `t.node`, giving `TermNamesIn.nodes`.

---

## 2. Exhaustive inventory of term-store operations called by `Engine`, `Checker`, `native::Verifier`, and `Error::import`

Every mutating call to `term::Terms` reachable on leap's typed path from `nbe.rs`, `nbe/diagnostic.rs`, `check.rs`, `parse/query.rs`, `builtins.rs`, `native.rs`, `inductive.rs`, `error.rs`, `parse.rs`, and `parse/transaction.rs` at frozen `fd7185ea7f` (excluding the one-shot export reader's mutators in `parse.rs:878-1557`: `import_node_with_hints`, `import_const_with_hints`, `import_app`, `import_pi`, `import_lam`, `reserve`, `clear_hints`, and `rewind_nodes`). Every row below (including callers reaching expect-guarded `arc_exclusive_mut` via `Interner::insert`, `Arena::{freeze,truncate,drain_from}`, or `TermHints::insert`, and branch-confluent `Base::append`) stays on `Kernel.Funs` with no `ArcBaseGetMutLaw` premise (`ArcBaseGetMutLaw` is a theorem about `FunsExternal.lean`'s proof-device definition of `alloc.sync.Arc.get_mut`), and applies to real returning runs through the generator's proved transfer from generated bodies under [host-interface.md](host-interface.md)'s reply contracts. Note that the trunk's `Layered/Terms` lemmas (`terms_node_store_ok`, `app_store_ok`, `apps_store_ok`, `terms_subst_many_ok`, `instantiate_levels_ok`, ported at re-pin to `Storage::unpack`/`meta_at`) take child/argument denotation (`RawOfNode` / `RawTermDenotes` / `LvlEval`) as premises rather than deriving it from Rust's runtime bounds checks; each `*_phys_frame` wrapper below therefore takes **in-range child/argument handles** as an explicit premise and discharges `RawOfNode` / `RawTermDenotes` / `LvlEval` via `StoreOK.terms.decodes` (`Layered/Terms/Meta.lean:29`) and `LevelArenaWF` (`LeapRefinement/Levels/Store.lean:24`).

| Operation | Call sites (`fd7185ea7f`) | Arguments checked by Rust before mutation | Arguments **not** checked by Rust | Named Lean frame lemma (premises → preserves `TermsPhysOK ∧ TermNamesIn ∧ TermsPrefix`) |
|---|---|---|---|---|
| `Terms::level` (`term.rs:249, 471`) | `Engine::export_level` (`nbe.rs:3096-3105`), `Importer::level` (`error.rs:486`, calling `target.u.level`), `builtins.rs` | `Succ`/`Max`/`IMax` children checked by `verified_level_store::fits` (`verified_level_store.rs:15`, called in `intern` at `:25`). | `Univ::Param(p)`: `p < env.names.len()` not checked. | `terms_level_phys_frame`: takes children `< arenaLen t.u.levels` and `UnivNamesIn nLen node`; wraps `universes_level_spec` (`LeapRefinement/Levels/Store.lean`), `InstOK` monotone under level extension, plus `TermNamesIn`. |
| `Terms::succ` / `max` / `imax` / `param_levels` / `subst_level` (`term.rs:256-265, 425, 483-506`) | `native::verify` (`native.rs:201` `succ`), `builtins.rs`, `inductive.rs`, `quotient.rs` | `fits` inside `intern` (`verified_level_store.rs:15, 25`); `make_max`/`make_imax` index `source[a]`, `source[b]` (OOB panics). | `param_levels(ps)`: `p ∈ ps` not checked against `env.names.len()`. | `terms_level_ops_phys_frame`: takes level args `< arenaLen t.u.levels` (and `∀ p ∈ ps, p.val < nLen` for `param_levels`); wraps `make_max_spec`, `make_imax_spec`, `subst_level_spec` (`LeapRefinement/Levels/Store.lean`). |
| `Terms::node` (`term.rs:193`, `scope_backend.rs:2516-2522`) | `Engine::quote` (`nbe.rs:6587-6623`), `diagnostic_expr` (`nbe/diagnostic.rs:160`), `diagnostic_term` (`:192`), `Checker::local` (`check.rs:247`), `Checker::bind` (`:281`), `native::Verifier` (`native.rs:450, 478, 481, 495, 499, 504, 509, 1996`: `Free`/`Nat`/`Sort`/`Pi`/`Lam`), `Importer::expr` (`error.rs:534`) | `Expr` children checked by `children_before` and `meta_at`; `Level` children checked by `levels_before` (`scope_backend.rs:2517`). `Node::Free(v)` routes to `free_variable`. | `Node::Const(n, _)` and `Node::Proj(n, _, _)`: `n < env.names.len()` not checked. | `terms_node_phys_frame`: takes `Expr` children `< arenaLen t.scope.packed` (discharging `RawOfNode` via `StoreOK.terms.decodes`), `Level` children `< arenaLen t.u.levels`, and `NodeNamesIn nLen node`; wraps `terms_node_store_ok` (`Layered/Terms/Abstract.lean:18`), `InstOK` monotone under node extension, plus `TermNamesIn`. |
| `Terms::constant` (`term.rs:284`) | `Engine::quote` (`nbe.rs:6629`), `Checker::named_const` (`check.rs:470`), `native::Verifier::c`/`c1` (`native.rs:453, 458`), `Importer::expr` (`error.rs:523`, `Node::Const` arm) | Calls `Terms::node(Node::Const(n, us))`: `us` levels checked by `levels_before` (`scope_backend.rs:2517`). | `n < env.names.len()` not checked. | `terms_constant_phys_frame`: takes `∀ l ∈ us, l.val < arenaLen t.u.levels` and `n.val < nLen`; wraps `constant_store_ok` (`Layered/Terms/StoreBuilders.lean:73`) + `TermNamesIn`. |
| `Terms::app`, `Terms::apps` (`term.rs:269-278`) | `Engine::quote` (`nbe.rs:6636`), `diagnostic_term` (`nbe/diagnostic.rs:188`), `native::Verifier::app` (`native.rs:461`), `builtins.rs`, `inductive.rs` | Calls `Terms::node(Node::App(..))`: `f`, `a` checked by `children_before`. | None (no new `Name` handles). | `terms_app_phys_frame`, `terms_apps_phys_frame`: take `f` and `args` `< arenaLen t.scope.packed` (discharging `RawTermDenotes` via `decodes`); wrap `app_store_ok`, `apps_store_ok` (`Layered/Terms/StoreBuilders.lean:17, 61`); `TermNamesIn` preserved unconditionally. |
| `Terms::abstract_free` (`term.rs:297-304`) | `Checker::bind` (`check.rs:281`), `native::Verifier::{lam, pi}` (`native.rs:503, 508`) | Indexes `meta_at(e)`, then `Storage::close` (`scope_backend.rs:1900`) calls `Storage::node` on existing subterms. | None (copies existing `Name` handles from `t.scope`). | `terms_abstract_free_phys_frame`: takes `e.val < arenaLen t.scope.packed`; wraps `abstract_free_ok` (`Layered/Terms/Abstract.lean:47`); `TermNamesIn` preserved unconditionally. |
| `Terms::abstract_range` (`term.rs:306-348`) | `Checker::bind` (`check.rs:281`) | Indexes `meta_at(e)` and `unpack(e)`; builds via `t.node`. | None (copies existing `Name` handles from `t.scope`). | `terms_abstract_range_phys_frame`: takes `e.val < arenaLen t.scope.packed`; wraps `abstract_range_ok` (`Layered/Terms/AbstractRange.lean:391`); `TermNamesIn` preserved unconditionally. |
| `Terms::subst`, `Terms::subst_many` (`term.rs:288-295`, `scope_backend.rs:1879-1897`) | `diagnostic_expr` (`nbe/diagnostic.rs:178`), `Checker::telescope` (`check.rs:322`), `parse/query.rs:125, 132-133, 142` | Indexes `meta_at(e)`; `single` checks via `Storage::node`. | **`values` in `subst_many`:** `set_arguments` (`scope_backend.rs:1879-1885`) copies `values` into `self.values` **without** checking that every `v ∈ values` is `< packed.len()`. | `terms_subst_many_phys_frame`: takes `e` and every `v ∈ values` `< arenaLen t.scope.packed` (discharging `RawTermDenotes` / `ValuesOK` via `decodes`); wraps `terms_subst_many_ok` (`Layered/Terms/Substitute.lean:290`); `TermNamesIn` preserved unconditionally. |
| `Terms::instantiate_levels` (`term.rs:350-420`) | `diagnostic_expr` (`nbe/diagnostic.rs:176`), `inductive.rs`, `quotient.rs:278` | Indexes `meta_at(e)` and `unpack(e)`; checks `ps.len() == us.len()` in `subst_level`. | **`us` in `instantiate_levels`:** stored into `self.instance_levels` without checking unused slots. | `terms_instantiate_levels_phys_frame`: takes `e.val < arenaLen t.scope.packed` and `∀ l ∈ us, l.val < arenaLen t.u.levels` (yielding `vals` with `List.Forall₂ LvlEval` under `LevelArenaWF`); wraps `instantiate_levels_ok` (`Layered/Check/Instantiate.lean:1080`); `TermNamesIn` preserved unconditionally. |
| `Terms::freeze` (`term.rs:171-174`) | `parse.rs:2750`, `parse/transaction.rs:515, 585` | Refuses whenever leased (`scope_backend.rs:2636-2652`, `term.rs:461`). | None. | `TermsPhysOK.of_freeze` (§1.4): keeps `storageUnpack`, `meta_at`, and `arenaCell` identical, preserving `TermsPhysOK`, `TermNamesIn`, and `InputUnpacked`. |
| `Terms::fork_leased`, `Terms::retire` (`term.rs:144-160`) | `parse.rs:2558, 2599, 2615, 2828, 2836, 2893` | `fork_leased` requires frozen arenas/interners (`free_tail` flushed); `retire` decrements lease counts (`scope_backend.rs:2654-2706`). | None. | `terms_fork_leased_phys_frame`, `terms_retire_phys_frame`: fork has identical `storageUnpack`/`arenaVals`, cleared caches (`InstOK` trivial), `base_len = arenaLen packed`, and inherits `TermsPhysOK ∧ TermNamesIn`; `retire` touches only `leases` counts on the owner. |
| `Terms::rewind` (`term.rs:181-191`) | `native::verify` (`native.rs:205`), `validate_signature` (`parse.rs:3676-3683`, called at `parse.rs:1812`), `Nested::check_zero_rank` (`inductive.rs:2488-2515`, rewind at `:2513`), worker `check_one` (`parse.rs:3591, 3595, 3600`), `Input::rollback` (`parse/transaction.rs:586`) (plus `rewind_nodes` in off-path export reader `parse.rs:1046`) | Checks `drain_from`/`truncate`/`clear_all_if_above`/`hints.pop` (`scope_backend.rs:2729`, `verified_level_store.rs:45-54`). | Rewind is **not** monotone for external `StorePhysOK.strIn` (see §3.2 Step 6 & §4). | `TermsPhysOK.of_rewind` (§1.4): wraps `terms_rewind_restores` (`Layered/Check/Transaction.lean:190-201`; `ArcBaseGetMutLaw` is a theorem about `FunsExternal.lean`'s proof-device `Arc.get_mut`), restoring `TermsPhysOK`, `TermNamesIn`, and exact `arenaVals` of the checkpointed `t₀`. |

Notice that **every single term-store operation above already has its `StoreOK`/`LevelArenaWF`/`InstOK` preservation theorem proved on trunk `4a07cef17c`**. The only new lemmas needed at the `Terms` layer in Milestone 2 are the short `TermNamesIn` corollaries for each row above (~150–250 lines total).

A signature passes `valid_expr` only if its type has an occupied packed slot. For a natural literal the node view exposes the tag without reading the literal in `nats`. In `into_decl_denotes`, use the slot to bound the handle and apply `denotesTerm_total_of_wf` with the physical invariant. A fingerprint that decodes pooled universe arguments uses `TermStoreWF` for the bound on `level_args`; the extracted reader computes each index in `usize`.

`View::class` and `View::nonrec_structure` read the view's declaration metadata when its slice is nonempty and the environment's declarations otherwise. To transport either result across views, carry the metadata equality as well as equality of the declarations read. The instantiation cache `Store::insts` is a `Lossy<16>`. A successful lookup checks the full key and the current epoch. Growth replaces the slots, collisions can evict an entry, and clearing advances the epoch of a nonempty table. On wrap it clears each slot’s epoch bits and resumes at epoch one. Use `lossy_get_has`, `lossy_insert_spec` and `lossy_clear_empty` at their respective calls.

---

## 3. Paper proof of the pure physical `Engine` and `Checker` frame lemma

A lemma of this section reaches a returning run through the proved transfer of [host-interface.md](host-interface.md): at `fd7185ea7f` the engine reads no capacity (`Engine::observe_whnf` branches on `Store::live_size` at `nbe.rs:4023, 1069` and `sparse_bytes` counts lengths at `nbe.rs:2547, 2649`), and its term-store mutators reach only expect-guarded `.exclusive` sites and branch-confluent `Base::append` (`storage.rs:224`).

### 3.1 Exact Lean statement (zero `EnvOK`, zero `StoreInv`, zero `Context` resolution semantics)

```lean
/-- Name-blind string-handle bound on `nbe::Store` (Finding F2): every `Val::Str(e)` pushed into
`s.vals` is a valid handle into `scope.packed`. -/
def StoreStrIn (s : nbe.Store) (scope : scope_backend.Storage) : Prop :=
  ∀ i slot e, s.vals.val[i]? = some slot → slot.val = .Str e → e.val < arenaLen scope.packed

/-- Name-boundedness half of `StorePhysOK` (Finding F3): every `Name` handle inside `s.u.levels`
or `s.vals`'s `Head::{Const, Proj}` is interned in `names`. -/
structure StoreNamesOK (s : nbe.Store) (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop where
  lvlNames : ∀ i u, arenaCell s.u.levels i = some u → UnivNamesIn (arenaLen names) u
  valNames : ∀ i slot, s.vals.val[i]? = some slot → match slot.val with
    | .Neutral (.Const n _ _) _ | .Neutral (.Proj n _ _) _ => n.val < arenaLen names
    | _ => True
  -- (`neus` stores only indices into `vals` and `Head`s already pushed via `vals`, so `valNames`
  -- covers neutral heads; `substs.params` are only read for parameter matching in `instantiate_levels`
  -- and never written into `Univ::Param`.)

/-- Pure physical invariant of an `nbe::Store` relative to `(scope, names)`. Factors into the
name-blind handle bound `StoreStrIn` and the name bound `StoreNamesOK`. -/
structure StorePhysOK (s : nbe.Store) (scope : scope_backend.Storage)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop where
  strIn : StoreStrIn s scope
  names : StoreNamesOK s names

/-- Every resolved `Option Name` inside a `nbe::Known` (`nbe.rs:1210-1225`) is below `arenaLen names`. -/
def KnownNamesIn (k : nbe.Known)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  (∀ n, k.nat = some n → n.val < arenaLen names) ∧
  (∀ n, k.nat_zero = some n → n.val < arenaLen names) ∧
  -- ... and likewise for the remaining `Option U32` fields of `k` (`nbe.rs:1210-1225`).

/-- Every resolved `Option Name` inside a `synthetic::Context` is interned in `names`.
(Vacuous at `Context::LIVE`, where `names = [None; 25]` and `known = Known::NONE`; at `Context::LIVE`,
`NameKeysOK` bounds `env.name_map` lookups made by `Known::new` and `synthetic::resolve`/`require`.) -/
def ContextNamesIn (ctx : synthetic.Context)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  (∀ o ∈ ctx.names.val, ∀ n, o = some n → n.val < arenaLen names) ∧
  KnownNamesIn ctx.known names

/-- Every local declaration registered on `Engine.locals` holds in-range expression handles. -/
def LocalsIn (locals : alloc.vec.Vec (U32 × Option U32))
    (scope : scope_backend.Storage) : Prop :=
  ∀ p ∈ locals.val, p.1.val < arenaLen scope.packed ∧ ∀ v, p.2 = some v → v.val < arenaLen scope.packed

/-- Every error whose `Diagnostic.storage` was attached carries well-formed, name-bounded terms. -/
def ErrorPhysOK (err : error_ast.Error error.Diagnostic)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  ∀ st, (match err with | .Invalid d | .Unsupported d => d.0.storage) = some st →
    TermsPhysOK st.terms ∧ TermNamesIn st.terms names

/-- An error no `attach` has run on. -/
def ErrorNoStorage (err : error_ast.Error error.Diagnostic) : Prop :=
  (match err with | .Invalid d | .Unsupported d => d.0.storage) = none

/-- Name-blind expression handle bound on a diagnostic expression. -/
def DiagExprSourceIn (de : nbe.diagnostic.DiagnosticExpr) (scope : scope_backend.Storage) : Prop :=
  match de with
  | .Source _ e => e.val < arenaLen scope.packed
  | _ => True

/-- Name-boundedness half of a diagnostic expression. -/
def DiagExprProjIn (de : nbe.diagnostic.DiagnosticExpr)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  match de with
  | .Projection _ n _ => n.val < arenaLen names
  | _ => True

/-- Name-blind half of `FailurePhysOK`: every `Source`/`Mismatch`/`LetTypeMismatch` expression
handle is `< arenaLen scope.packed`, and every carried error has no storage yet. -/
def FailureExprPhysOK (f : nbe.Failure) (scope : scope_backend.Storage) : Prop :=
  match f with
  | .Error err => ErrorNoStorage err
  | .Diagnostic pd =>
      match pd.kind with
      | .Mismatch m => m.e.val < arenaLen scope.packed ∧ m.a.val < arenaLen scope.packed
      | .FunExpected de err | .InvalidProj de err => DiagExprSourceIn de scope ∧ ErrorNoStorage err
      | .TypeExpected de | .AppTypeMismatch de _ _ => DiagExprSourceIn de scope
      | .LetTypeMismatch binder _ _ => binder.val < arenaLen scope.packed
      | .ExprTypeMismatch _ _ => True

/-- Name-bounded half of `FailurePhysOK`: every `Projection` name inside `pd` is interned in `names`. -/
def FailureNamesOK (f : nbe.Failure)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  match f with
  | .Error _ => True
  | .Diagnostic pd =>
      match pd.kind with
      | .FunExpected de _ | .InvalidProj de _ | .TypeExpected de | .AppTypeMismatch de _ _ =>
          DiagExprProjIn de names
      | _ => True

/-- Name-blind physical invariant of an `nbe::Engine` (`nbe.rs:1312-1368`). Takes NO premise on
`TermNamesIn`, `EnvNamesIn`, `EnvOK`, `StoreInv`, `CachedContextOK`, or `World`. -/
structure EngineTermsPhysOK (en : nbe.Engine) : Prop where
  terms       : TermsPhysOK en.t
  storeStr    : StoreStrIn en.s en.t.scope
  locals      : LocalsIn en.locals en.t.scope
  frozen      : en.packed.val <+: arenaVals en.t.scope.packed ∧
                en.extra.val <+: arenaVals en.t.scope.extra
  failureExpr : ∀ f, en.failure = some f → FailureExprPhysOK f en.t.scope

/-- Name-boundedness companion to `EngineTermsPhysOK` over row table `rows`. Works uniformly at
both captured contexts and `Context::LIVE`, and on both live inputs and cached worker snapshots. -/
structure EngineNamesOK (rows : U32 → Option env.Decl) (en : nbe.Engine) : Prop where
  tNames       : TermNamesIn en.t en.env.names
  storeNames   : StoreNamesOK en.s en.env.names
  envRows      : EnvRows en.env rows                         -- Check/EnvInvariant.lean:65
  envNames     : EnvNamesIn rows (arenaLen en.env.names)
  keys         : NameKeysOK en.env                           -- Session/Core.lean:21 (bounds `name_map` at LIVE)
  known        : KnownNamesIn en.known en.env.names          -- set by `Known::new` in `Engine::new` (`nbe.rs:1913`)
  ctxNames     : ContextNamesIn en.context en.env.names
  params       : ∀ p ∈ en.params.val, p.val < arenaLen en.env.names
  failureNames : ∀ f, en.failure = some f → FailureNamesOK f en.env.names

/-- Full pure physical invariant of an `nbe::Engine`: the name-blind half `EngineTermsPhysOK`
paired with the name-bounded companion `EngineNamesOK`. -/
structure EnginePhysOK (rows : U32 → Option env.Decl) (en : nbe.Engine) : Prop where
  terms : EngineTermsPhysOK en
  names : EngineNamesOK rows en
```

**Why `EngineTermsPhysOK` and `EngineNamesOK` are kept separate (do not merge them):** inside `Nested::check_zero_rank_inner` (`inductive.rs:2519-2565`) and its helper `zero_rank_nested_family` (`inductive.rs:2592-2663`), `Nested::new_template` mints synthetic auxiliary name ids counted down from `u32::MAX` (`fresh_local_name`, `inductive.rs:2432-2442`) and `tmpl.replace_ctors` stores `Node::Const` nodes with those out-of-table ids in `input.t`. Between the first `replace_ctors` and the single `input.t.rewind(t_cp)` after the group loop (`:2513`), global `TermNamesIn` — and therefore `EngineNamesOK` — is false, while `tmpl.bind` (`:2867-2881`) and subsequent groups' `Nested::new_template` (`:2637`, calling `param_locals` which runs `Checker`) still execute. None of the structural term-store invariants (`TermsPhysOK`, `StoreStrIn`, `LocalsIn`, `frozen`, `FailureExprPhysOK`) depends on `env.names`: the builders take no `Environment`, and any panic on an out-of-table name lookup (`env.names()[n]`) produces `Result.fail` in Aeneas, where `= ok` is vacuous. So `check_zero_rank_inner` runs entirely under the name-blind half `EngineTermsPhysOK`, and `input.t.rewind(t_cp)` restores exact `arenaVals` of `t₀` and recovers global `TermNamesIn` in one line on both `Ok` and `Err`.

**Main theorems (`engine_terms_phys_frame` and `engine_phys_frame`, stated for every `Engine` constructor/entry point and every outcome `r`):**

```lean
/-- Constructors `Engine::new` (`nbe.rs:1884`) and `Engine::without_native` (`:1959`) establish
`EngineTermsPhysOK en` (with `en.failure = none`) from `TermsPhysOK`, `StoreStrIn` (trivial for
`Store::default()`), and frozen prefix (`packed`, `extra`); adding `TermNamesIn`, `StoreNamesOK`,
`EnvRows`, `EnvNamesIn`, `NameKeysOK`, `ContextNamesIn`, and `params` in range establishes
`EngineNamesOK rows en` (`Known::new` at `nbe.rs:1913` gives `KnownNamesIn en.known` from
`ContextNamesIn` when dead and from `NameKeysOK.tables` on `env.name_map` when `Context::LIVE`). -/

/-- `push_local` / `initialize_locals` (`nbe.rs:1992-2003`) preserve `EngineTermsPhysOK` (and
`EngineNamesOK rows`, with `t` unchanged) when the pushed `(ty, value)` handles satisfy
`< arenaLen en.t.scope.packed`; `into_parts` (`:2005`) projects out `TermsPhysOK en.t ∧ StoreStrIn`
(and `TermNamesIn en.t en.env.names ∧ StoreNamesOK` when `EngineNamesOK` holds). -/

/-- Name-blind half: for every `op` among `check_decl_type` (`:6655`), `check_decl_value` (`:6739`),
`is_level_zero` (`:6803`, pure `bool`), `eval_term` (`:6808`), `infer_term` (`:6814`),
`level_of_sort` (`:6834`), `is_sort_zero` (`:6840`), `weak_head` (`:6847`), `types_agree` (`:6853`),
`read_back` (`:6859`), and for EVERY panic-free outcome `r` (`Ok _` OR `Err err`): -/
theorem engine_terms_phys_frame {en en' : nbe.Engine}
    {r : core.result.Result α (error_ast.Error error.Diagnostic)}
    (h : op en args = ok (r, en')) (hok : EngineTermsPhysOK en) (hargs : ArgsIn en args) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t ∧
    (∀ e, r = .Ok e → OutHandleIn en' e)

/-- Full frame (adding the name-bounded companion for normal callers: `query`, `declare`, worker
`check_one` / `err.import`, `native::authorized`): -/
theorem engine_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {r : core.result.Result α (error_ast.Error error.Diagnostic)}
    (h : op en args = ok (r, en')) (hok : EnginePhysOK rows en) (hargs : ArgsIn en args) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ e, r = .Ok e → OutHandleIn en' e) ∧
    (∀ err, r = .Err err → ErrorPhysOK err en'.env.names)
```
where `ArgsIn en args` says only that any `Expr` argument (`ty`, `value`, `e`) has `e.val < arenaLen en.t.scope.packed` (and for `push_local`/`initialize_locals`, every pushed local's `ty` and optional `value` is `< arenaLen en.t.scope.packed`; nothing about `V` handles, `EnvOK`, or `StoreInv`), and `OutHandleIn` says that `read_back` returning `Ok e` gives `e.val < arenaLen en'.t.scope.packed` and `export_level` returning `l` gives `l.val < arenaLen en'.t.u.levels`.

**Corollaries for `Checker` (`checker_terms_phys_frame` and `checker_phys_frame`):** for every method of `check::Checker` (`new`, `with_safety`, `continuing`, `local`, `bind`, `telescope`, `infer_sort`, `ensure_sort`, `pi`, `is_prop`, `infer`, `whnf`, `reduce`, `certify`, `defeq`, `named_const`, `into_parts`) and every outcome (`Ok` or `Err`), `EngineTermsPhysOK ck.en` is preserved together with `TermsPrefix ck.en.t ck'.en.t` and `OutHandleIn` on `Ok` (with zero `TermNamesIn` premise; `Checker::bind` in particular uses only `abstract_range`/`abstract_free`/`Terms::node`), and when `EngineNamesOK rows ck.en` holds at entry, `EngineNamesOK rows ck'.en` and `ErrorPhysOK` on `Err` are preserved as well.

### 3.2 Proof structure (six sequential steps, down to named lemmas)

In Steps 1–5 below, every lemma factors cleanly into its name-blind half (preserving `EngineTermsPhysOK` and `TermsPrefix` with zero `TermNamesIn`/`EnvNamesIn`/`StoreNamesOK` premises) and its `EngineNamesOK` companion (preserving `TermNamesIn`, `StoreNamesOK`, `FailureNamesOK`, and `ErrorPhysOK` whenever `EngineNamesOK` holds at entry).

#### Step 1 — Core evaluator (`Proof.Core.functions`): `t` unchanged, `StoreStrIn`/`StoreNamesOK` & `FailureExprPhysOK`/`FailureNamesOK` preserved
- **`evaluator_keeps_terms`** (`Layered/Nbe/Physical/EngineTermsFrame.lean:672`, *already proved on trunk `4a07cef17c`*): for every function in `Proof.Core.functions`, `out.t = en.t` unconditionally on both `Ok` and `Err` (exposing one 3-line public projection via `terms_from_core` per core function used, as in `:692-703`). Hence `TermsPhysOK`, `TermNamesIn`, `TermsPrefix`, `LocalsIn`, and `frozen` are preserved trivially with zero premises.
- **`storePhysOK_of_default`, `storePhysOK_of_resets`, `knownNamesIn_of_new`:** `Store::default()` has `vals = [Unused]` and `u.levels = [Zero]`, so `StoreStrIn` and `StoreNamesOK` hold trivially; `clear` (`nbe.rs:692`), `release_values` (`:818`), `reset_keeping_verdicts`, `with_verdicts`, and `for_context` (`:878-885`) either keep `vals`/`u.levels` or reset them to default, preserving both. `Known::new(env, context)` (`nbe.rs:1234, 1913`, `synthetic.rs:99-114`) yields `KnownNamesIn` from `ContextNamesIn` when `context.live = false` and from `NameKeysOK.tables` (`nameGet ev q = ok (some n) → arenaCell ev.names n.val = some q`, `Check/InternName.lean:91`) when `Context::LIVE`.
- **`evaluator_storePhysOK`:** by `Proof.Core.induct` (same mutual fixpoint induction as `EngineTermsFrame.lean:673`, now with `Err(Fail)` populating `en.failure` via `fail`/`fail_str`/`fail_depth_limit`/`fail_lookup` at `nbe.rs:2026-2059` and `diagnostic::{replace_invalid_proj, binder_failure, source_binder}` at `nbe/diagnostic.rs:104-137`), every `Proof.Core` step preserves `StoreStrIn` + `FailureExprPhysOK` (name-blind half), and when `EngineNamesOK` holds, also preserves `StoreNamesOK` + `FailureNamesOK`:
  - `Val::Str(e)` is pushed only at `nbe.rs:3380` when evaluating `Node::Str(_)` at `e`, where `e` was just indexed via `en.view().view_node(e)`, so `e.val < arenaLen en.t.scope.packed`.
  - `s.u.levels` is written only by `import_level` (`nbe.rs:3075`, copying `Univ::Param(p)` from `en.t.u.levels`, in range by `TermNamesIn.levels`) and by `s.u.succ`/`max`/`imax`/`subst_level` (which copy `Univ::Param` from `s.u.levels`, in range by `StoreNamesOK.lvlNames`).
  - `Head::Const(n, ..)` is pushed only via `en.constant(n, ..)` (`nbe.rs:2233`), where `n` comes from `Node::Const(n, _)` in `en.t.scope` (`TermNamesIn.nodes`), a row returned by `en.view().decl(m)` (`EnvRows.{map, dense}` + `EnvNamesIn`), `en.known` (`KnownNamesIn`), or `synthetic::require` → `en.view().decl(n)` (`NameKeysOK` / `ContextNamesIn` + `EnvRows.names` + `EnvNamesIn`).
  - `Head::Proj(n, ..)` is pushed only via `en.neutral_proj`, where `n` comes from `Node::Proj(n, ..)` in `en.t.scope` (`TermNamesIn.nodes`) or an existing `Head::Proj` (`StoreNamesOK.valNames`).
  - `Failure::Diagnostic` payloads (`DiagnosticExpr::Source(_, e)`, `DiagnosticExpr::Projection(_, n, _)`, `Mismatch`, `LetTypeMismatch`) store only `Expr` handles read from `en.t.scope` / input args (giving `FailureExprPhysOK`) and `Name` handles read from `Node::Proj` in `en.t.scope` (giving `FailureNamesOK` under `TermNamesIn.nodes`).
  - Every error the core constructs has no storage: storage is set only by `Diagnostic::attach` (`error.rs:291`), which is called at `nbe/diagnostic.rs:363`, at `check.rs:59` and inside `error.rs` (`:314, 320, 348`), never by a function of `Proof.Core`. So a `Failure::Error` payload and the error a `FunExpected` or `InvalidProj` kind carries satisfy `ErrorNoStorage`.

#### Step 2 — `Engine::export_level` (`nbe.rs:3096-3105`)
- **`export_level_phys_frame`** (extends `export_level_frame`, `Layered/Check/Checker.lean:65`): by `partial_induct nbe.Engine.export_level`:
  - Each case reads `u = self.s.u.levels[l]`:
    - `Zero`: calls `terms_level_phys_frame` with `UnivNamesIn _ .Zero = True`.
    - `Param p`: `terms_level_phys_frame` preserves `TermsPhysOK` and `TermsPrefix` and returns `l' < arenaLen out.t.u.levels` (name-blind half); under `StoreNamesOK.lvlNames`, `p.val < arenaLen self.env.names` gives `TermNamesIn`.
    - `Succ a`, `Max a b`, `IMax a b`: recursive calls preserve `EngineTermsPhysOK` (and `EngineNamesOK`) and `TermsPrefix` (note: `StoreStrIn`, `StoreNamesOK`, `LocalsIn`, and `frozen` are monotone under `TermsPrefix` because `en.t.scope` is untouched and `en.t.u.levels` only grows!); then `terms_level_phys_frame` interns the compound level.

#### Step 3 — `Engine::quote` and `Engine::quote_body` (`nbe.rs:6582-6650`)
- **`quote_phys_frame`** (by `partial_induct` on the `Proof.Quote` mutual block `{quote, quote.closure, quote_body, quote_loop}`):
  - `Val::Unused`: returns `Err(Fail)` with `en.failure = some (.Error _)` (`ErrorNoStorage`).
  - `Val::Sort(l)`: `export_level_phys_frame` + `terms_node_phys_frame` (`NodeNamesIn _ (.Sort _) = True`).
  - `Val::Nat(i)`: `terms_node_phys_frame` (`NodeNamesIn _ (.Nat _) = True`).
  - `Val::Str(e)`: returns `Ok e` with `en` unchanged; **`StoreStrIn` gives `e.val < arenaLen en.t.scope.packed`** (Finding F2!).
  - `Val::Lam` / `Pi` / `LamType`: `lam_domain` (`Proof.Core`, Step 1: `t` unchanged, `StoreStrIn`/`StoreNamesOK` kept) → `quote(dom)` (IH) → `fresh` (`Proof.Core`, Step 1) → `quote_body` (calls `apply`/`instantiate` in `Proof.Core` + `quote`, IH) → on `Err(Fail)`, `binder_failure` only pushes to `PendingDiagnostic.binders` inside `en.failure` (never mutates `t`, preserves `failureExpr`/`failureNames`); on `Ok`, `terms_node_phys_frame` for `Lam`/`Pi` (no new names).
  - `Val::Neutral(h, sp)`:
    - `Head::Var`: `terms_node_phys_frame` for `Bound`.
    - `Head::Local`: `terms_node_phys_frame` for `Free`.
    - `Head::Proj(n, i, s)`: IH on `s` + `terms_node_phys_frame` for `Proj(n, i, se)` (name-blind for `TermsPhysOK`; **`StoreNamesOK.valNames`** gives `n.val < arenaLen en.env.names` for `TermNamesIn`, Finding F3!).
    - `Head::Const(n, l, _)`: loop of `export_level_phys_frame` + `terms_constant_phys_frame` (name-blind for `TermsPhysOK`; **`StoreNamesOK.valNames`** gives `n.val < arenaLen en.env.names` for `TermNamesIn`, Finding F3!).
    - Spine loop (`nbe.rs:6632-6638`): each iteration runs IH on `a` (preserving `EngineTermsPhysOK` / `EngineNamesOK` and returning `a' < arenaLen t.scope.packed`) then `terms_app_phys_frame` (no new names).
  - Concludes: on **both** `Ok e` and `Err(Fail)`, `EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t` (plus `EngineNamesOK rows en'` when `EngineNamesOK` held at entry); on `Ok e`, `e.val < arenaLen en'.t.scope.packed`; on `Err(Fail)`, `en'.failure = some f` with `FailureExprPhysOK f en'.t.scope` (and `FailureNamesOK f en'.env.names` under `EngineNamesOK`).

#### Step 4 — `nbe::diagnostic` (`nbe/diagnostic.rs:143-367`)
- **`diagnostic_expr_phys_frame`** (`nbe/diagnostic.rs:143-179`, assuming `EngineTermsPhysOK en` — and optionally `EngineNamesOK rows en` — and `e.val < arenaLen en.t.scope.packed`):
  1. `exact_vars(e)` (`:145`): reads `en.t`, mutates only `en.s.exact_vars`, leaves `en.t`, `s.vals`, `s.u.levels` unchanged.
  2. Loop (`:152-163`): each iteration calls either `quote(value)` (Step 3: preserves `EngineTermsPhysOK` / `EngineNamesOK` and `TermsPrefix`, returns `term < arenaLen t.scope.packed`) or `t.node(Sort 0)` (`terms_node_phys_frame`, returns `< arenaLen t.scope.packed`). Thus every `v ∈ values` satisfies `v.val < arenaLen t.scope.packed`!
  3. Optional universe substitution (`:165-177`): exports each level via `export_level_phys_frame` (each resulting `l < arenaLen t.u.levels`), then calls `terms_instantiate_levels_phys_frame` (Step 2 + §2: preserves `TermsPhysOK`, `TermsPrefix`, and under `EngineNamesOK` also `TermNamesIn`, returning `e' < arenaLen t.scope.packed`).
  4. `engine.t.subst_many(e', &values)` (`:178`): all elements of `values` are `< arenaLen t.scope.packed`, so `terms_subst_many_phys_frame` (§2) preserves `StoreOK` (including `ValuesOK` and `BlockOK`!), `LevelArenaWF`, `InstOK`, `TermsPrefix`, and under `EngineNamesOK` also `TermNamesIn`.
- **`diagnostic_term_phys_frame`** (`:181-195`): dispatches to `quote_phys_frame`, `diagnostic_expr_phys_frame`, `terms_app_phys_frame`, and `terms_node_phys_frame` (on `Projection(_, name, _)`, `FailureNamesOK` gives `name.val < arenaLen en.env.names` for the `EngineNamesOK` half).
- **`build_diagnostic_phys_frame`** (`:197-295`): every arm calls only `quote_phys_frame`, `diagnostic_term_phys_frame`, `diagnostic_expr_phys_frame`, `ty_value` (Step 1), and `NodeView::App` projection (`:207`, reading `en.view().view_node(prefix)` — children of an in-range node are in range by `StoreOK.terms.decodes`).
- **`exception_phys_frame`** (`:298-347`): by `partial_induct` on the outer `loop`:
  - `Failure::Error`: returns immediately (`en` unchanged).
  - `Failure::Diagnostic`: `restore_diagnostic_state` (`:83, 305, 308, 341`) writes only `d`, `depth`, `eager`, `probe`, `aborted` (never `t`, `s`, `env`, `locals`); `build_diagnostic_phys_frame` + inner `pending.binders` loop calling `quote_phys_frame` on each `domain` preserves `EngineTermsPhysOK` (and `EngineNamesOK`) ∧ `TermsPrefix` on every iteration and exit (taking `engine.take_failure()` on `Err(Fail)` at `:344`).
- **`error_attach_phys_ok`** (`error.rs:240-298, 347`): `Diagnostic::attach` takes `&Terms` immutably, so `engine.t` is untouched in the name-blind half. For the `EngineNamesOK` half (`ErrorPhysOK`), `Diagnostic::attach` returns at once when the error already has storage (`error.rs:241-243`), so the lemma takes `ErrorNoStorage err` (supplied by `exception`: a `Failure::Error` payload by `FailureExprPhysOK`, a fresh `Error::structured`/`Error::with_presentation` from `build_diagnostic`, or `replace_exception` which clears storage at `error.rs:353-357`), and runs `Importer` from `engine.t` into a fresh `Terms::new()` (`TermsPhysOK.of_new`), calling `target.u.level` (`error.rs:486`), `target.constant` (`:523`), and `target.node` (`:534`). Given `TermsPhysOK terms ∧ TermNamesIn terms env.names`, post-order traversal guarantees every imported child is in range, establishing `ErrorPhysOK err env.names` (`TermsPhysOK st.terms ∧ TermNamesIn st.terms env.names`).
- **`verdict_phys_frame`** (`:349-367`):
  - `Ok value` → `en` unchanged.
  - `Err(Fail)` with `engine.wanted().is_some()` (`:356`) → `en.failure` cleared (`take_failure`), `en.t` unchanged (`storage = none`, so `ErrorPhysOK` holds vacuously).
  - Otherwise → `exception_phys_frame` followed by `error_attach_phys_ok` (`:363`).
  - Concludes `EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t` (and `EngineNamesOK rows en' ∧ ErrorPhysOK err en'.env.names` when `EngineNamesOK` held at entry) on **every** outcome.

#### Step 5 — Top-level `Engine`, `Checker`, and `Error::import` corollaries
- **`engine_terms_phys_frame` and `engine_phys_frame`:** every entry point (`check_decl_type`, `check_decl_value`, `is_level_zero`, `eval_term`, `infer_term`, `level_of_sort`, `is_sort_zero`, `weak_head`, `types_agree`, `read_back`) composes Step 1 (or Step 3 for `read_back`) with Step 4 (`verdict_phys_frame`).
- **`checker_terms_phys_frame` and `checker_phys_frame`:** every `Checker` method composes `engine_terms_phys_frame` / `engine_phys_frame`, `export_level_phys_frame` (`infer_sort`, `check.rs:341`), and the §2 lemmas for `local` (`t.node(Free)`, updating `LocalsIn`), `bind` (`abstract_range`, `abstract_free`, `t.node(Lam/Pi)`, name-blind), `telescope` (`subst_many` with `values` all `< arenaLen packed`), and `named_const` (`synthetic::require` → `env.get(n)?` gives `n.val < arenaLen env.names` by `EnvRows.{map, dense, names}` + `EnvNamesIn`, then `terms_constant_phys_frame`).
- **`error_import_phys_frame`** (`error.rs:366-386`, called at `parse.rs:2592` on a failing batch): `Importer::level` (`error.rs:461-490`) calls `target.u.level(node)` (`:486`), and `Importer::expr` (`:491-535`) calls `target.constant(n, &us)` on `Node::Const` (`:523`) and `target.node(node)` on all other nodes (`:534`). Given `ErrorPhysOK err s.env.names` (guaranteed for every worker-returned error by `engine_phys_frame` / `error_attach_phys_ok` — see §4), post-order traversal feeds in-range handles to `terms_level_phys_frame`, `terms_constant_phys_frame`, and `terms_node_phys_frame`, preserving `TermsPhysOK s.t ∧ TermNamesIn s.t s.env.names ∧ TermsPrefix`.

#### Step 6 — `native::authorized` (`native.rs:165-207`) and `StorePhysOK.strIn` across every rewind
- **`native_authorized_phys_frame`:**
  ```lean
  theorem native_authorized_phys_frame
      {rows : U32 → Option env.Decl} {ev : env.Environment} {ctx : synthetic.Context}
      {t t' : term.Terms} {vs vs' : NativeVerdicts} {n : U32} {answer : Bool}
      (ht : TermsPhysOK t) (htn : TermNamesIn t ev.names)
      (hrows : EnvRows ev rows) (hen : EnvNamesIn rows (arenaLen ev.names))
      (hkeys : NameKeysOK ev) (hctx : ContextNamesIn ctx ev.names)
      (h : native.authorized t ev ctx vs n = ok (answer, t', vs')) :
      TermsFrame t t' ∧ TermNamesIn t' ev.names
  ```
  where `TermsFrame t t'` (`Check/VerifierFrameTheorem.lean:25-30`) gives `TermsPhysOK t'`, **exact arena equality** (`arenaVals` equality on the six node arenas and `u.levels` — stronger than `TermsPrefix`!), the free-bound arena unchanged (`t'.scope.free_bounds = t.scope.free_bounds`), `SameFork` on the others, and `PackingKeep`.
  - **What carries over from trunk `Check/VerifierFrameTheorem.lean` (`4a07cef17c`):** `TermsFrame` (`:25-30`), `SameFork`/`PackingKeep`, the mutual induction skeleton over `{authorized, verify, verify_loop}` (`:151-170`), `verify_loop_op_calls` (`VerifierCalls.lean`), and `verifier_rewind_frame` (`VerifierRewind.lean:122`) / `terms_rewind_restores` (`Check/Transaction.lean:190-201`), with `ArcBaseGetMutLaw` discharged directly as a theorem about `FunsExternal.lean`'s proof-device `Arc.get_mut` (reaching returning runs via §3's transfer condition).
  - **What drops:** `FrameIn.envOK` (`:38`), `HoldsRefusalFrame rows` (`:60`), and `KnownResolutions` (`:62`). Inside `verify` (`native.rs:165-207`):
    1. Recursive dependency calls (`:182-193`) chain by IH (`TermsFrame.trans`).
    2. `Known::new(env, context)` (`:194`) and `boolean(env, &known)` (`:202`) return names `< arenaLen ev.names` by `knownNamesIn_of_new` + `EnvRows` + `EnvNamesIn`; `Closure::of` (`:177`) returns keys of `env.decls` (`EnvNamesIn`).
    3. `Engine::without_native` (`:199`, `nbe.rs:1959`) starts with `Store::default()`, so `EnginePhysOK rows en` holds immediately (with zero `EnvOK`/`StoreInv`).
    4. `verifier.en.t.succ(0)` (`:201`) and every `Verifier` builder (`native.rs:450-509, 1996`: `node` of `Free`/`Nat`/`Sort`/`Pi`/`Lam`, `constant`, `apps`, `abstract_free`) + every schema `Engine` check preserve `EnginePhysOK rows` and `TermsPrefix` on **both** `Some` and `None` outcomes via §2 + Step 5 (`engine_phys_frame`).
    5. `t.rewind(checkpoint)` (`:205`) invokes `verifier_rewind_frame` / `terms_rewind_restores` to restore `TermsFrame t t'`; `TermNamesIn t' ev.names` follows immediately from `TermNamesIn t ev.names` because `arenaVals` are restored identically!
- **Why `StorePhysOK.strIn` survives every `Terms::rewind` in the kernel** (even though `strIn` is not monotone under arena truncation):
  1. `native::verify` (`native.rs:198-205`): `checkpoint = t.checkpoint()` is taken *after* the caller's store was filled (and `verify`'s private `Engine::without_native` store is dropped at `:204`), so rewinding restores `arenaLen t'.scope.packed = arenaLen t.scope.packed` — no handle held by the caller's store is removed.
  2. `validate_signature_rep_frame` applies to either returned verdict. It takes the terms checkpoint before `builtins::validate`, uses the growth and backing frames of that call, and rewinds. It gives `ArenasExtend` in both directions and recovers `Rep` at the original model state. Arena lengths alone leave the flat backing, lease counts, packed hints and storage base length unconstrained. The zero-rank rewind uses `TermsMetaKept` for these fields. At the `instantiate_levels` and `subst_many` steps of diagnostic readback, establish that each call preserves `scope.base_len`. Supply this equality to `PrivGrow.of_growth` along with `TermArenaGrowth` and the store invariants.
  3. `Nested::check_zero_rank` (`inductive.rs:2488-2515`): `t_cp = input.t.checkpoint()` is taken at `:2511`; `check_zero_rank_inner` (`:2519-2565`) dispatches nested families to `zero_rank_nested_family` (`:2592-2663`), does not take the block's package store (`&self, input`), and creates only a local `tmpl_checks = Store::default()` (`inductive.rs:2636-2637`, passed to `Nested::new_template`, then `replace_ctors`, `copy_levels`, `bind`), which is dropped when `zero_rank_nested_family` / `check_zero_rank_inner` returns before `input.t.rewind(t_cp)` at `:2513` restores the exact pre-call `arenaLen` (and `TermNamesIn`) on both `Ok` and `Err`. Because `Nested::new_template` mints synthetic out-of-table template ids (`fresh_local_name`, `:2432-2442`), the body of `check_zero_rank_inner` runs under the name-blind half `EngineTermsPhysOK` (`checker_terms_phys_frame` on a default store), and no store that outlives the call can hold a handle above `t_cp`.
  4. Worker `check_one` (`parse.rs:3571-3605`): dispatches on `StoreAction` from `CheckingBudget::decide`: `StoreAction::Release` (`:3589-3592`) calls `store.release_values()` before `t.rewind(base)`, `StoreAction::Clear` (`:3593-3596`) calls `store.clear()` before `t.rewind(base)`, and `StoreAction::Keep` (`:3597-3602`) checks `if t.checkpoint() != base { store.clear(); t.rewind(base); }`; on `Err` (`:3584-3587`) it returns `Store::default()`. Every `t.rewind(base)` runs after resetting `s.vals = [Unused]` (vacuously `StorePhysOK.strIn`).
  5. `Input::rollback` (`parse/transaction.rs:579-586`): calls `clear_checking_stores()` (`:582`, emptying `self.stores` and resetting `self.package_verdicts`) *before* `self.t.freeze(); self.t.rewind(checkpoint.terms)` (`:585-586`).
  6. *(Off leap's typed path)* `Input::read_inner` (`parse.rs:1046`): `self.t.rewind_nodes(cp.storage)` runs only on the one-shot export reader, with no checking store live.
- **Immediate Milestone 3 payoffs:**
  1. *Non-poisoning refused `query` (`parse/query.rs:54-89`):* after `flush()` succeeds (`:55`), `Checker::new` starts from `Store::with_verdicts` (default `vals`/`u.levels`, so `StorePhysOK` holds trivially), `answer` runs `checker_phys_frame` + `terms_subst_many_phys_frame` + `terms_abstract_range_phys_frame`, `native::authorized` (`:84`) runs `native_authorized_phys_frame` (Step 6, keeping `arenaVals` equal and preserving `StorePhysOK.strIn`), and `ck.into_parts()` returns `t'` satisfying `TermsPhysOK t' ∧ TermNamesIn t' s.env.names ∧ TermsPrefix s.t t'` on **both `Ok` and `Err`** — preserving full `Rep s' k` (all term-store caches included) after a refused query without rewinding!
  2. *Poisoning refused `declare(Inductive)` / `declare(Quotient)` / Finding C:* on `Err`, `native::record` runs `native_authorized_phys_frame` and `ck.into_parts()` yields `TermsPhysOK t' ∧ TermNamesIn t' s.env.names ∧ TermsPrefix s.t t'` directly, discharging `RepFailed` without any `Err`-path checker frame, `EnvOK`, or `StoreInv`.

---

## 4. Worker forks (`Terms::fork_leased` and `base_len > 0`)

**Does `engine_phys_frame` hold on a worker's fork (`base_len > 0`)?** **Yes, verbatim.**
- In `Terms::fork_leased` (`term.rs:144-155`) and `Storage::fork_leased` (`scope_backend.rs:2654-2695`), the fork shares the frozen base of all seven storage arenas (`packed`, `extra`, `level_args`, `wide_masks`, `nats`, `strs`, `free_bounds`), `hints`, and `u.{levels, map}`, clears `free_tail` (`free_tail_base = usize::MAX`), `subst_cache`/`abstract_cache`/`block_cache`/`values`/`instantiated`/`instance_params`/`instance_levels`, forks `free_names`, and sets `base_len := self.packed.len()`.
- None of `StoreOK`, `LevelArenaWF`, `InstOK`, `TermNamesIn`, or any §2 frame lemma depends on `base_len = 0`: `Storage::node` uses `base_len` only to choose `include_base` in `find_hinted`, and every hint hit is still validated by `matches_hint` (`Storage::same_packed`, `scope_backend.rs:1524`). Likewise, `EnginePhysOK.frozen` (`en.packed <+: arenaVals en.t.scope.packed ∧ en.extra <+: arenaVals en.t.scope.extra`) holds immediately on a worker's `Engine::new` because `Terms::freeze` precedes `fork_leased` (`parse.rs:2750, 2828`).
- **Exact role of worker forks in Milestone 4:**
  - On an **accepted** batch, every worker's private `Terms` fork is dropped before `t.retire(lease)` (`parse.rs:2558, 2836, 2893`), so `Input.t` is untouched (only frozen and unleased).
  - On a **refused** batch, the failing worker calls `Error::attach(&mut engine.t, engine.env)` (`nbe/diagnostic.rs:363`) on its private fork, and `settle_batch` imports that error's `storage.terms` into `Input.t` via `err.import(&mut self.t)` (`parse.rs:2592`). Running `engine_phys_frame` + `native_authorized_phys_frame` on the worker's fork gives `ErrorPhysOK err env.names` (via `error_attach_phys_ok`), which feeds `error_import_phys_frame` (§3.2 Step 5) to establish `RepPhysFailed` on `Input.t` after `err.import`. (And whenever a worker rewinds via `check_one` at `parse.rs:3591, 3595, 3600`, `StorePhysOK.strIn` survives by §3.2 Step 6.)

**From a returned range to a checked job.** For a successful `check_one`, `check_one_ok` identifies the underlying successful `check_job`. Supply that job’s semantic result and the store frame for its actual budget action. Instantiate the invariant of `check_positions_ok` and `worker_run_ok` with these facts. At each `cover`, `cover_spec` shows that a position in the new ranges was already covered or is the position just checked. At settlement, `covered_indices_sound` relates each newly set bit to a reported range and its index in the order array. The batch’s success checks then account for every job.

**The worker's rewind.** `check_job_phys_frameP` concludes `TermsBackingKept t t'` (`Session/Transactions.lean`) beside the physical frame, for either verdict: the check keeps the term store's base length and whether its universe map's base is mapped, which is what `check_one` needs to bound its `t.rewind(base)` and to conclude `TermsForkEq t' t` after a successful job (`check_one_phys_frameP`).

**Returning stores to the pool.** A successful wait supplies the outcome of the submitted work. Use `settle_worker_outcome_ok` on its no-failure branch and handle disconnection and refusal separately. The key of a returned store is read off the run: `check_job_verdict_knownP` gives `store.verdict_known = job.context.known`, because `store_for_context` selects a store with the job context's key, `check_declaration` asserts that this context is not live (`check.rs:28`), and a check under such a context keeps the store's key. `worker_store_at_base` takes that key and the store's generation tag and returns the store's interpretation over the parent: a retained store is transported when the worker's node arenas equal the parent's raw values (`TermArenasEq`) and their level cells agree, and a trimmed store (`release_values` or `clear`) starts from the empty ghost with the same key. An empty initial verdict map admits `seed_pool_fresh`; for a nonempty seed, transport `HolderOK` for the copied verdicts. If dispatch stops after starting some workers, `WorkerReturns.waited` identifies a returned store and `abandoned_pool` carries the pool predicate through the join loop. Retire each worker’s lease and the batch snapshot before recovering the boundary invariant.
