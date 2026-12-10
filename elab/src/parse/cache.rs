//! Dependency parser tables and their compiled graph. Thunks are numbered so their sharing and cycles survive
//! serialization; expressions refer to the dependency snapshot's fixed base or to a serialized persisted-expression
//! payload (when the dependency snapshot loads constants lazily on demand).
use super::eval::{Head, Th, Thunk, V};
use super::parsers::Parsers;
use super::stx::Stx;
use crate::env::{Const, Env, Kind, Store};
use crate::expr::Expr;
use crate::name::{Name, Names, NameDelta};
use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};
use std::cell::RefCell;
use std::path::Path;
use std::rc::Rc;

#[derive(Clone, Copy, Serialize, Deserialize)]
enum StoredExpr {
    Fixed(u32),
    Persisted(u32),
}

#[derive(Serialize, Deserialize)]
enum Value {
    Nat(u64), Str(Rc<str>), Name(Name), P(u32), Fn(u32), PInfo(u32), Stx(Stx),
    Clo(Vec<u32>, StoredExpr), App(Head, Vec<u32>), Erased,
}

#[derive(Serialize, Deserialize)]
enum Suspended {
    Val(Value), Lazy(Vec<u32>, StoredExpr), Busy,
}

#[derive(Serialize, Deserialize)]
struct Saved {
    names: NameDelta,
    exprs: Vec<u8>,
    parsers: Parsers,
    closures: Vec<Value>,
    aliases: FxHashMap<Name, Value>,
    thunks: Vec<Suspended>,
}

#[derive(Serialize, Deserialize)]
struct SavedExport {
    names: NameDelta,
    builtin: String,
    modules: FxHashMap<String, super::state::Module>,
}

/// Restore the parser export's interned names before restoring tables that refer to them.
pub fn load_export(path: &Path, names: &mut Names) -> Option<super::state::Export> {
    let bytes = match std::fs::read(path) {
        Ok(bytes) => bytes,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return None,
        Err(e) => panic!("{}: {e}", path.display()),
    };
    let export: SavedExport = bincode::deserialize(&bytes).expect("cached parser export");
    export.names.restore(names);
    Some(super::state::Export::from_modules(serde_json::from_str(&export.builtin).expect("builtin parsers"), export.modules))
}

pub fn save_export(path: &Path, names: &Names, first_name: usize, mut export: super::state::Export) -> super::state::Export {
    let saved = SavedExport { names: NameDelta::capture(names, first_name), builtin: export.builtin.to_string(), modules: std::mem::take(&mut export.modules) };
    crate::env::replace(path, &bincode::serialize(&saved).expect("serialize parser export")).expect("save parser export");
    export.modules = saved.modules;
    export
}

struct Encoder<'a> {
    st: &'a Store,
    ids: FxHashMap<usize, u32>,
    pending: Vec<Th>,
    expr_ids: FxHashMap<Expr, u32>,
    exprs: Vec<Expr>,
}

impl<'a> Encoder<'a> {
    fn new(st: &'a Store) -> Self {
        Self { st, ids: FxHashMap::default(), pending: Vec::new(), expr_ids: FxHashMap::default(), exprs: Vec::new() }
    }
    fn expr(&mut self, e: Expr) -> StoredExpr {
        if !self.st.ex.is_persisted(e) {
            return StoredExpr::Fixed(e.0);
        }
        let next = self.exprs.len() as u32;
        let idx = *self.expr_ids.entry(e).or_insert_with(|| {
            self.exprs.push(e);
            next
        });
        StoredExpr::Persisted(idx)
    }
    fn env(&mut self, env: &[Th]) -> Vec<u32> {
        env.iter().map(|t| {
            let next = self.pending.len() as u32;
            *self.ids.entry(t.identity_key()).or_insert_with(|| {
                self.pending.push(t.clone());
                next
            })
        }).collect()
    }
    fn value(&mut self, v: &V) -> Value {
        match v {
            V::Nat(n) => Value::Nat(*n), V::Str(s) => Value::Str(Rc::from(s.as_str())), V::Name(n) => Value::Name(*n),
            V::P(p) => Value::P(*p), V::Fn(p) => Value::Fn(*p), V::PInfo(p) => Value::PInfo(*p),
            V::Stx(s) => Value::Stx(s.clone()), V::Erased => Value::Erased,
            V::Clo(env, e) => Value::Clo(self.env(env), self.expr(*e)), V::App(h, env) => Value::App(*h, self.env(env)),
        }
    }
    fn finish(&mut self) -> Vec<Suspended> {
        let mut out = Vec::new();
        while out.len() < self.pending.len() {
            let t = self.pending[out.len()].clone();
            out.push(match &t {
                Th::FrozenVal(v) => Suspended::Val(self.value(v)),
                Th::FrozenLazy(env, e) => Suspended::Lazy(self.env(env), self.expr(*e)),
                Th::Live(rc) => match &*rc.borrow() {
                    Thunk::Val(v) => Suspended::Val(self.value(v)),
                    Thunk::Lazy(env, e) => Suspended::Lazy(self.env(env), self.expr(*e)),
                    Thunk::Busy => Suspended::Busy,
                },
            });
        }
        out
    }
}

fn resolve_expr(e: StoredExpr, exprs: &[Expr]) -> Expr {
    match e {
        StoredExpr::Fixed(raw) => Expr(raw),
        StoredExpr::Persisted(idx) => exprs[idx as usize],
    }
}

fn value(v: Value, thunks: &[Th], exprs: &[Expr]) -> V {
    let env = |ids: Vec<u32>| crate::shared::Shared::from(ids.into_iter().map(|i| thunks[i as usize].clone()).collect::<Vec<_>>());
    match v {
        Value::Nat(n) => V::Nat(n), Value::Str(s) => V::Str(s.into()), Value::Name(n) => V::Name(n),
        Value::P(p) => V::P(p), Value::Fn(p) => V::Fn(p), Value::PInfo(p) => V::PInfo(p),
        Value::Stx(s) => V::Stx(s), Value::Erased => V::Erased,
        Value::Clo(ids, e) => V::Clo(env(ids), resolve_expr(e, exprs)), Value::App(h, ids) => V::App(h, env(ids)),
    }
}

/// Write a dependency-only parser environment before any source module is elaborated. The destination is
/// tied to the dependency snapshot and parser export by the build driver.
pub fn save(path: &Path, st: &Store, first_name: usize, mut ps: Parsers) -> Parsers {
    let mut encoder = Encoder::new(st);
    let closures = ps.g.closures.iter().map(|v| encoder.value(v)).collect();
    let aliases = ps.aliases.iter().map(|(&n, v)| (n, encoder.value(v))).collect();
    let thunks = encoder.finish();
    let exprs = if encoder.exprs.is_empty() {
        Vec::new()
    } else {
        let dummy: Vec<Const> = encoder.exprs.iter().map(|&ty| Const {
            name: Name::ANON,
            lparams: Vec::new(),
            ty,
            kind: Kind::Axiom,
            unsafe_: false,
        }).collect();
        let refs: Vec<&Const> = dummy.iter().collect();
        crate::build::const_section::write(st, &refs, &Env::new(Vec::new()))
    };
    let names = NameDelta::capture(&st.names, first_name);
    ps.g.retain_decl_infos();
    // The archive borrows the live parser state through serialization, without making a second graph.
    let saved = Saved { names, exprs, parsers: ps, closures, aliases, thunks };
    let bytes = bincode::serialize(&saved).expect("serialize dependency parsers");
    crate::env::replace(path, &bytes).expect("save dependency parsers");
    ps = saved.parsers;
    ps.release_dependency_scratch();
    ps
}

pub fn load(path: &Path, st: &mut Store) -> Option<Parsers> {
    let bytes = match std::fs::read(path) {
        Ok(bytes) => bytes,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return None,
        Err(e) => panic!("{}: {e}", path.display()),
    };
    let saved: Saved = bincode::deserialize(&bytes).expect("dependency parsers");
    saved.names.restore(&mut st.names);
    let exprs: Vec<Expr> = if saved.exprs.is_empty() {
        Vec::new()
    } else {
        let (consts, _, _) = crate::build::const_section::read_all(st, 0, &saved.exprs, &FxHashMap::default(), true);
        consts.into_iter().map(|c| c.ty).collect()
    };
    let thunks: Vec<Th> = saved.thunks.iter().map(|_| Th::live(Thunk::Busy)).collect();
    for (t, saved) in thunks.iter().zip(saved.thunks) {
        let Th::Live(rc) = t else { unreachable!() };
        *rc.borrow_mut() = match saved {
            Suspended::Val(v) => Thunk::Val(value(v, &thunks, &exprs)),
            Suspended::Lazy(ids, e) => Thunk::Lazy(crate::shared::Shared::from(ids.into_iter().map(|i| thunks[i as usize].clone()).collect::<Vec<_>>()), resolve_expr(e, &exprs)),
            Suspended::Busy => Thunk::Busy,
        };
    }
    let mut ps = saved.parsers;
    ps.g.closures = saved.closures.into_iter().map(|v| value(v, &thunks, &exprs)).collect();
    ps.aliases = saved.aliases.into_iter().map(|(n, v)| (n, value(v, &thunks, &exprs))).collect();
    Some(ps)
}

/// Runtime parser handles belong to this process; their declarations and graph arguments are persistent.
pub fn bind(ps: &mut Parsers, src: &mut super::parsers::Src) {
    let mut apps: Vec<_> = ps.g.lean_apps.iter().map(|(key, &p)| (key.clone(), p)).collect();
    apps.sort_by_key(|(_, p)| *p);
    for ((parser, args), p) in apps {
        let (h, _) = src.lean_eval(parser, &args, &mut ps.g).expect("restore Lean parser");
        let super::engine::P::Lean(old, _, _) = &mut ps.g.nodes[p as usize] else { panic!("cached Lean parser node") };
        *old = h;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parser_export_restores_names_entries_and_visibility() {
        let path = std::env::temp_dir().join(format!("leap-parser-plan-{}", std::process::id()));
        let mut names = Names::new();
        names.of("Snapshot.existing");
        let first = names.len();
        let source = concat!(
            "{\"builtin\":{\"tokens\":[\"sample\"]}}\n",
            "{\"module\":[\"Dep\"],\"imports\":[],\"entries\":[{\"parser\":[\"Dep\",7,\"syntax\"],\"cat\":[\"term\"],\"prio\":42,\"scoped\":[\"Dep\"]}]}\n",
            "{\"module\":[\"Project\"],\"imports\":[{\"module\":[\"Dep\"],\"exported\":true}],\"entries\":[]}\n",
        );
        let original = super::super::state::Export::from_jsonl(source, &mut names);
        let original = save_export(&path, &names, first, original);
        let mut restored_names = Names::new();
        restored_names.of("Snapshot.existing");
        let restored = load_export(&path, &mut restored_names).unwrap();
        assert_eq!(restored_names.len(), names.len());
        for i in 0..names.len() {
            assert_eq!(restored_names.display(Name(i as u32)), names.display(Name(i as u32)));
        }
        assert_eq!(restored.builtin, original.builtin);
        let imports = vec![super::super::state::Import { module: "Project".into(), exported: true, all: false }];
        assert_eq!(restored.parser_sources(&imports), original.parser_sources(&imports));
        for (module, entries) in original.modules {
            assert_eq!(bincode::serialize(&restored.modules[&module]).unwrap(), bincode::serialize(&entries).unwrap());
        }
        std::fs::remove_file(path).unwrap();
    }

    #[test]
    fn thunk_archive_preserves_shared_environments_and_lazy_expressions() {
        use crate::shared::Shared;
        let st = Store::empty();
        let shared = Th::live(Thunk::Val(V::Nat(7)));
        let lazy = Th::live(Thunk::Lazy(Shared::from(vec![shared.clone()]), Expr(123)));
        let original = V::Clo(Shared::from(vec![shared.clone(), lazy.clone(), shared]), Expr(456));
        let mut encoder = Encoder::new(&st);
        let root = encoder.value(&original);
        let saved = encoder.finish();
        assert_eq!(saved.len(), 2);
        assert!(encoder.exprs.is_empty());
        let bytes = bincode::serialize(&(root, saved)).unwrap();
        let (root, saved): (Value, Vec<Suspended>) = bincode::deserialize(&bytes).unwrap();
        let thunks: Vec<Th> = saved.iter().map(|_| Th::live(Thunk::Busy)).collect();
        for (t, saved) in thunks.iter().zip(saved) {
            let Th::Live(cell) = t else { unreachable!() };
            *cell.borrow_mut() = match saved {
                Suspended::Val(v) => Thunk::Val(value(v, &thunks, &[])),
                Suspended::Lazy(ids, e) => Thunk::Lazy(Shared::from(ids.into_iter().map(|i| thunks[i as usize].clone()).collect::<Vec<_>>()), resolve_expr(e, &[])),
                Suspended::Busy => unreachable!(),
            };
        }
        let V::Clo(env, e) = value(root, &thunks, &[]) else { panic!("closure") };
        assert_eq!(e.0, 456);
        assert!(Th::ptr_eq(&env[0], &env[2]));
        let Th::Live(lazy_cell) = &env[1] else { panic!("live thunk") };
        let Thunk::Lazy(captured, e) = &*lazy_cell.borrow() else { panic!("lazy expression") };
        assert_eq!(e.0, 123);
        assert!(Th::ptr_eq(&env[0], &captured[0]));
    }

    #[test]
    fn parser_cache_roundtrips_persisted_expressions_on_lazy_store() {
        use crate::expr::{E, Node};
        use crate::level::Levels;
        let path = std::env::temp_dir().join(format!("leap-parser-cache-persisted-{}", std::process::id()));
        let mut st = Store::empty();
        st.names.of("Snapshot.existing");
        let first_name = st.names.len();
        let mut ps = Parsers::empty(&mut st.names);
        let sym = st.names.of("MyPkg.myParser");
        let s_id = st.ex.strs.persist_shared("tok".into());
        let c_expr = st.ex.intern_persisted(&st.lv, Node::of(E::Const(sym, Levels(0)))).unwrap();
        let s_expr = st.ex.intern_persisted(&st.lv, Node::of(E::Str(s_id))).unwrap();
        let app_expr = st.ex.intern_persisted(&st.lv, Node::of(E::App(c_expr, s_expr))).unwrap();
        assert!(st.ex.is_persisted(app_expr));
        let lazy_th = Th::live(Thunk::Lazy(crate::shared::Shared::from(Vec::new()), s_expr));
        ps.g.closures.push(V::Clo(crate::shared::Shared::from(vec![lazy_th]), app_expr));
        ps.aliases.insert(sym, V::Clo(crate::shared::Shared::from(Vec::new()), c_expr));
        let _ps = save(&path, &st, first_name, ps);

        // Reload into a fresh store with an empty base and an empty persisted segment (like a lazy deps_snapshot).
        let mut fresh = Store::empty();
        fresh.names.of("Snapshot.existing");
        let restored = load(&path, &mut fresh).unwrap();
        std::fs::remove_file(&path).unwrap();
        assert_eq!(fresh.names.len(), st.names.len());
        let V::Clo(env, restored_app) = &restored.g.closures[0] else { panic!("restored closure") };
        assert!(fresh.ex.is_persisted(*restored_app));
        let E::App(rf, ra) = fresh.ex.get(*restored_app) else { panic!("restored app") };
        let E::Const(rn, _) = fresh.ex.get(rf) else { panic!("restored const") };
        assert_eq!(fresh.names.display(rn), "MyPkg.myParser");
        let E::Str(rs) = fresh.ex.get(ra) else { panic!("restored str") };
        assert_eq!(&*fresh.ex.strs[rs as usize], "tok");
        let Th::Live(lazy_cell) = &env[0] else { panic!("restored live thunk") };
        let Thunk::Lazy(_, lazy_e) = &*lazy_cell.borrow() else { panic!("restored lazy thunk") };
        assert_eq!(*lazy_e, ra);
        let V::Clo(_, alias_e) = &restored.aliases[&sym] else { panic!("restored alias") };
        assert_eq!(*alias_e, rf);
    }
}
