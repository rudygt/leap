//! The parser state a file starts from: the builtin state, and the parser-extension entries of the modules in
//! its import closure with the imports that decide which of them a file sees. `ParseExport.lean`'s output
//! provides them for stock's modules; a driver adds the modules it builds itself ([`Export::add`]).
use super::engine::Behavior;
use crate::name::{Name, Names};
use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::Value;
use std::rc::Rc;

/// A parser-extension entry (Lean's `ParserExtension.OLeanEntry`): the parser of a
/// `Parser`, `TrailingParser`, `ParserDescr` or `TrailingParserDescr` declaration is read from the
/// environment.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Entry {
    Token(crate::parse::tokens::TokenStr),
    /// A syntax node kind (`isValidSyntaxNodeKind`).
    Kind(Name),
    Category { cat: Name, decl: Name, behavior: Behavior },
    Parser { cat: Name, decl: Name, prio: u32 },
}

/// A direct import and the flags controlling the visibility of parser entries.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Import<T = String> {
    pub module: T,
    pub exported: bool,
    pub all: bool,
}

/// What a module contributes to its importers' parser state.
#[derive(Clone, Default, serde::Serialize, serde::Deserialize)]
pub struct Module {
    /// The modules it imports, in order.
    pub imports: Vec<Import>,
    /// Its exported entries in the order it added them, each global or scoped to a namespace.
    pub entries: Vec<(Option<Name>, Entry)>,
}

#[derive(Default)]
pub struct Export {
    /// The builtin state as `ParseExport.lean` writes it: Lean's builtin initializers and stock's tables.
    pub builtin: Value,
    pub modules: FxHashMap<String, Module>,
    sealed_modules: Option<&'static FxHashMap<String, Module>>,
    lane_mode: bool,
    lane_modules: crate::shared::LaneMap<crate::shared::SharedStr, Option<Module>>,
    graph: ImportGraph,
}

/// Module names resolved once to indices for the two traversals of parser visibility.
#[derive(Default)]
struct ImportGraph {
    index: FxHashMap<String, usize>,
    nodes: Vec<ImportNode>,
    sealed_index: Option<&'static FxHashMap<String, usize>>,
    sealed_nodes: Option<&'static [ImportNode]>,
    lane_mode: bool,
    lane_index: crate::shared::LaneMap<crate::shared::SharedStr, usize>,
    lane_nodes: crate::shared::AppendVec<ImportNode>,
    lane_overrides: crate::shared::FrozenMap<usize, ImportNode>,
}

#[derive(Clone)]
struct ImportNode {
    name: crate::shared::SharedStr,
    imports: crate::shared::Shared<Vec<Import<usize>>>,
    /// An immutable dependency whose import fold is the identity.
    empty_dependency: bool,
}

impl ImportGraph {
    fn layer_for_lane(&mut self) {
        if self.lane_mode {
            self.lane_index.layer_for_lane();
            self.lane_nodes.layer_for_lane();
            self.lane_overrides.layer_for_lane();
        } else {
            self.lane_mode = true;
            for node in &mut self.nodes {
                node.name.freeze();
                node.imports.freeze();
            }
            self.lane_index.freeze_base();
            self.lane_nodes.freeze();
            self.lane_overrides.freeze();
            self.lane_overrides.enable_reclaim();
        }
    }

    fn view(sealed: &'static Self) -> Self {
        Self {
            index: FxHashMap::default(),
            nodes: Vec::new(),
            sealed_index: Some(sealed.sealed_index.unwrap_or(&sealed.index)),
            sealed_nodes: Some(sealed.sealed_nodes.unwrap_or(sealed.nodes.as_slice())),
            lane_mode: true,
            lane_index: crate::shared::LaneMap::view(&sealed.lane_index),
            lane_nodes: crate::shared::AppendVec::view(&sealed.lane_nodes),
            lane_overrides: crate::shared::FrozenMap::view(&sealed.lane_overrides),
        }
    }

    #[inline]
    fn base_index(&self) -> &FxHashMap<String, usize> {
        self.sealed_index.unwrap_or(&self.index)
    }

    #[inline]
    fn base_nodes(&self) -> &[ImportNode] {
        self.sealed_nodes.unwrap_or(self.nodes.as_slice())
    }

    #[inline]
    fn len(&self) -> usize {
        self.base_nodes().len() + self.lane_nodes.len()
    }

    #[inline]
    fn index_of(&self, name: &str) -> Option<usize> {
        if self.lane_mode
            && let Some(&i) = self.lane_index.get(name)
        {
            return Some(i);
        }
        self.base_index().get(name).copied()
    }

    #[inline]
    fn node(&self, i: usize) -> &ImportNode {
        let base_nodes = self.base_nodes();
        let base = base_nodes.len();
        if i >= base {
            return &self.lane_nodes[i - base];
        }
        if self.lane_mode
            && let Some(ov) = self.lane_overrides.get(&i)
        {
            return ov;
        }
        &base_nodes[i]
    }

    fn node_mut(&mut self, i: usize) -> &mut ImportNode {
        let base = self.base_nodes().len();
        if i >= base {
            return self.lane_nodes.get_mut(i - base).expect("lane node");
        }
        if self.lane_mode {
            let base_node = &self.sealed_nodes.unwrap_or(self.nodes.as_slice())[i];
            return self.lane_overrides.entry_or_insert_with(i, || base_node.clone());
        }
        &mut self.nodes[i]
    }

    fn intern(&mut self, name: &str) -> usize {
        if let Some(i) = self.index_of(name) { return i; }
        let i = self.len();
        if self.lane_mode {
            let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
            let mut s = crate::shared::SharedStr::from(name);
            if leap_sys::allocator::zygote_routing() {
                s.freeze();
            }
            let node = ImportNode {
                name: s.clone(),
                imports: crate::shared::Shared::immutable(Vec::new()),
                empty_dependency: false,
            };
            self.lane_nodes.push(node);
            self.lane_index.insert(s, i);
        } else {
            let node = ImportNode {
                name: name.into(),
                imports: crate::shared::Shared::from(Vec::new()),
                empty_dependency: false,
            };
            self.nodes.push(node);
            self.index.insert(name.into(), i);
        }
        i
    }

    fn set(&mut self, name: &str, module: &Module) {
        let _shared = (self.lane_mode && leap_sys::allocator::zygote_routing()).then(leap_sys::allocator::enter_zygote_shared);
        let i = self.intern(name);
        let imports: Vec<Import<usize>> = module.imports.iter().map(|edge| Import {
            module: self.intern(&edge.module), exported: edge.exported, all: edge.all,
        }).collect();
        let imports = if self.lane_mode && leap_sys::allocator::zygote_routing() {
            crate::shared::Shared::immutable(imports)
        } else {
            crate::shared::Shared::from(imports)
        };
        let n = self.node_mut(i);
        n.imports = imports;
        n.empty_dependency = false;
    }

    fn post_order(&self, i: usize, done: &mut [bool], out: &mut Vec<usize>) {
        if std::mem::replace(&mut done[i], true) { return; }
        for edge in &self.node(i).imports { self.post_order(edge.module, done, out); }
        out.push(i);
    }
}

/// A name as `ParseExport.lean` writes it (its components), interned.
pub fn name_in(names: &mut Names, v: &Value) -> Name {
    let mut n = Name::ANON;
    for p in v.as_array().expect("name") {
        n = match p {
            Value::String(s) => names.str(n, s),
            Value::Number(k) => names.num(n, k.as_u64().expect("name component")),
            _ => panic!("name component {p}"),
        };
    }
    n
}

pub fn name_of(v: &Value) -> String {
    let parts: Vec<String> = v.as_array().map_or(Vec::new(), |a| a.iter().map(|p| p.as_str().map_or_else(|| p.to_string(), str::to_string)).collect());
    parts.join(".")
}

pub fn behavior_of(v: &Value) -> Behavior {
    match v.as_str() {
        Some("default") => Behavior::Default,
        Some("symbol") => Behavior::Symbol,
        _ => Behavior::Both,
    }
}

/// An entry as `ParseExport.lean` writes it, with its namespace if scoped.
pub(crate) fn entry_of(names: &mut Names, e: &Value) -> Option<(Option<Name>, Entry)> {
    let entry = if let Some(t) = e.get("token").and_then(Value::as_str) {
        Entry::Token(t.into())
    } else if let Some(k) = e.get("kind") {
        Entry::Kind(name_in(names, k))
    } else if let Some(c) = e.get("category") {
        Entry::Category { cat: name_in(names, c), decl: name_in(names, &e["decl"]), behavior: behavior_of(&e["behavior"]) }
    } else if let Some(d) = e.get("parser") {
        Entry::Parser { cat: name_in(names, &e["cat"]), decl: name_in(names, d), prio: e["prio"].as_u64().expect("priority") as u32 }
    } else {
        return None;
    };
    Some((e.get("scoped").map(|ns| name_in(names, ns)), entry))
}

impl Export {
    pub fn from_modules(builtin: Value, modules: FxHashMap<String, Module>) -> Self {
        let mut graph = ImportGraph::default();
        for (name, module) in &modules { graph.set(name, module); }
        Self { builtin, modules, sealed_modules: None, lane_mode: false, lane_modules: crate::shared::LaneMap::default(), graph }
    }
    pub fn layer_for_lane(&mut self) {
        if self.lane_mode {
            self.lane_modules.layer_for_lane();
        } else {
            self.lane_mode = true;
            self.lane_modules.freeze_base();
        }
        self.graph.layer_for_lane();
    }
    #[allow(dead_code)]
    pub(crate) fn view(sealed: &'static Self) -> Self {
        Self {
            builtin: Value::Null,
            modules: FxHashMap::default(),
            sealed_modules: Some(sealed.sealed_modules.unwrap_or(&sealed.modules)),
            lane_mode: true,
            lane_modules: crate::shared::LaneMap::view(&sealed.lane_modules),
            graph: ImportGraph::view(&sealed.graph),
        }
    }
    #[inline]
    pub fn get(&self, name: &str) -> Option<&Module> {
        if self.lane_mode
            && let Some(entry) = self.lane_modules.get(name)
        {
            return entry.as_ref();
        }
        self.sealed_modules.unwrap_or(&self.modules).get(name)
    }
    pub fn load(path: &str, names: &mut Names) -> Export {
        let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{path}: {e}"));
        Self::from_jsonl(&text, names)
    }
    pub fn from_jsonl(text: &str, names: &mut Names) -> Export {
        let mut out = Export::default();
        for line in text.lines() {
            let v: Value = serde_json::from_str(line).expect("export line");
            if let Some(b) = v.get("builtin") {
                out.builtin = b.clone();
                continue;
            }
            let imports = v["imports"].as_array().unwrap().iter().map(|i| Import {
                module: name_of(&i["module"]), exported: i["exported"] == true, all: i["all"] == true,
            }).collect();
            let entries = v["entries"].as_array().unwrap().iter().filter_map(|e| entry_of(names, e)).collect();
            out.add(name_of(&v["module"]), Module { imports, entries });
        }
        out
    }
    /// Add a module, or replace the one of that name.
    pub fn add(&mut self, name: String, m: Module) {
        self.graph.set(&name, &m);
        if self.lane_mode {
            let mut key = crate::shared::SharedStr::from(name);
            if leap_sys::allocator::zygote_routing() {
                key.freeze();
            }
            self.lane_modules.insert(key, Some(m));
        } else {
            self.modules.insert(name, m);
        }
    }
    pub fn remove(&mut self, name: &str) -> Option<Module> {
        let module = if self.lane_mode {
            let prev = self.lane_modules.get(name).cloned();
            match prev {
                Some(opt) => {
                    let mut key = crate::shared::SharedStr::from(name);
                    if leap_sys::allocator::zygote_routing() { key.freeze(); }
                    self.lane_modules.insert(key, None);
                    opt?
                }
                None => {
                    if !self.sealed_modules.unwrap_or(&self.modules).contains_key(name) {
                        return None;
                    }
                    let mut key = crate::shared::SharedStr::from(name);
                    if leap_sys::allocator::zygote_routing() { key.freeze(); }
                    self.lane_modules.insert(key, None);
                    Module::default()
                }
            }
        } else {
            self.modules.remove(name)?
        };
        if let Some(idx) = self.graph.index_of(name) {
            let node = self.graph.node_mut(idx);
            node.imports = crate::shared::Shared::from(Vec::new());
            node.empty_dependency = false;
        }
        Some(module)
    }
    /// Project modules delimit the dependency prefix even when stock exported no parser entries for
    /// them. Their own builds can introduce categories used when later parser entries are compiled.
    pub fn omit_empty_dependencies(&mut self, dependencies: &[String]) {
        for name in dependencies {
            if self.get(name).is_some_and(|m| m.entries.is_empty())
                && let Some(idx) = self.graph.index_of(name)
            {
                self.graph.node_mut(idx).empty_dependency = true;
            }
        }
    }
    /// Mark a finished build module with no parser entries so `parser_sources` omits it just like empty dependencies.
    pub fn mark_empty_built(&mut self, name: &str) {
        if self.get(name).is_some_and(|m| m.entries.is_empty())
            && let Some(idx) = self.graph.index_of(name)
        {
            self.graph.node_mut(idx).empty_dependency = true;
        }
    }

    /// The modules every importer of module `m` sees before it: those `m` imports publicly, and theirs, transitively.
    pub fn public_closure(&self, m: &str) -> Vec<&str> {
        let _priv = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_private);
        let graph = &self.graph;
        let Some(root) = graph.index_of(m) else { return Vec::new() };
        let mut seen = vec![false; graph.len()];
        let mut stack: Vec<usize> = graph.node(root).imports.iter().filter(|e| e.exported).map(|e| e.module).collect();
        let mut out = Vec::new();
        while let Some(i) = stack.pop() {
            if std::mem::replace(&mut seen[i], true) { continue; }
            out.push(graph.node(i).name.as_str());
            stack.extend(graph.node(i).imports.iter().filter(|e| e.exported).map(|e| e.module));
        }
        out
    }
    /// Visible sources of parser entries, in Lean's postorder. Both traversals include empty modules:
    /// their exports decide visibility and their private imports can decide the order of two visible sources.
    pub fn parser_sources<'s>(&'s self, imports: &'s [Import]) -> Vec<&'s str> {
        let graph = &self.graph;
        // An ordinary import exposes public imports. An `import all` exposes every direct
        // import, with private access continuing only across further `import all` edges.
        let mut access = vec![0u8; graph.len()];
        let mut stack: Vec<_> = imports.iter().filter_map(|e| Some((graph.index_of(&e.module)?, e.all))).collect();
        while let Some((i, all)) = stack.pop() {
            let level = if all { 2 } else { 1 };
            if access[i] >= level { continue; }
            access[i] = level;
            stack.extend(graph.node(i).imports.iter().filter(|e| e.exported || all).map(|e| (e.module, all && e.all)));
        }
        let mut order = Vec::new();
        let mut done = vec![false; graph.len()];
        let mut missing = FxHashSet::default();
        let mut out = Vec::new();
        for edge in imports {
            let m = &edge.module;
            if let Some(i) = graph.index_of(m) {
                graph.post_order(i, &mut done, &mut order);
                out.extend(order.drain(..).filter(|&j| access[j] != 0 && !graph.node(j).empty_dependency).map(|j| graph.node(j).name.as_str()));
            } else if missing.insert(m.as_str()) {
                out.push(m.as_str());
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ordinary(module: &str) -> Import {
        Import { module: module.into(), exported: true, all: false }
    }

    #[test]
    fn import_all_upgrades_a_public_path_and_stops_at_ordinary_imports() {
        let edges = |name: &str, exported, all| Import { module: name.into(), exported, all };
        let mut export = Export::default();
        let module = |imports| Module { imports, entries: Vec::new() };
        export.add("B".into(), module(vec![edges("Private", false, false), edges("Inner", false, true)]));
        export.add("Private".into(), module(vec![edges("Hidden", false, true)]));
        export.add("Inner".into(), module(vec![edges("Visible", false, false)]));
        export.add("A".into(), module(vec![edges("B", true, false), edges("B", false, true)]));
        assert_eq!(export.parser_sources(&[ordinary("A")]), ["B", "A"]);
        for paths in [[ordinary("A"), edges("A", false, true)], [edges("A", false, true), ordinary("A")]] {
            assert_eq!(export.parser_sources(&paths), ["Private", "Visible", "Inner", "B", "A"]);
        }
    }

    #[test]
    fn visibility_uses_private_imports_for_order_and_tracks_module_replacement() {
        let mut export = Export::default();
        let module = |imports: &[&str], exported: &[&str]| Module {
            imports: imports.iter().map(|s| Import { module: (*s).into(), exported: exported.contains(s), all: false }).collect(),
            entries: vec![(None, Entry::Kind(Name(3)))],
        };
        export.add("A".into(), module(&[], &[]));
        export.add("B".into(), module(&["A"], &[]));
        export.add("C".into(), module(&["B"], &["B"]));
        let imports = vec![ordinary("C"), ordinary("A"), ordinary("Missing"), ordinary("Missing")];
        assert_eq!(export.parser_sources(&imports), ["A", "B", "C", "Missing"]);
        assert_eq!(export.parser_sources(&[ordinary("C")]), ["B", "C"]);
        let saved = export.remove("C").unwrap();
        assert_eq!(export.parser_sources(&imports), ["C", "A", "Missing"]);
        export.add("C".into(), saved);
        assert_eq!(export.parser_sources(&imports), ["A", "B", "C", "Missing"]);
        export.add("C".into(), module(&["A"], &["A"]));
        assert_eq!(export.parser_sources(&imports), ["A", "C", "Missing"]);
        export.add("C".into(), module(&["Ghost"], &["Ghost"]));
        assert_eq!(export.parser_sources(&[ordinary("C")]), ["Ghost", "C"]);
        export.add("Ghost".into(), module(&["A"], &["A"]));
        assert_eq!(export.parser_sources(&[ordinary("C")]), ["A", "Ghost", "C"]);
        let mut empty = module(&["Ghost"], &["Ghost"]);
        empty.entries.clear();
        export.add("Bridge".into(), empty);
        assert_eq!(export.parser_sources(&[ordinary("Bridge"), ordinary("B")]), ["A", "Ghost", "Bridge", "B"]);
        export.omit_empty_dependencies(&["Bridge".into()]);
        assert_eq!(export.parser_sources(&[ordinary("Bridge")]), ["A", "Ghost"]);
        let restored = Export::from_modules(export.builtin, export.modules);
        assert_eq!(restored.parser_sources(&[ordinary("C")]), ["A", "Ghost", "C"]);
    }
}
