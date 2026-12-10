//! A Lake build plan, assembled from `LakeOptions meta` (elab/lean-meta/LakeOptions.lean) and parallel header scans:
//! the targets, and the workspace modules they take in import order, each with its source file, package, header and
//! effective options.
use serde::{Deserialize, Serialize};
use serde_json::value::RawValue;
use std::path::{Path, PathBuf};

#[derive(Deserialize, Serialize)]
pub struct Plan {
    /// The workspace's root package.
    pub root: Option<String>,
    pub targets: Vec<Target>,
    pub modules: Vec<Module>,
    /// The environment Lake runs the workspace's programs in (`Workspace.augmentedEnvVars`): each variable with its
    /// value, or none to unset it.
    pub env: Vec<(String, Option<String>)>,
    /// The libraries of the planned modules that take more than their modules: targets they need built first (`needs`,
    /// `extraDepTargets`) or objects their modules' native code links (`moreLinkObjs`, `moreLinkLibs`, `extern_lib`).
    pub natives: Vec<Natives>,
    /// Leap's own builds alone (`leap build --no-olean`): no module from stock's `.olean` of it, and of the user's cache
    /// no stand-in and nothing built over one.
    #[serde(default, rename = "leapOnly")]
    pub leap_only: bool,
    /// Reuse cached artifacts and convert existing up-to-date stock `.olean` files only (`leap build --olean-only`):
    /// modules without a cache hit or usable stock `.olean` are not elaborated from source.
    #[serde(default, rename = "oleanOnly")]
    pub olean_only: bool,
    /// Custom Lake `target` declarations requested directly (e.g. `leap build auditModules`).
    #[serde(default, rename = "customTargets")]
    pub custom_targets: Vec<CustomTarget>,
}

/// A custom Lake `target` declaration ([`Plan::custom_targets`]).
#[derive(Deserialize, Serialize, Debug, Clone, PartialEq, Eq)]
pub struct CustomTarget {
    pub package: String,
    pub target: String,
}

/// A library that takes more than its modules ([`Plan::natives`]), with its planned modules.
#[derive(Deserialize, Serialize)]
pub struct Natives {
    pub package: String,
    pub library: String,
    pub modules: Vec<String>,
}

/// A target as Lake's command line resolves its name.
#[derive(Deserialize, Serialize)]
pub struct Target {
    pub target: String,
    pub modules: Vec<String>,
    pub exe: Option<Exe>,
}

/// An executable target: its root module and its file's path (relative to the workspace, as Lake writes it).
#[derive(Deserialize, Serialize, Clone, Debug, PartialEq, Eq)]
pub struct Exe {
    pub root: String,
    pub file: PathBuf,
}

#[derive(Deserialize, Serialize)]
pub struct Module {
    pub name: String,
    pub file: PathBuf,
    pub package: Option<String>,
    /// Whether the module is a module of the module system (`module` in its header).
    pub module: bool,
    /// Its header's imports (Lean's `HeaderSyntax.imports`), the toolchain's included.
    pub imports: Vec<Import>,
    pub settings: Box<RawValue>,
    pub precompile: bool,
    /// Lake-level warnings for this module (e.g. importing a `requiresModuleSystem` package without `module`).
    #[serde(default)]
    pub warnings: Vec<String>,
    /// Its `.olean` of stock's build, when Lake's build would take it as it is: the command line adds it to the plan
    /// (`cli`'s stock check) unless the build uses leap's own artifacts alone.
    #[serde(default)]
    pub olean: Option<PathBuf>,
}

/// Lean's `Import`.
#[derive(Deserialize, Serialize, Debug, Clone)]
#[serde(rename_all = "camelCase")]
pub struct Import {
    pub module: String,
    pub import_all: bool,
    pub is_exported: bool,
    pub is_meta: bool,
}

impl Import {
    /// The import's flags as `imports.txt` writes them: `p` public, `a` import all, `m` meta.
    pub fn flags(&self) -> String {
        [(self.is_exported, 'p'), (self.import_all, 'a'), (self.is_meta, 'm')].into_iter().filter(|(on, _)| *on).map(|(_, c)| c).collect()
    }
}

impl Plan {
    /// Each module of a library of [`Plan::natives`] whose link inputs make a shared library, with that library's file,
    /// as `natives.json` beside the plan at `path` names them (`leap build`'s natives step).
    pub fn native_files(&self, path: &Path) -> std::collections::HashMap<String, PathBuf> {
        if self.natives.is_empty() { return Default::default(); }
        #[derive(Deserialize)]
        struct Row { modules: Vec<String>, file: Option<PathBuf> }
        let file = path.with_file_name("natives.json");
        let rows: Vec<Row> = serde_json::from_str(&std::fs::read_to_string(&file).unwrap_or_else(|e| panic!("{}: {e}", file.display())))
            .unwrap_or_else(|e| panic!("{}: {e}", file.display()));
        rows.into_iter().filter_map(|r| Some((r.modules, r.file?)))
            .flat_map(|(modules, file)| modules.into_iter().map(move |m| (m, file.clone()))).collect()
    }

    pub fn load(path: &Path) -> Plan {
        let text = std::fs::read(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        serde_json::from_slice(&text).unwrap_or_else(|e| panic!("{}: a Lake build plan: {e}", path.display()))
    }

    /// The modules of the workspace's other packages, in the plan's order.
    pub fn dependencies(&self) -> Vec<&Module> {
        self.modules.iter().filter(|m| m.package != self.root).collect()
    }

    /// Each module's Lake settings, as the meta layer reads a module's (`lean_meta::begin_module`): its options, its
    /// package and whether Lake precompiles it.
    pub fn settings(&self) -> std::collections::HashMap<String, Box<RawValue>> {
        self.modules.iter().map(|m| {
            let row = serde_json::json!({"settings": &m.settings, "package": &m.package, "precompile": m.precompile});
            (m.name.clone(), RawValue::from_string(row.to_string()).expect("a module's settings"))
        }).collect()
    }
}

/// A module's header as Lake's build reads it (`Lean.parseImports'`, `Lean.Elab.ParseImportsFast`): whether it is a
/// module of the module system, and its imports, Init's first unless it says `prelude`; or the error at a byte position.
pub fn parse_imports(input: &str) -> Result<(bool, Vec<Import>), (usize, String)> {
    let mut s = HeaderState { input, pos: 0, imports: Vec::new(), bad_modifier: false, error: None, is_module: false, is_meta: false,
        is_exported: false, import_all: false };
    s.whitespace();
    s.header();
    match s.error {
        Some(e) => Err((s.pos, e)),
        None => Ok((s.is_module, s.imports)),
    }
}

/// `ParseImports.State`.
struct HeaderState<'a> {
    input: &'a str,
    pos: usize,
    imports: Vec<Import>,
    bad_modifier: bool,
    error: Option<String>,
    is_module: bool,
    // The current import's modifiers, which `module_ident` consumes.
    is_meta: bool,
    is_exported: bool,
    import_all: bool,
}

impl HeaderState<'_> {
    /// The character at byte position `i` (Lean's `String.Pos.Raw.get`: `default`, `'A'`, at the end).
    fn at(&self, i: usize) -> char {
        self.input[i..].chars().next().unwrap_or('A')
    }

    fn next_pos(&self, i: usize) -> usize {
        i + self.input[i..].chars().next().map_or(1, char::len_utf8)
    }

    fn at_end(&self, i: usize) -> bool {
        i >= self.input.len()
    }

    fn fail(&mut self, msg: &str) {
        self.error = Some(msg.to_owned());
    }

    fn whitespace(&mut self) {
        loop {
            let i = self.pos;
            if self.at_end(i) { return; }
            let c = self.at(i);
            if c == '\t' {
                return self.fail("tabs are not allowed; please configure your editor to expand them");
            } else if crate::parse::chars::is_whitespace(c) {
                self.pos = self.next_pos(i);
            } else if c == '-' {
                let j = self.next_pos(i);
                if self.at(j) != '-' { return; }
                self.pos = self.next_pos(j);
                while !self.at_end(self.pos) && self.at(self.pos) != '\n' { self.pos = self.next_pos(self.pos); }
            } else if c == '/' {
                let j = self.next_pos(i);
                if self.at(j) != '-' { return; }
                let k = self.next_pos(j);
                // `/--` and `/-!`, doc comments, are tokens.
                if matches!(self.at(k), '-' | '!') { return; }
                self.pos = k;
                self.finish_comment_block();
                if self.error.is_some() { return; }
            } else {
                return;
            }
        }
    }

    fn finish_comment_block(&mut self) {
        let mut nesting = 1;
        loop {
            let i = self.pos;
            if self.at_end(i) { return self.fail("unterminated comment"); }
            let c = self.at(i);
            let i = self.next_pos(i);
            if c == '-' || c == '/' {
                if self.at_end(i) { return self.fail("unterminated comment"); }
                let d = self.at(i);
                if c == '-' && d == '/' {
                    self.pos = self.next_pos(i);
                    nesting -= 1;
                    if nesting == 0 { return; }
                    continue;
                }
                if c == '/' && d == '-' {
                    self.pos = self.next_pos(i);
                    nesting += 1;
                    continue;
                }
            }
            self.pos = i;
        }
    }

    /// `keywordCore k`: whether `k` follows, then consumed with the whitespace after it.
    fn keyword(&mut self, k: &str) -> bool {
        if !self.input[self.pos..].starts_with(k) { return false; }
        self.pos += k.len();
        self.whitespace();
        true
    }

    /// `isIdCont`.
    fn id_cont(&self) -> bool {
        if self.at(self.pos) != '.' { return false; }
        let i = self.next_pos(self.pos);
        !self.at_end(i) && (crate::parse::chars::is_id_first(self.at(i)) || self.at(i) == crate::parse::chars::ID_BEGIN_ESCAPE)
    }

    /// `moduleIdent`: a module name, the import of it with the modifiers read, and the whitespace after it.
    fn module_ident(&mut self) {
        use crate::parse::chars::{ID_BEGIN_ESCAPE, ID_END_ESCAPE, is_id_first, is_id_rest};
        let mut parts: Vec<String> = Vec::new();
        loop {
            let i = self.pos;
            if self.at_end(i) { return self.fail("unexpected end of input"); }
            let c = self.at(i);
            if c == ID_BEGIN_ESCAPE {
                let start = self.next_pos(i);
                let Some(len) = self.input[start..].find(ID_END_ESCAPE) else {
                    self.pos = self.input.len();
                    return self.fail("unterminated identifier escape");
                };
                // As `Name.toString` writes the component: escaped only when it is no identifier.
                let part = &self.input[start..start + len];
                let plain = part.chars().next().is_some_and(is_id_first) && part.chars().skip(1).all(is_id_rest);
                parts.push(if plain { part.to_owned() } else { format!("«{part}»") });
                self.pos = self.next_pos(start + len);
            } else if is_id_first(c) {
                let mut j = self.next_pos(i);
                while !self.at_end(j) && is_id_rest(self.at(j)) { j = self.next_pos(j); }
                parts.push(self.input[i..j].to_owned());
                self.pos = j;
            } else {
                return self.fail("expected identifier");
            }
            if !self.id_cont() { break; }
            self.pos = self.next_pos(self.pos);
        }
        self.imports.push(Import { module: parts.join("."), import_all: self.import_all, is_exported: self.is_exported, is_meta: self.is_meta });
        self.whitespace();
        (self.is_meta, self.import_all, self.is_exported) = (false, false, !self.is_module);
    }

    /// A modifier keyword `k`, which only a module's imports may have.
    fn modifier(&mut self, k: &str) -> bool {
        let present = self.keyword(k);
        if present && !self.is_module { self.bad_modifier = true; }
        present
    }

    /// `ParseImports.main`.
    fn header(&mut self) {
        self.is_module = self.keyword("module");
        self.is_exported = !self.is_module;
        if self.error.is_some() { return; }
        let prelude = self.keyword("prelude");
        if self.error.is_some() { return; }
        if !prelude {
            for meta in [false, true] {
                self.imports.push(Import { module: "Init".into(), import_all: false, is_exported: true, is_meta: meta });
            }
        }
        // `manyImports (atomic (public? meta? "import") >> all? >> moduleIdent)`.
        loop {
            let start = self.pos;
            let public = self.modifier("public");
            if public { self.is_exported = true; }
            let meta = self.error.is_none() && self.modifier("meta");
            if meta { self.is_meta = true; }
            if self.error.is_none() && !self.keyword("import") {
                if self.error.is_none() { self.fail("`import` expected"); }
            }
            if self.error.is_some() {
                // `atomic`: the modifiers' and keyword's failure leaves the position where it was.
                self.pos = start;
            } else {
                if self.modifier("all") { self.import_all = true; }
                if self.error.is_none() { self.module_ident(); }
            }
            if self.error.is_some() {
                if self.pos == start { self.error = None; self.bad_modifier = false; }
                return;
            }
            if self.bad_modifier {
                self.pos = start;
                self.bad_modifier = false;
                return self.fail("cannot use 'public', 'meta', or 'all' without 'module'");
            }
        }
    }
}

/// Where Lake's build of module `name` of source `file` puts its `.olean`: `.lake/build/lib/lean/M.olean` in its
/// package, the directory holding its source's package root (the source's directory less the module's path), or none for
/// a source that is not at its module's path.
pub fn lake_olean(name: &str, file: &Path) -> Option<PathBuf> {
    let parts: Vec<String> = name.split('.').map(|p| p.trim_start_matches('«').trim_end_matches('»').to_owned()).collect();
    let relative: PathBuf = parts.iter().collect();
    let mut root = file.to_path_buf();
    root.set_extension("");
    for part in parts.iter().rev() {
        if root.file_name()? != part.as_str() { return None; }
        root.pop();
    }
    let olean = relative.with_extension("olean");
    // The package root: the source root, or the nearest directory above it with a Lake configuration.
    let package = root.ancestors().find(|d| d.join("lakefile.lean").is_file() || d.join("lakefile.toml").is_file())?;
    Some(package.join(".lake/build/lib/lean").join(olean))
}

/// Whether the trace beside module `name`'s `.olean` (`olean`), of source `file`, records its source as it is now: the
/// input naming the source has its Lake hash (`verified::lake_hash` of its text, its line endings Lake's). A trace
/// naming no source (one `lake exe cache get` fetched records its outputs and dependency hash alone) is left to Lake's
/// check.
pub fn source_traced(name: &str, file: &Path, olean: &Path) -> bool {
    let Ok(text) = std::fs::read_to_string(olean.with_extension("trace")) else { return false };
    let Ok(trace) = serde_json::from_str::<serde_json::Value>(&text) else { return false };
    let relative: PathBuf = name.split('.').map(|p| p.trim_start_matches('«').trim_end_matches('»')).collect::<PathBuf>().with_extension("lean");
    fn recorded<'a>(v: &'a serde_json::Value, relative: &Path) -> Option<&'a str> {
        let serde_json::Value::Array(items) = v else { return None };
        if let [serde_json::Value::String(input), serde_json::Value::String(hash)] = items.as_slice()
            && Path::new(input).ends_with(relative)
        {
            return Some(hash);
        }
        items.iter().find_map(|item| recorded(item, relative))
    }
    let Some(hash) = recorded(&trace["inputs"], &relative) else { return true };
    let Ok(source) = std::fs::read(file) else { return false };
    let source = String::from_utf8_lossy(&source).replace("\r\n", "\n");
    hash == format!("{:016x}", lean_rt::verified::lake_hash(source.as_bytes()))
}

/// Slim workspace metadata emitted by `LakeOptions meta` so the driver can scan all module headers in parallel in Rust.
#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct WorkspaceMeta {
    pub root: Option<String>,
    pub root_base_name: String,
    pub targets: Vec<Target>,
    pub seed_modules: Vec<SeedModuleMeta>,
    pub root_modules: Vec<String>,
    pub libs: Vec<LibMeta>,
    pub env: Vec<(String, Option<String>)>,
    #[serde(default)]
    pub custom_targets: Vec<CustomTarget>,
}

/// Metadata for a target or root module resolved directly by Lake (`resolveTargets` / `rootModules`), covering both
/// library modules and executable roots.
#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct SeedModuleMeta {
    pub name: String,
    pub file: PathBuf,
    pub rel_file: String,
    pub pkg_id: Option<String>,
    pub pkg_base_name: String,
    pub pkg_key_name: String,
    pub pkg_pretty_name: String,
    pub lib_name: String,
    pub settings: Box<RawValue>,
    pub precompile: bool,
    pub allow_non_modules: bool,
    pub requires_module_system: bool,
    pub has_natives: bool,
}

/// A workspace library in `Workspace.findModule?` search order (packages forward, each package's `leanLibs` reversed).
#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct LibMeta {
    pub pkg_id: Option<String>,
    pub pkg_base_name: String,
    pub pkg_key_name: String,
    pub pkg_pretty_name: String,
    pub pkg_dir: String,
    pub name: String,
    pub src_dir: PathBuf,
    pub roots: Vec<String>,
    pub globs: Vec<GlobMeta>,
    pub settings: Box<RawValue>,
    pub precompile: bool,
    pub allow_non_modules: bool,
    pub requires_module_system: bool,
    pub has_natives: bool,
}

/// A Lake library module glob (`Lake.Glob`).
#[derive(Deserialize)]
pub struct GlobMeta {
    pub kind: String,
    pub name: String,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum GlobKind {
    One,
    Submodules,
    AndSubmodules,
}

struct ParsedLib<'a> {
    lib: &'a LibMeta,
    roots: Vec<Vec<&'a str>>,
    globs: Vec<(GlobKind, Vec<&'a str>)>,
}

/// Split a Lean `Name.toString` into raw component strings (respecting `«...»` escapes so dots inside guillemets stay
/// intact, and stripping outer guillemets as `Lean.modToFilePath` and `Name.isPrefixOf` use the raw string).
fn split_lean_name(s: &str) -> Vec<&str> {
    if s.is_empty() || s == "[anonymous]" {
        return Vec::new();
    }
    let mut parts = Vec::new();
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if s[i..].starts_with('«') {
            let start = i + '«'.len_utf8();
            if let Some(rel_end) = s[start..].find('»') {
                parts.push(&s[start..start + rel_end]);
                i = start + rel_end + '»'.len_utf8();
                if i < bytes.len() && bytes[i] == b'.' {
                    i += 1;
                }
            } else {
                parts.push(&s[i..]);
                break;
            }
        } else {
            let start = i;
            while i < bytes.len() && bytes[i] != b'.' {
                i += 1;
            }
            parts.push(&s[start..i]);
            if i < bytes.len() && bytes[i] == b'.' {
                i += 1;
            }
        }
    }
    parts
}

fn name_is_prefix_of(prefix: &[&str], name: &[&str]) -> bool {
    prefix.len() <= name.len() && &name[..prefix.len()] == prefix
}

fn glob_matches(kind: GlobKind, glob_parts: &[&str], mod_parts: &[&str]) -> bool {
    match kind {
        GlobKind::One => glob_parts == mod_parts,
        GlobKind::Submodules => name_is_prefix_of(glob_parts, mod_parts) && glob_parts != mod_parts,
        GlobKind::AndSubmodules => name_is_prefix_of(glob_parts, mod_parts),
    }
}

impl<'a> ParsedLib<'a> {
    fn new(lib: &'a LibMeta) -> Self {
        let roots = lib.roots.iter().map(|r| split_lean_name(r)).collect();
        let globs = lib.globs.iter().filter_map(|g| {
            let kind = match g.kind.as_str() {
                "one" => GlobKind::One,
                "submodules" => GlobKind::Submodules,
                "andSubmodules" => GlobKind::AndSubmodules,
                _ => return None,
            };
            Some((kind, split_lean_name(&g.name)))
        }).collect();
        Self { lib, roots, globs }
    }

    /// `Lake.LeanLibConfig.isBuildableModule`.
    fn is_buildable_module(&self, mod_parts: &[&str]) -> bool {
        self.globs.iter().any(|(k, gp)| glob_matches(*k, gp, mod_parts))
            || self.roots.iter().any(|rp| {
                name_is_prefix_of(rp, mod_parts)
                    && self.globs.iter().any(|(k, gp)| glob_matches(*k, gp, rp))
            })
    }
}

/// `Lean.modToFilePath src_dir mod_name "lean"`.
fn mod_to_file_path(src_dir: &Path, mod_parts: &[&str]) -> PathBuf {
    let mut path = src_dir.to_path_buf();
    for (i, part) in mod_parts.iter().enumerate() {
        if i + 1 == mod_parts.len() {
            path.push(format!("{part}.lean"));
        } else {
            path.push(part);
        }
    }
    path
}

/// `Lake.relPathFrom root path`.
fn rel_path_from(root: &str, path: &Path) -> String {
    let s = path.to_string_lossy();
    if let Some(rest) = s.strip_prefix(root) {
        rest.strip_prefix('/').unwrap_or(rest).to_owned()
    } else {
        s.into_owned()
    }
}

fn line_col(input: &str, pos: usize) -> (usize, usize) {
    let pos = pos.min(input.len());
    let mut line = 1;
    let mut last_nl = 0;
    for (i, b) in input.as_bytes()[..pos].iter().enumerate() {
        if *b == b'\n' {
            line += 1;
            last_nl = i + 1;
        }
    }
    let col = input[last_nl..pos].chars().count();
    (line, col)
}

#[derive(Clone, Copy)]
enum ModRef {
    Seed(usize),
    Lib(usize),
}

enum Scanned {
    Ok {
        real_file: PathBuf,
        is_module: bool,
        imports: Vec<Import>,
    },
    Err(String),
}

/// Resolve a full [`Plan`] from `LakeOptions meta` output by scanning all reachable `.lean` headers in parallel,
/// matching `LakeOptions`'s DFS import order, cycle detection, `requiresModuleSystem` warnings, `kept` root-import
/// retention, and `natives` library grouping. Returns the plan and every source file path read (for `plan_cache`).
pub fn resolve_from_meta(meta: WorkspaceMeta, kept_path: &Path, cwd: &Path) -> Result<(Plan, Vec<PathBuf>), String> {
    use rustc_hash::{FxHashMap, FxHashSet};

    let seed_idx: FxHashMap<&str, usize> = meta.seed_modules.iter().enumerate()
        .map(|(i, s)| (s.name.as_str(), i))
        .collect();
    let parsed_libs: Vec<ParsedLib<'_>> = meta.libs.iter().map(ParsedLib::new).collect();
    let mut ws_cache: FxHashMap<String, Option<usize>> = FxHashMap::default();
    let mut find_ws_lib = |name: &str| -> Option<usize> {
        if let Some(&cached) = ws_cache.get(name) {
            return cached;
        }
        let parts = split_lean_name(name);
        let found = parsed_libs.iter().position(|lib| lib.is_buildable_module(&parts));
        ws_cache.insert(name.to_owned(), found);
        found
    };

    let file_of = |name: &str, mref: ModRef| -> PathBuf {
        match mref {
            ModRef::Seed(i) => meta.seed_modules[i].file.clone(),
            ModRef::Lib(i) => {
                let parts = split_lean_name(name);
                mod_to_file_path(&meta.libs[i].src_dir, &parts)
            }
        }
    };

    let kept_names: Vec<String> = if kept_path.is_file() {
        std::fs::read_to_string(kept_path)
            .map(|text| text.lines().map(str::to_owned).collect())
            .unwrap_or_default()
    } else {
        Vec::new()
    };

    // Wave-parallel BFS over target modules (and root modules when `kept` is non-empty) to read, parse, and
    // canonicalize every reachable `.lean` header across cores.
    let mut discovered: FxHashSet<String> = FxHashSet::default();
    let mut frontier: Vec<(String, PathBuf)> = Vec::new();
    let mut read_files: Vec<PathBuf> = Vec::new();
    let enqueue = |name: String, file: PathBuf, discovered: &mut FxHashSet<String>, frontier: &mut Vec<(String, PathBuf)>| {
        if discovered.insert(name.clone()) {
            frontier.push((name, file));
        }
    };

    for t in &meta.targets {
        for name in &t.modules {
            let mref = seed_idx.get(name.as_str()).map(|&i| ModRef::Seed(i))
                .or_else(|| find_ws_lib(name).map(ModRef::Lib));
            if let Some(mref) = mref {
                let file = file_of(name, mref);
                enqueue(name.clone(), file, &mut discovered, &mut frontier);
            }
        }
    }
    if !kept_names.is_empty() {
        for name in &meta.root_modules {
            let mref = seed_idx.get(name.as_str()).map(|&i| ModRef::Seed(i))
                .or_else(|| find_ws_lib(name).map(ModRef::Lib));
            if let Some(mref) = mref {
                let file = file_of(name, mref);
                enqueue(name.clone(), file, &mut discovered, &mut frontier);
            }
        }
    }

    let mut scanned: FxHashMap<String, Scanned> = FxHashMap::default();
    while !frontier.is_empty() {
        let batch = std::mem::take(&mut frontier);
        for (_, file) in &batch {
            let abs = if file.is_absolute() { file.clone() } else { cwd.join(file) };
            read_files.push(abs);
        }
        let results: Vec<(String, Scanned)> = super::par::map(&batch, |(name, file)| {
            let res = match std::fs::read_to_string(file) {
                Err(e) => Scanned::Err(format!("{}: {e}", file.display())),
                Ok(text) => match parse_imports(&text) {
                    Err((pos, msg)) => {
                        let (line, col) = line_col(&text, pos);
                        Scanned::Err(format!("{}:{line}:{col}: {msg}", file.display()))
                    }
                    Ok((is_module, imports)) => match std::fs::canonicalize(file) {
                        Ok(real_file) => Scanned::Ok { real_file, is_module, imports },
                        Err(e) => Scanned::Err(format!("{}: {e}", file.display())),
                    },
                },
            };
            (name.clone(), res)
        });
        for (name, res) in results {
            if let Scanned::Ok { ref imports, .. } = res {
                for imp in imports {
                    if !discovered.contains(&imp.module)
                        && let Some(lib_i) = find_ws_lib(&imp.module)
                    {
                        let file = file_of(&imp.module, ModRef::Lib(lib_i));
                        enqueue(imp.module.clone(), file, &mut discovered, &mut frontier);
                    }
                }
            }
            scanned.insert(name, res);
        }
    }

    // `rootImports`: external modules transitively imported by any root module (ignoring header errors).
    let mut imported: FxHashSet<String> = FxHashSet::default();
    if !kept_names.is_empty() {
        let mut seen: FxHashSet<String> = FxHashSet::default();
        let mut stack: Vec<(String, bool)> = meta.root_modules.iter().rev().map(|m| (m.clone(), true)).collect();
        while let Some((name, is_seed)) = stack.pop() {
            if !seen.insert(name.clone()) {
                continue;
            }
            let pkg_base = if is_seed && let Some(&si) = seed_idx.get(name.as_str()) {
                meta.seed_modules[si].pkg_base_name.as_str()
            } else if let Some(li) = find_ws_lib(&name) {
                meta.libs[li].pkg_base_name.as_str()
            } else {
                continue;
            };
            if pkg_base != meta.root_base_name {
                imported.insert(name.clone());
            }
            if let Some(Scanned::Ok { imports, .. }) = scanned.get(&name) {
                for imp in imports {
                    if !seen.contains(&imp.module) && find_ws_lib(&imp.module).is_some() {
                        stack.push((imp.module.clone(), false));
                    }
                }
            }
        }
    }

    // Deterministic DFS matching `LakeOptions.visit`: post-order emit, cycle check, Lake warnings.
    let mut done: FxHashSet<String> = FxHashSet::default();
    let mut rows: Vec<Module> = Vec::new();

    #[allow(clippy::too_many_arguments)]
    fn visit(
        name: &str,
        is_seed: bool,
        meta: &WorkspaceMeta,
        seed_idx: &FxHashMap<&str, usize>,
        find_ws_lib: &mut dyn FnMut(&str) -> Option<usize>,
        scanned: &FxHashMap<String, Scanned>,
        visiting: &mut FxHashSet<String>,
        done: &mut FxHashSet<String>,
        rows: &mut Vec<Module>,
    ) -> Result<(), String> {
        if done.contains(name) {
            return Ok(());
        }
        if visiting.contains(name) {
            return Err(format!("import cycle at {name}"));
        }
        let mref = if is_seed {
            seed_idx.get(name).map(|&i| ModRef::Seed(i))
                .or_else(|| find_ws_lib(name).map(ModRef::Lib))
        } else {
            find_ws_lib(name).map(ModRef::Lib)
        }.ok_or_else(|| format!("unknown module {name}"))?;

        let (real_file, is_module, imports) = match scanned.get(name) {
            Some(Scanned::Ok { real_file, is_module, imports }) => (real_file.clone(), *is_module, imports.clone()),
            Some(Scanned::Err(e)) => return Err(e.clone()),
            None => return Err(format!("missing header scan for {name}")),
        };

        let (pkg_id, pkg_key_name, rel_file, settings, precompile, allow_non_modules) = match mref {
            ModRef::Seed(i) => {
                let s = &meta.seed_modules[i];
                (s.pkg_id.clone(), s.pkg_key_name.as_str(), s.rel_file.clone(), s.settings.clone(), s.precompile, s.allow_non_modules)
            }
            ModRef::Lib(i) => {
                let lib = &meta.libs[i];
                let parts = split_lean_name(name);
                let lean_file = mod_to_file_path(&lib.src_dir, &parts);
                let rel_file = rel_path_from(&lib.pkg_dir, &lean_file);
                (lib.pkg_id.clone(), lib.pkg_key_name.as_str(), rel_file, lib.settings.clone(), lib.precompile, lib.allow_non_modules)
            }
        };

        visiting.insert(name.to_owned());
        let mut warnings = Vec::new();
        for imp in &imports {
            if let Some(dep_li) = find_ws_lib(&imp.module) {
                let dep_lib = &meta.libs[dep_li];
                if !is_module && !allow_non_modules && dep_lib.requires_module_system {
                    let msg = if pkg_key_name == dep_lib.pkg_key_name {
                        format!("warning: {rel_file}: missing `module` header as required by the `requiresModuleSystem` option")
                    } else {
                        format!(
                            "warning: {rel_file}: imports `{}` from package `{}`, which is designed for use with the module system; consider adding `module` to the start of this file",
                            imp.module, dep_lib.pkg_pretty_name
                        )
                    };
                    warnings.push(msg);
                }
                visit(&imp.module, false, meta, seed_idx, find_ws_lib, scanned, visiting, done, rows)?;
            }
        }
        visiting.remove(name);
        done.insert(name.to_owned());
        rows.push(Module {
            name: name.to_owned(),
            file: real_file,
            package: pkg_id,
            module: is_module,
            imports,
            settings,
            precompile,
            warnings,
            olean: None,
        });
        Ok(())
    }

    let mut visiting: FxHashSet<String> = FxHashSet::default();
    for t in &meta.targets {
        for name in &t.modules {
            visit(name, true, &meta, &seed_idx, &mut find_ws_lib, &scanned, &mut visiting, &mut done, &mut rows)?;
        }
    }
    for name in &kept_names {
        let Some(li) = find_ws_lib(name) else { continue };
        if meta.libs[li].pkg_base_name == meta.root_base_name || !imported.contains(name) {
            continue;
        }
        let prev_len = rows.len();
        visiting.clear();
        if visit(name, false, &meta, &seed_idx, &mut find_ws_lib, &scanned, &mut visiting, &mut done, &mut rows).is_err() {
            for dropped in rows.drain(prev_len..) {
                done.remove(&dropped.name);
            }
        }
    }

    // Group planned modules whose library has native inputs (`hasNatives`).
    let mut natives: Vec<Natives> = Vec::new();
    for row in &rows {
        let Some(li) = find_ws_lib(&row.name) else { continue };
        let lib = &meta.libs[li];
        if !lib.has_natives {
            continue;
        }
        if let Some(entry) = natives.iter_mut().find(|n| n.package == lib.pkg_base_name && n.library == lib.name) {
            entry.modules.push(row.name.clone());
        } else {
            natives.push(Natives {
                package: lib.pkg_base_name.clone(),
                library: lib.name.clone(),
                modules: vec![row.name.clone()],
            });
        }
    }

    let plan = Plan {
        root: meta.root,
        targets: meta.targets,
        modules: rows,
        env: meta.env,
        natives,
        leap_only: false,
        olean_only: false,
        custom_targets: meta.custom_targets,
    };
    Ok((plan, read_files))
}

#[cfg(test)]
mod tests {
    use super::parse_imports;

    fn imports(input: &str) -> (bool, Vec<(String, String)>) {
        let (module, is) = parse_imports(input).unwrap_or_else(|e| panic!("{e:?}"));
        (module, is.iter().map(|i| (i.module.clone(), i.flags())).collect())
    }

    #[test]
    fn headers() {
        let init = || vec![("Init".to_owned(), "p".to_owned()), ("Init".to_owned(), "pm".to_owned())];
        let with = |more: &[(&str, &str)]| init().into_iter().chain(more.iter().map(|(m, f)| (m.to_string(), f.to_string()))).collect::<Vec<_>>();
        assert_eq!(imports("import Lean\nimport Lake.DSL\n\ndef x := 1"), (false, with(&[("Lean", "p"), ("Lake.DSL", "p")])));
        assert_eq!(imports("prelude\nimport Init.Core"), (false, vec![("Init.Core".into(), "p".into())]));
        assert_eq!(imports("module\n\npublic import A\nmeta import B.«c d»\nimport all C\npublic meta import «D»"),
            (true, with(&[("A", "p"), ("B.«c d»", "m"), ("C", "a"), ("D", "pm")])));
        assert_eq!(imports("/- a /- nested -/ comment -/ -- line\nimport A /-- doc -/ def f := 1"), (false, with(&[("A", "p")])));
        assert_eq!(imports("/-! A module doc. -/\nimport A"), (false, init()));
        // A tab after `import` fails inside `atomic`, back where the import began: no import, the header ends there.
        assert_eq!(imports("import\tA"), (false, init()));
    }

    #[test]
    fn header_errors() {
        assert_eq!(parse_imports("public import A").unwrap_err().1, "cannot use 'public', 'meta', or 'all' without 'module'");
        assert_eq!(parse_imports("/- open").unwrap_err().1, "unterminated comment");
        assert_eq!(parse_imports("\timport A").unwrap_err().1, "tabs are not allowed; please configure your editor to expand them");
        assert_eq!(parse_imports("import 1").unwrap_err().1, "expected identifier");
    }

    #[test]
    fn lake_olean() {
        let root = std::env::temp_dir().join(format!("leap-lake-olean-{}", std::process::id()));
        std::fs::create_dir_all(root.join("pkg/src/A")).unwrap();
        std::fs::write(root.join("pkg/lakefile.toml"), "").unwrap();
        assert_eq!(super::lake_olean("A.«B»", &root.join("pkg/src/A/B.lean")), Some(root.join("pkg/.lake/build/lib/lean/A/B.olean")));
        assert_eq!(super::lake_olean("A.C", &root.join("pkg/src/A/B.lean")), None);
        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn lean_name_and_globs() {
        use super::{GlobKind, glob_matches, mod_to_file_path, rel_path_from, split_lean_name};
        use std::path::Path;
        assert_eq!(split_lean_name("Mathlib.Data.Nat"), vec!["Mathlib", "Data", "Nat"]);
        assert_eq!(split_lean_name("B.«c.d».E"), vec!["B", "c.d", "E"]);
        assert_eq!(split_lean_name("[anonymous]"), Vec::<&str>::new());
        assert!(glob_matches(GlobKind::One, &["A", "B"], &["A", "B"]));
        assert!(!glob_matches(GlobKind::One, &["A"], &["A", "B"]));
        assert!(!glob_matches(GlobKind::Submodules, &["A"], &["A"]));
        assert!(glob_matches(GlobKind::Submodules, &["A"], &["A", "B"]));
        assert!(glob_matches(GlobKind::AndSubmodules, &["A"], &["A"]));
        assert!(glob_matches(GlobKind::AndSubmodules, &["A"], &["A", "B"]));
        assert_eq!(
            mod_to_file_path(Path::new("/src"), &["A", "b.c"]),
            Path::new("/src/A/b.c.lean")
        );
        assert_eq!(rel_path_from("/pkg", Path::new("/pkg/A/B.lean")), "A/B.lean");
    }

    #[test]
    fn resolve_meta_dfs_warnings_cycles_and_natives() {
        use super::{WorkspaceMeta, resolve_from_meta};
        let root = std::env::temp_dir().join(format!("leap-resolve-meta-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("dep/Dep")).unwrap();
        std::fs::create_dir_all(root.join("app/App")).unwrap();
        std::fs::write(root.join("dep/Dep/Base.lean"), "module\nprelude\ndef base := 1\n").unwrap();
        std::fs::write(root.join("app/App/Main.lean"), "import Dep.Base\ndef main := 0\n").unwrap();

        let meta_json = serde_json::json!({
            "root": "app",
            "rootBaseName": "app",
            "targets": [{"target": "App", "modules": ["App.Main"], "exe": null}],
            "seedModules": [{
                "name": "App.Main",
                "file": root.join("app/App/Main.lean"),
                "relFile": "App/Main.lean",
                "pkgId": "app",
                "pkgBaseName": "app",
                "pkgKeyName": "app",
                "pkgPrettyName": "app",
                "libName": "App",
                "settings": [],
                "precompile": false,
                "allowNonModules": false,
                "requiresModuleSystem": false,
                "hasNatives": false
            }],
            "rootModules": [],
            "libs": [
                {
                    "pkgId": "app",
                    "pkgBaseName": "app",
                    "pkgKeyName": "app",
                    "pkgPrettyName": "app",
                    "pkgDir": root.join("app"),
                    "name": "App",
                    "srcDir": root.join("app"),
                    "roots": ["App"],
                    "globs": [{"kind": "andSubmodules", "name": "App"}],
                    "settings": [],
                    "precompile": false,
                    "allowNonModules": false,
                    "requiresModuleSystem": false,
                    "hasNatives": false
                },
                {
                    "pkgId": "dep",
                    "pkgBaseName": "dep",
                    "pkgKeyName": "dep",
                    "pkgPrettyName": "dep",
                    "pkgDir": root.join("dep"),
                    "name": "Dep",
                    "srcDir": root.join("dep"),
                    "roots": ["Dep"],
                    "globs": [{"kind": "andSubmodules", "name": "Dep"}],
                    "settings": [],
                    "precompile": true,
                    "allowNonModules": false,
                    "requiresModuleSystem": true,
                    "hasNatives": true
                }
            ],
            "env": [],
            "customTargets": []
        });
        let meta: WorkspaceMeta = serde_json::from_value(meta_json).unwrap();
        let (plan, read_files) = resolve_from_meta(meta, &root.join("missing.txt"), &root).unwrap();
        let names: Vec<&str> = plan.modules.iter().map(|m| m.name.as_str()).collect();
        assert_eq!(names, vec!["Dep.Base", "App.Main"]);
        assert!(plan.modules[0].precompile);
        assert!(plan.modules[0].module);
        assert!(!plan.modules[1].module);
        assert_eq!(plan.modules[1].warnings.len(), 1);
        assert!(plan.modules[1].warnings[0].contains("imports `Dep.Base` from package `dep`"));
        assert_eq!(plan.natives.len(), 1);
        assert_eq!(plan.natives[0].package, "dep");
        assert_eq!(plan.natives[0].modules, vec!["Dep.Base"]);
        assert_eq!(read_files.len(), 2);

        // Cycle check.
        std::fs::write(root.join("dep/Dep/Base.lean"), "import App.Main\n").unwrap();
        let meta_cycle: WorkspaceMeta = serde_json::from_value(serde_json::json!({
            "root": "app",
            "rootBaseName": "app",
            "targets": [{"target": "App", "modules": ["App.Main"], "exe": null}],
            "seedModules": [],
            "rootModules": [],
            "libs": [
                {
                    "pkgId": "app", "pkgBaseName": "app", "pkgKeyName": "app", "pkgPrettyName": "app",
                    "pkgDir": root.join("app"), "name": "App", "srcDir": root.join("app"),
                    "roots": ["App"], "globs": [{"kind": "andSubmodules", "name": "App"}],
                    "settings": [], "precompile": false, "allowNonModules": false, "requiresModuleSystem": false, "hasNatives": false
                },
                {
                    "pkgId": "dep", "pkgBaseName": "dep", "pkgKeyName": "dep", "pkgPrettyName": "dep",
                    "pkgDir": root.join("dep"), "name": "Dep", "srcDir": root.join("dep"),
                    "roots": ["Dep"], "globs": [{"kind": "andSubmodules", "name": "Dep"}],
                    "settings": [], "precompile": false, "allowNonModules": false, "requiresModuleSystem": false, "hasNatives": false
                }
            ],
            "env": [],
            "customTargets": []
        })).unwrap();
        let err = resolve_from_meta(meta_cycle, &root.join("missing.txt"), &root).err().unwrap();
        assert_eq!(err, "import cycle at App.Main");

        std::fs::remove_dir_all(&root).unwrap();
    }
}
