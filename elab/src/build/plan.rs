//! A Lake build plan, assembled from `LakeOptions meta` (elab/lean-meta/LakeOptions.lean) and parallel header scans:
//! the targets, and the workspace modules they take in import order, each with its source file, package, header and
//! effective options.
use serde::{Deserialize, Serialize};
use serde_json::value::RawValue;
use std::path::{Path, PathBuf};

#[derive(Deserialize, Serialize, Clone)]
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
    /// Resolved native library mappings for this build invocation, embedded directly into a per-invocation plan file
    /// so child builds never race on a shared `natives.json` and `--olean-only` builds never panic when natives are
    /// absent or stale.
    #[serde(default, skip_serializing_if = "Option::is_none", rename = "nativeFiles")]
    pub native_files: Option<Vec<NativeFile>>,
    /// Lake's `ws.leanOptions` (`ws.root.leanOptions`) for files outside declared libraries (`lake lean`).
    #[serde(default, skip_serializing_if = "Option::is_none", rename = "rootLeanOptions")]
    pub root_lean_options: Option<Box<RawValue>>,
    /// Lake's `ws.leanArgs` (`ws.root.moreLeanArgs`) for files outside declared libraries (`lake lean`).
    #[serde(default, skip_serializing_if = "Vec::is_empty", rename = "rootLeanArgs")]
    pub root_lean_args: Vec<String>,
    /// Lake's `ws.root.moreGlobalServerArgs` (passed by `lake serve` to `lean --server`).
    #[serde(default, skip_serializing_if = "Vec::is_empty", rename = "moreGlobalServerArgs")]
    pub more_global_server_args: Vec<String>,
    /// Lake's `ws.serverOptions` (`ws.root.moreServerOptions`) for files outside declared libs.
    #[serde(default, skip_serializing_if = "Option::is_none", rename = "rootServerOptions")]
    pub root_server_options: Option<Box<RawValue>>,
}

/// One library's linked native inputs, persisted in `.lake/leap/natives.json` and embedded in a build's plan.
#[derive(Deserialize, Serialize, Clone, Debug, PartialEq, Eq)]
pub struct NativeFile {
    #[serde(default)]
    pub package: String,
    #[serde(default)]
    pub library: String,
    pub modules: Vec<String>,
    pub file: Option<PathBuf>,
    /// Content hash (BLAKE3 hex) of the exact link inputs linked into `file` (empty when `file` is `None`).
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub hash: String,
    /// Link inputs (`objects` and `libraries`) with their file stamps when `file` was linked, so stale mappings
    /// (deleted `.so` or modified/removed `.o`/`.a`/`.so` inputs) are rejected.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub inputs: Vec<NativeInput>,
}

/// One link input of a [`NativeFile`] with its file stamp at link time.
#[derive(Deserialize, Serialize, Clone, Debug, PartialEq, Eq)]
pub struct NativeInput {
    pub path: PathBuf,
    pub len: u64,
    pub modified: i64,
    pub dev: u64,
    pub ino: u64,
}

impl NativeFile {
    /// Whether this native mapping carries package/library identity, any linked shared library still exists on disk
    /// with a non-empty content hash and recorded inputs, and every recorded link input still exists with the same stamp.
    pub fn is_fresh(&self) -> bool {
        if self.package.is_empty() || self.library.is_empty() {
            return false;
        }
        if let Some(ref file) = self.file {
            if !file.is_file() || self.inputs.is_empty() || self.hash.is_empty() {
                return false;
            }
        } else if !self.inputs.is_empty() {
            return false;
        }
        self.inputs.iter().all(|inp| {
            super::plan_cache::stamp(&inp.path)
                .is_some_and(|s| s.matches(inp.len, inp.modified, inp.dev, inp.ino))
        })
    }

    /// Whether this mapping's recorded link inputs have the exact ordered path list `expected`.
    pub fn matches_input_paths(&self, expected: &[PathBuf]) -> bool {
        self.inputs.len() == expected.len()
            && self.inputs.iter().zip(expected).all(|(inp, exp)| inp.path == *exp)
    }
}

/// Verified native libraries and derived per-module native cache keys resolved once for a build invocation.
#[derive(Default)]
pub struct ResolvedNatives {
    pub files: std::collections::HashMap<String, PathBuf>,
    pub unverified_modules: rustc_hash::FxHashSet<String>,
    pub fingerprints: std::collections::HashMap<String, String>,
}

/// A custom Lake `target` declaration ([`Plan::custom_targets`]).
#[derive(Deserialize, Serialize, Debug, Clone, PartialEq, Eq)]
pub struct CustomTarget {
    pub package: String,
    pub target: String,
}

/// A library that takes more than its modules ([`Plan::natives`]), with its planned modules.
#[derive(Deserialize, Serialize, Clone)]
pub struct Natives {
    pub package: String,
    pub library: String,
    pub modules: Vec<String>,
}

/// A target as Lake's command line resolves its name.
#[derive(Deserialize, Serialize, Clone)]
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

#[derive(Deserialize, Serialize, Clone)]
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
    /// Lake's `mod.leanArgs` (`buildType.leanArgs ++ pkg.moreLeanArgs ++ lib.moreLeanArgs`).
    #[serde(default, skip_serializing_if = "Vec::is_empty", rename = "leanArgs")]
    pub lean_args: Vec<String>,
    /// Lake's `mod.weakLeanArgs` (`pkg.weakLeanArgs ++ lib.weakLeanArgs`).
    #[serde(default, skip_serializing_if = "Vec::is_empty", rename = "weakLeanArgs")]
    pub weak_lean_args: Vec<String>,
    /// Lake's `mod.serverOptions` (`leanOptions ++ moreServerOptions`) when distinct from `settings`.
    #[serde(default, skip_serializing_if = "Option::is_none", rename = "serverOptions")]
    pub server_options: Option<Box<RawValue>>,
    /// Set on the target module of `leap lean` when `weakLeanArgs` `-D`s were stripped to match stock `lake lean`
    /// (`prepareLeanCommand` passes `mod.leanArgs` only), or on `rawLean` invocations: prevents reusing a
    /// `weakLeanArgs`-built / default stock `.olean` or polluting `dependency_set`.
    #[serde(default, skip_serializing_if = "std::ops::Not::not", rename = "skipStockOlean")]
    pub skip_stock_olean: bool,
    /// Raw CLI `-D name=value` overrides passed to `leap lean` / `lake env lean` / `lean` for this module,
    /// in command-line order. Kept empty on normal plans; when non-empty, every entry is validated against
    /// Lean's option registry and hashed into [`Plan::settings`] so default and overridden cache keys stay disjoint.
    #[serde(default, rename = "cliDefines", skip_serializing_if = "Vec::is_empty")]
    pub cli_defines: Vec<(String, String)>,
    /// Whether this module is elaborated under raw `lean` / `lake env lean` semantics without Lake's
    /// `--setup` options, package, or precompile flag.
    #[serde(default, rename = "rawLean", skip_serializing_if = "is_false")]
    pub raw_lean: bool,
}

fn is_false(b: &bool) -> bool {
    !*b
}

impl Module {
    /// Whether this module has an ad-hoc CLI invocation override (`rawLean`, `-D`, or stripped `weakLeanArgs`)
    /// that must stay isolated from default workspace builds, stock `.olean` reuse, and shared dependency sets.
    pub fn is_ad_hoc_override(&self) -> bool {
        self.raw_lean || !self.cli_defines.is_empty() || self.skip_stock_olean
    }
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
    /// Match each library in [`Plan::natives`] against `rows`, keeping only fresh rows whose `(package, library)`
    /// matches and whose linked `.so`, content hash, and input stamps still hold. Each returned [`NativeFile`] carries
    /// the current plan's `modules` list rather than any stale module list from an earlier build.
    pub fn match_native_rows(&self, rows: &[NativeFile]) -> (Vec<NativeFile>, rustc_hash::FxHashSet<(String, String)>) {
        let mut matched = Vec::new();
        let mut verified = rustc_hash::FxHashSet::default();
        for n in &self.natives {
            if let Some(row) = rows.iter().find(|r| r.package == n.package && r.library == n.library && r.is_fresh()) {
                verified.insert((n.package.clone(), n.library.clone()));
                matched.push(NativeFile {
                    package: n.package.clone(),
                    library: n.library.clone(),
                    modules: n.modules.clone(),
                    file: row.file.clone(),
                    hash: row.hash.clone(),
                    inputs: row.inputs.clone(),
                });
            }
        }
        (matched, verified)
    }

    /// Modules belonging to any library in [`Plan::natives`] whose `(package, library)` is not in `verified`.
    /// Excluding these from `precompiled` when natives have not been built prevents `dlopen(RTLD_NOW)` from aborting
    /// on unresolved native C symbols under `--olean-only` / LSP `dependencyBuildMode: "never"`.
    pub fn unverified_native_modules(&self, verified: &rustc_hash::FxHashSet<(String, String)>) -> rustc_hash::FxHashSet<String> {
        let mut out = rustc_hash::FxHashSet::default();
        for n in &self.natives {
            if !verified.contains(&(n.package.clone(), n.library.clone())) {
                for m in &n.modules {
                    out.insert(m.clone());
                }
            }
        }
        out
    }

    /// Per-module transitive native fingerprint for `UserCache::module_key_with_natives`. A module whose transitive
    /// import closure (including itself) touches no library in [`Plan::natives`] is omitted (pure-Lean modules keep
    /// their exact base `UserCache::module_key`). Modules reaching any native library get a deterministic BLAKE3 hex
    /// over every reachable `(package, library, state)` where `state` is `"hash:<hex>"`, `"none"`, or `"unverified"`.
    pub fn native_fingerprints(
        &self,
        rows: &[NativeFile],
        verified: &rustc_hash::FxHashSet<(String, String)>,
    ) -> std::collections::HashMap<String, String> {
        if self.natives.is_empty() || self.modules.is_empty() {
            return Default::default();
        }
        let mut row_map: rustc_hash::FxHashMap<(&str, &str), &NativeFile> = Default::default();
        for r in rows {
            row_map.insert((r.package.as_str(), r.library.as_str()), r);
        }
        let mut unique_libs: Vec<(&str, &str)> = self
            .natives
            .iter()
            .map(|n| (n.package.as_str(), n.library.as_str()))
            .collect();
        unique_libs.sort_unstable();
        unique_libs.dedup();

        let lib_index: rustc_hash::FxHashMap<(&str, &str), usize> = unique_libs
            .iter()
            .enumerate()
            .map(|(i, &k)| (k, i))
            .collect();
        let lib_states: Vec<(&str, &str, String, bool)> = unique_libs
            .iter()
            .map(|&(pkg, lib)| {
                let is_verified = verified.contains(&(pkg.to_owned(), lib.to_owned()));
                let (state, unverified) = if is_verified {
                    match row_map.get(&(pkg, lib)) {
                        Some(r) if r.file.is_some() => (format!("hash:{}", r.hash), false),
                        Some(_) => (String::from("none"), false),
                        None => (String::from("unverified"), true),
                    }
                } else {
                    (String::from("unverified"), true)
                };
                (pkg, lib, state, unverified)
            })
            .collect();

        let n_mods = self.modules.len();
        let words = unique_libs.len().div_ceil(64);
        let mod_idx: rustc_hash::FxHashMap<&str, usize> = self
            .modules
            .iter()
            .enumerate()
            .map(|(i, m)| (m.name.as_str(), i))
            .collect();
        let mut bits = vec![0u64; n_mods * words];
        for n in &self.natives {
            let bit = lib_index[&(n.package.as_str(), n.library.as_str())];
            let (w, mask) = (bit / 64, 1u64 << (bit % 64));
            for m in &n.modules {
                if let Some(&idx) = mod_idx.get(m.as_str()) {
                    bits[idx * words + w] |= mask;
                }
            }
        }

        // Single iterative post-order DFS over the module graph: O(V + E * ceil(N/64)), handling diamonds,
        // arbitrary module orders, and defensive cycles without quadratic per-module traversals.
        let mut state = vec![0u8; n_mods]; // 0 = unvisited, 1 = on stack, 2 = done
        let mut stack: Vec<(usize, usize)> = Vec::new();
        for start in 0..n_mods {
            if state[start] != 0 {
                continue;
            }
            state[start] = 1;
            stack.push((start, 0));
            while let Some((u, edge)) = stack.last_mut() {
                let u_idx = *u;
                let imports = &self.modules[u_idx].imports;
                if *edge < imports.len() {
                    let imp_name = imports[*edge].module.as_str();
                    *edge += 1;
                    if let Some(&v) = mod_idx.get(imp_name) {
                        if state[v] == 0 {
                            state[v] = 1;
                            stack.push((v, 0));
                        } else if state[v] == 2 {
                            let (dst, src) = (u_idx * words, v * words);
                            for w in 0..words {
                                bits[dst + w] |= bits[src + w];
                            }
                        }
                    }
                } else {
                    state[u_idx] = 2;
                    stack.pop();
                    if let Some(&(parent, _)) = stack.last() {
                        let (dst, src) = (parent * words, u_idx * words);
                        for w in 0..words {
                            bits[dst + w] |= bits[src + w];
                        }
                    }
                }
            }
        }

        // Memoize hashes by exact bitset so long chains sharing the same native closure hash once.
        let mut hash_cache: rustc_hash::FxHashMap<&[u64], String> = Default::default();
        let mut out = std::collections::HashMap::new();
        for (idx, m) in self.modules.iter().enumerate() {
            let slice = &bits[idx * words..(idx + 1) * words];
            if slice.iter().all(|&w| w == 0) {
                continue;
            }
            let fp = hash_cache
                .entry(slice)
                .or_insert_with(|| {
                    let mut h = blake3::Hasher::new_derive_key("leap module natives v1");
                    let mut any_unverified = false;
                    for (w_idx, &word) in slice.iter().enumerate() {
                        let mut rem = word;
                        while rem != 0 {
                            let tz = rem.trailing_zeros() as usize;
                            let bit = w_idx * 64 + tz;
                            let (pkg, lib, ref st, unv) = lib_states[bit];
                            if unv {
                                any_unverified = true;
                            }
                            for part in [pkg.as_bytes(), lib.as_bytes(), st.as_bytes()] {
                                h.update(&(part.len() as u64).to_le_bytes());
                                h.update(part);
                            }
                            rem &= rem - 1;
                        }
                    }
                    let prefix = if any_unverified { "u:" } else { "v:" };
                    format!("{prefix}{}", h.finalize().to_hex())
                })
                .clone();
            out.insert(m.name.clone(), fp);
        }
        out
    }

    /// Resolve and verify this plan's native libraries once for a child build at `path`.
    /// Under [`Plan::olean_only`], missing or stale native mappings never panic and their libraries' modules are
    /// reported in [`ResolvedNatives::unverified_modules`]. In normal mode (`!olean_only`), any missing or stale
    /// native mapping fails closed instead of silently dropping native files while leaving `precompile` enabled.
    pub fn resolve_natives_for_run(&self, path: &Path) -> ResolvedNatives {
        if self.natives.is_empty() {
            return ResolvedNatives::default();
        }
        let source_rows: Option<Vec<NativeFile>> = if let Some(ref rows) = self.native_files {
            Some(rows.clone())
        } else {
            let file = path.with_file_name("natives.json");
            if self.olean_only {
                std::fs::read_to_string(&file).ok().and_then(|t| serde_json::from_str(&t).ok())
            } else {
                let text = std::fs::read_to_string(&file)
                    .unwrap_or_else(|e| panic!("{}: {e}", file.display()));
                let rows: Vec<NativeFile> = serde_json::from_str(&text)
                    .unwrap_or_else(|e| panic!("{}: {e}", file.display()));
                Some(rows)
            }
        };
        let (matched, verified) = match source_rows {
            Some(ref rows) => self.match_native_rows(rows),
            None => (Vec::new(), Default::default()),
        };
        let unverified_modules = self.unverified_native_modules(&verified);
        if !self.olean_only && !unverified_modules.is_empty() {
            let missing: Vec<String> = self
                .natives
                .iter()
                .filter(|n| !verified.contains(&(n.package.clone(), n.library.clone())))
                .map(|n| format!("{} {}", n.package, n.library))
                .collect();
            panic!(
                "{}: missing or stale native library mapping(s) in normal build: {}",
                path.display(),
                missing.join(", ")
            );
        }
        let fingerprints = self.native_fingerprints(&matched, &verified);
        let files = matched
            .into_iter()
            .filter_map(|r| Some((r.modules, r.file?)))
            .flat_map(|(modules, file)| modules.into_iter().map(move |m| (m, file.clone())))
            .collect();
        ResolvedNatives { files, unverified_modules, fingerprints }
    }

    pub fn load(path: &Path) -> Plan {
        let text = std::fs::read(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        serde_json::from_slice(&text).unwrap_or_else(|e| panic!("{}: a Lake build plan: {e}", path.display()))
    }

    /// The modules of the workspace's other packages, in the plan's order, excluding any module with
    /// ad-hoc CLI overrides (`rawLean` or `-D`) and anything transitively importing one, so overridden
    /// targets under `.lake/packages` never enter or pollute the shared dependency set.
    pub fn dependencies(&self) -> Vec<&Module> {
        if !self.modules.iter().any(|m| m.is_ad_hoc_override()) {
            return self.modules.iter().filter(|m| m.package != self.root).collect();
        }
        let mut tainted: rustc_hash::FxHashSet<&str> = rustc_hash::FxHashSet::default();
        for m in &self.modules {
            if m.is_ad_hoc_override() || m.imports.iter().any(|i| tainted.contains(i.module.as_str())) {
                tainted.insert(m.name.as_str());
            }
        }
        self.modules
            .iter()
            .filter(|m| m.package != self.root && !tainted.contains(m.name.as_str()))
            .collect()
    }

    /// Each module's Lake settings, as the meta layer reads a module's (`lean_meta::begin_module`): its options, its
    /// package, whether Lake precompiles it, and any `-D` defines extracted from `mod.weakLeanArgs ++ mod.leanArgs`
    /// (`Lake/Build/Module.lean:1107`); in the heartbeat report's synchronous pass ([`synchronous`]) the root package's
    /// with `Elab.async` false.
    pub fn settings(&self) -> std::collections::HashMap<String, Box<RawValue>> {
        let sync = synchronous_pass();
        self.modules.iter().map(|m| {
            let row = if m.raw_lean {
                let val = if m.cli_defines.is_empty() {
                    serde_json::json!({
                        "settings": [],
                        "package": serde_json::Value::Null,
                        "precompile": false,
                        "rawLean": true,
                    })
                } else {
                    serde_json::json!({
                        "settings": [],
                        "package": serde_json::Value::Null,
                        "precompile": false,
                        "rawLean": true,
                        "cliDefines": &m.cli_defines,
                    })
                };
                RawValue::from_string(val.to_string()).expect("a module's settings")
            } else {
                let defines = if m.weak_lean_args.is_empty() && m.lean_args.is_empty() {
                    Ok(m.cli_defines.clone())
                } else {
                    let mut combined = Vec::with_capacity(m.weak_lean_args.len() + m.lean_args.len());
                    combined.extend_from_slice(&m.weak_lean_args);
                    combined.extend_from_slice(&m.lean_args);
                    extract_lean_arg_defines(&combined, true).map(|mut defs| {
                        defs.extend(m.cli_defines.iter().cloned());
                        defs
                    })
                };
                settings_row_json(&m.settings, m.package.as_deref(), m.precompile, defines)
            };
            (m.name.clone(), if sync && !m.raw_lean && m.package == self.root { synchronous(Some(&row)) } else { row })
        }).collect()
    }

    /// Effective language-server settings for a declared module (`setupEditedModule` + `Lake/CLI/Serve.lean:95`):
    /// `mod.serverOptions` (`leanOptions ++ moreServerOptions`) merged over `ws.root.moreGlobalServerArgs` `-D`s,
    /// without `mod.leanArgs` or `mod.weakLeanArgs`.
    pub fn server_settings(&self, module: &str) -> Option<Box<RawValue>> {
        let m = self.modules.iter().find(|m| m.name == module)?;
        let opts = m.server_options.as_deref().unwrap_or(&m.settings);
        let defines = extract_lean_arg_defines(&self.more_global_server_args, false);
        Some(settings_row_json(opts, m.package.as_deref(), m.precompile, defines))
    }

    /// Effective language-server settings for a workspace file outside declared libraries (`setupExternalModule` +
    /// `Lake/CLI/Serve.lean:95`): `ws.serverOptions` merged over `ws.root.moreGlobalServerArgs` `-D`s.
    pub fn external_server_settings(&self) -> Option<Box<RawValue>> {
        let defines = extract_lean_arg_defines(&self.more_global_server_args, false);
        let has_defines = !matches!(&defines, Ok(v) if v.is_empty());
        let has_opts = self.root_server_options.as_deref().is_some_and(|raw| raw.get() != "[]");
        if !has_defines && !has_opts {
            return None;
        }
        let empty = RawValue::from_string("[]".to_owned()).expect("empty JSON array");
        let opts = self.root_server_options.as_deref().unwrap_or(&empty);
        Some(settings_row_json(opts, None, false, defines))
    }

    /// Match stock `lake lean` (`Lake/Build/Module.lean:1733`, `prepareLeanCommand`) for the target module: pass
    /// `mod.leanArgs` without `mod.weakLeanArgs` (while keeping `weakLeanArgs` on imported dependencies).
    /// Returns `true` iff `weakLeanArgs` contained `-D` options (or a malformed `-D`), in which case `skip_stock_olean`
    /// is also set on the target module so it is elaborated cleanly rather than reusing a `weakLeanArgs` `.olean`.
    pub fn strip_target_weak_lean_args(&mut self, module: &str) -> bool {
        let Some(m) = self.modules.iter_mut().find(|m| m.name == module) else {
            return false;
        };
        if m.weak_lean_args.is_empty() {
            return false;
        }
        let had_defines = !matches!(extract_lean_arg_defines(&m.weak_lean_args, true), Ok(ref v) if v.is_empty());
        m.weak_lean_args.clear();
        if had_defines {
            m.skip_stock_olean = true;
        }
        had_defines
    }
}

/// Extract `-D name=value` defines from a Lean CLI argv list (`moreLeanArgs`, `weakLeanArgs`, `moreGlobalServerArgs`)
/// following Lean 4.36's `getopt_long` flag arities (`Lean/Shell.lean`):
/// - Handles `-Dname=val`, `-D` + `name=val`, and clustered short options like `-qDname=val`.
/// - Skips required arguments of other Lean flags (`-R`, `-o`, `-j`, `--root`, etc.) so `-R -Dfoo=bar` is not misparsed.
/// - Stops scanning at `--`.
/// - Reports stock's `"invalid -D parameter, argument must contain '='"` on `-D` without `=` (and on a trailing `-D`
///   when `trailing_missing_eq` is true, as `compileLeanModule` / `prepareLeanCommand` follow `args` with `<leanFile>`;
///   or `"argument missing for option '-D'"` when `trailing_missing_eq` is false, as in `lake serve`).
pub fn extract_lean_arg_defines(args: &[String], trailing_missing_eq: bool) -> Result<Vec<(String, String)>, String> {
    const MISSING_EQ: &str = "invalid -D parameter, argument must contain '='";
    const MISSING_ARG: &str = "argument missing for option '-D'";
    fn takes_long_arg(flag: &str) -> bool {
        matches!(
            flag,
            "--root"
                | "--o"
                | "--i"
                | "--c"
                | "--bc"
                | "--trust"
                | "--memory"
                | "--timeout"
                | "--threads"
                | "--tstack"
                | "--plugin"
                | "--load-dynlib"
                | "--setup"
                | "--error"
                | "--debug"
                | "--incr-save"
                | "--incr-load"
                | "--incr-header-save"
        )
    }
    fn is_no_arg_short(c: char) -> bool {
        matches!(c, 'h' | 'v' | 'V' | 'g' | 'q' | 'd' | 'O' | 'N' | 'J' | 'a' | 'x' | 'L' | 'S' | 'W' | 'P' | 'e')
    }
    fn is_other_arg_short(c: char) -> bool {
        matches!(c, 'R' | 'o' | 'i' | 'c' | 'b' | 't' | 'M' | 'T' | 'j' | 's' | 'p' | 'l' | 'u' | 'E' | 'B' | 'Y' | 'Z' | 'H')
    }
    let mut out = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "--" {
            break;
        }
        if let Some(rest) = arg.strip_prefix("--") {
            if !rest.contains('=') && takes_long_arg(arg) {
                i += 1;
            }
            i += 1;
            continue;
        }
        if let Some(shorts) = arg.strip_prefix('-')
            && !shorts.is_empty()
        {
            let mut chars = shorts.char_indices();
            while let Some((pos, c)) = chars.next() {
                if c == 'D' {
                    let tail = &shorts[pos + c.len_utf8()..];
                    let raw = if !tail.is_empty() {
                        tail
                    } else if i + 1 < args.len() {
                        i += 1;
                        args[i].as_str()
                    } else {
                        return Err(if trailing_missing_eq { MISSING_EQ } else { MISSING_ARG }.to_owned());
                    };
                    let Some((name, value)) = raw.split_once('=') else {
                        return Err(MISSING_EQ.to_owned());
                    };
                    out.push((name.to_owned(), value.to_owned()));
                    break;
                } else if is_other_arg_short(c) {
                    let tail = &shorts[pos + c.len_utf8()..];
                    if tail.is_empty() {
                        i += 1;
                    }
                    break;
                } else if !is_no_arg_short(c) {
                    break;
                }
            }
        }
        i += 1;
    }
    Ok(out)
}

fn settings_row_json(
    settings: &RawValue,
    package: Option<&str>,
    precompile: bool,
    defines: Result<Vec<(String, String)>, String>,
) -> Box<RawValue> {
    let row = match defines {
        Ok(defs) if defs.is_empty() => serde_json::json!({
            "settings": settings,
            "package": package,
            "precompile": precompile,
        }),
        Ok(defs) => serde_json::json!({
            "settings": settings,
            "package": package,
            "precompile": precompile,
            "cliDefines": defs,
        }),
        Err(err) => serde_json::json!({
            "settings": settings,
            "package": package,
            "precompile": precompile,
            "cliDefineError": err,
        }),
    };
    RawValue::from_string(row.to_string()).expect("a module's settings")
}

/// Normalize a `LakeOptions options` JSON row (used by `build::options::resolve`) by folding its `weakLeanArgs` and
/// `leanArgs` `-D` entries into `cliDefines` / `cliDefineError`, matching [`Plan::settings`].
pub(crate) fn apply_lake_args_to_options_row(row: &mut serde_json::Value) {
    let Some(obj) = row.as_object_mut() else { return };
    let weak: Vec<String> = obj
        .remove("weakLeanArgs")
        .and_then(|v| serde_json::from_value(v).ok())
        .unwrap_or_default();
    let lean: Vec<String> = obj
        .remove("leanArgs")
        .and_then(|v| serde_json::from_value(v).ok())
        .unwrap_or_default();
    if weak.is_empty() && lean.is_empty() {
        return;
    }
    let mut combined = Vec::with_capacity(weak.len() + lean.len());
    combined.extend(weak);
    combined.extend(lean);
    match extract_lean_arg_defines(&combined, true) {
        Ok(defs) if defs.is_empty() => {}
        Ok(defs) => {
            obj.insert("cliDefines".into(), serde_json::json!(defs));
        }
        Err(err) => {
            obj.insert("cliDefineError".into(), serde_json::json!(err));
        }
    }
}

/// Record raw CLI `-D name=value` overrides on a single requested module, keeping Lake's `module.settings`
/// unmodified so the elaborator's `options::prepare_import` performs stock Lean 4.36's two-phase validation
/// (`Lean/Shell.lean:264-276`), exact-key setup merge (`Lean/Elab/Frontend.lean:306`), and `reparseOptions`.
pub fn apply_cli_defines(module: &mut Module, defines: &[(String, String)]) {
    if defines.is_empty() {
        return;
    }
    module.cli_defines = defines.to_vec();
}

/// Configure a single requested module for raw `lean` / `lake env lean` semantics: clear Lake's `--setup`
/// options, precompile flag, and Lake-level warnings while preserving `module.package` for plan/layout
/// classification (`Plan::settings` emits `"package": null` and `"rawLean": true`), and apply only explicit
/// CLI `-D` overrides.
pub fn apply_raw_lean(module: &mut Module, defines: &[(String, String)]) {
    module.raw_lean = true;
    module.settings = RawValue::from_string("[]".to_owned()).expect("empty settings");
    module.precompile = false;
    module.warnings.clear();
    module.lean_args.clear();
    module.weak_lean_args.clear();
    module.server_options = None;
    module.skip_stock_olean = true;
    module.cli_defines = defines.to_vec();
}

/// Whether this build is the heartbeat report's synchronous pass (`LEAP_ELAB_SYNC`; ideas/heartbeats.md, G2).
pub(crate) fn synchronous_pass() -> bool {
    std::env::var_os("LEAP_ELAB_SYNC").is_some()
}

/// A root module's Lake settings `row` (none: no Lake settings) as the synchronous pass elaborates it: `Elab.async` false
/// unless Lake sets it, so that a command's proofs and linters run inside the command, as on stock's side of the report
/// (`bench/heartbeats/stock-heartbeats.lean`). Its module key changes with its settings; other modules' do not.
pub(crate) fn synchronous(row: Option<&RawValue>) -> Box<RawValue> {
    let mut row: serde_json::Value = row.map_or_else(
        || serde_json::json!({"settings": [], "package": null, "precompile": false}),
        |raw| serde_json::from_str(raw.get()).expect("a module's Lake settings"));
    let list = row.get_mut("settings").and_then(|s| s.as_array_mut()).expect("a module's Lake settings list");
    if !list.iter().any(|s| s.get("name").and_then(|n| n.as_str()) == Some("Elab.async")) {
        list.push(serde_json::json!({"name": "Elab.async", "value": false, "frontend": true}));
    }
    serde_json::value::to_raw_value(&row).expect("a module's Lake settings")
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
    #[serde(default)]
    pub root_lean_options: Option<Box<RawValue>>,
    #[serde(default)]
    pub root_lean_args: Vec<String>,
    #[serde(default)]
    pub more_global_server_args: Vec<String>,
    #[serde(default)]
    pub root_server_options: Option<Box<RawValue>>,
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
    #[serde(default)]
    pub lean_args: Vec<String>,
    #[serde(default)]
    pub weak_lean_args: Vec<String>,
    #[serde(default)]
    pub server_options: Option<Box<RawValue>>,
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
    #[serde(default)]
    pub lean_args: Vec<String>,
    #[serde(default)]
    pub weak_lean_args: Vec<String>,
    #[serde(default)]
    pub server_options: Option<Box<RawValue>>,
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

/// Clean `.` components and anchor relative paths against `base` without resolving symlinks.
fn clean_lexical_path(base: &Path, path: &Path) -> PathBuf {
    let joined = if path.is_absolute() { path.to_path_buf() } else { base.join(path) };
    let mut out = PathBuf::new();
    for comp in joined.components() {
        if !matches!(comp, std::path::Component::CurDir) {
            out.push(comp.as_os_str());
        }
    }
    out
}

#[derive(Clone, Copy)]
enum ModRef {
    Seed(usize),
    Lib(usize),
}

enum Scanned {
    Ok {
        file: PathBuf,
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

    // Wave-parallel BFS over target modules (and root modules when `kept` is non-empty) to read and parse
    // every reachable `.lean` header across cores, preserving Lake's lexical `mod.leanFile` paths (workspace
    // and package roots are already resolved by Lake; individual file/directory symlinks are not resolved).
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
            read_files.push(clean_lexical_path(cwd, file));
        }
        let results: Vec<(String, Scanned)> = super::par::map(&batch, |(name, file)| {
            let abs = clean_lexical_path(cwd, file);
            let res = match std::fs::read_to_string(&abs) {
                Err(e) => Scanned::Err(format!("{}: {e}", file.display())),
                Ok(text) => match parse_imports(&text) {
                    Err((pos, msg)) => {
                        let (line, col) = line_col(&text, pos);
                        Scanned::Err(format!("{}:{line}:{col}: {msg}", file.display()))
                    }
                    Ok((is_module, imports)) => Scanned::Ok { file: abs, is_module, imports },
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

        let (file, is_module, imports) = match scanned.get(name) {
            Some(Scanned::Ok { file, is_module, imports }) => (file.clone(), *is_module, imports.clone()),
            Some(Scanned::Err(e)) => return Err(e.clone()),
            None => return Err(format!("missing header scan for {name}")),
        };

        let (pkg_id, pkg_key_name, rel_file, settings, lean_args, weak_lean_args, server_options, precompile, allow_non_modules) = match mref {
            ModRef::Seed(i) => {
                let s = &meta.seed_modules[i];
                let server_options = s.server_options.as_ref().filter(|so| so.get() != s.settings.get()).cloned();
                (
                    s.pkg_id.clone(),
                    s.pkg_key_name.as_str(),
                    s.rel_file.clone(),
                    s.settings.clone(),
                    s.lean_args.clone(),
                    s.weak_lean_args.clone(),
                    server_options,
                    s.precompile,
                    s.allow_non_modules,
                )
            }
            ModRef::Lib(i) => {
                let lib = &meta.libs[i];
                let parts = split_lean_name(name);
                let lean_file = mod_to_file_path(&lib.src_dir, &parts);
                let rel_file = rel_path_from(&lib.pkg_dir, &lean_file);
                let server_options = lib.server_options.as_ref().filter(|so| so.get() != lib.settings.get()).cloned();
                (
                    lib.pkg_id.clone(),
                    lib.pkg_key_name.as_str(),
                    rel_file,
                    lib.settings.clone(),
                    lib.lean_args.clone(),
                    lib.weak_lean_args.clone(),
                    server_options,
                    lib.precompile,
                    lib.allow_non_modules,
                )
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
            file,
            package: pkg_id,
            module: is_module,
            imports,
            settings,
            precompile,
            warnings,
            olean: None,
            lean_args,
            weak_lean_args,
            server_options,
            skip_stock_olean: false,
            cli_defines: Vec::new(),
            raw_lean: false,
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
        native_files: None,
        root_lean_options: meta.root_lean_options.filter(|o| o.get() != "[]"),
        root_lean_args: meta.root_lean_args,
        more_global_server_args: meta.more_global_server_args,
        root_server_options: meta.root_server_options.filter(|so| so.get() != "[]"),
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

    /// Individual symlinked `.lean` files and symlinked subdirectories keep Lake's lexical `mod.leanFile` path
    /// (never canonicalizing to the symlink target), so `fileName`, relative `include_str`, and `lake_olean` match Lake.
    #[test]
    fn resolve_meta_preserves_file_and_subdir_symlinks() {
        use super::{WorkspaceMeta, lake_olean, resolve_from_meta};
        let root = std::env::temp_dir().join(format!("leap-resolve-meta-sym-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let ws = root.join("ws");
        let shared = root.join("shared");
        let shared_sub = root.join("shared-sub");
        std::fs::create_dir_all(ws.join("Pkg")).unwrap();
        std::fs::create_dir_all(&shared).unwrap();
        std::fs::create_dir_all(&shared_sub).unwrap();
        std::fs::write(ws.join("lakefile.toml"), "name = \"ws\"\n").unwrap();
        std::fs::write(shared.join("Main.lean"), "import Sub.Helper\ndef main := helper\n").unwrap();
        std::fs::write(shared_sub.join("Helper.lean"), "def helper : Nat := 1\n").unwrap();
        std::os::unix::fs::symlink(shared.join("Main.lean"), ws.join("Pkg/Main.lean")).unwrap();
        std::os::unix::fs::symlink(&shared_sub, ws.join("Sub")).unwrap();

        let meta: WorkspaceMeta = serde_json::from_value(serde_json::json!({
            "root": "ws",
            "rootBaseName": "ws",
            "targets": [{"target": "Pkg", "modules": ["Pkg.Main"], "exe": null}],
            "seedModules": [{
                "name": "Pkg.Main",
                "file": ws.join("./Pkg/Main.lean"),
                "relFile": "Pkg/Main.lean",
                "pkgId": "ws",
                "pkgBaseName": "ws",
                "pkgKeyName": "ws",
                "pkgPrettyName": "ws",
                "libName": "Pkg",
                "settings": [],
                "precompile": false,
                "allowNonModules": false,
                "requiresModuleSystem": false,
                "hasNatives": false
            }],
            "rootModules": [],
            "libs": [
                {
                    "pkgId": "ws", "pkgBaseName": "ws", "pkgKeyName": "ws", "pkgPrettyName": "ws",
                    "pkgDir": &ws, "name": "Pkg", "srcDir": &ws,
                    "roots": ["Pkg"], "globs": [{"kind": "andSubmodules", "name": "Pkg"}],
                    "settings": [], "precompile": false, "allowNonModules": false, "requiresModuleSystem": false, "hasNatives": false
                },
                {
                    "pkgId": "ws", "pkgBaseName": "ws", "pkgKeyName": "ws", "pkgPrettyName": "ws",
                    "pkgDir": &ws, "name": "Sub", "srcDir": &ws,
                    "roots": ["Sub"], "globs": [{"kind": "andSubmodules", "name": "Sub"}],
                    "settings": [], "precompile": false, "allowNonModules": false, "requiresModuleSystem": false, "hasNatives": false
                }
            ],
            "env": [],
            "customTargets": []
        })).unwrap();

        let (plan, read_files) = resolve_from_meta(meta, &ws.join("missing.txt"), &ws).unwrap();
        let by_name: std::collections::HashMap<&str, &std::path::Path> =
            plan.modules.iter().map(|m| (m.name.as_str(), m.file.as_path())).collect();
        assert_eq!(by_name["Pkg.Main"], ws.join("Pkg/Main.lean"));
        assert_eq!(by_name["Sub.Helper"], ws.join("Sub/Helper.lean"));
        assert!(read_files.contains(&ws.join("Pkg/Main.lean")));
        assert!(read_files.contains(&ws.join("Sub/Helper.lean")));
        assert_eq!(
            lake_olean("Pkg.Main", by_name["Pkg.Main"]),
            Some(ws.join(".lake/build/lib/lean/Pkg/Main.olean")),
        );
        assert_eq!(
            lake_olean("Sub.Helper", by_name["Sub.Helper"]),
            Some(ws.join(".lake/build/lib/lean/Sub/Helper.olean")),
        );

        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn native_files_olean_only_and_stale_rejection() {
        use super::{Import, Module, NativeFile, NativeInput, Natives, Plan};
        let root = std::env::temp_dir().join(format!("leap-plan-natives-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).unwrap();
        let plan_path = root.join("plan.json");
        let obj = root.join("add.o");
        let so = root.join("lib.so");
        std::fs::write(&obj, b"obj-v1").unwrap();
        std::fs::write(&so, b"so-v1").unwrap();
        let st = crate::build::plan_cache::stamp(&obj).unwrap();
        let (len, modified, dev, ino) = st.parts();
        let raw = serde_json::value::RawValue::from_string("[]".to_string()).unwrap();

        let mk_mod = |name: &str, imports: Vec<&str>, precompile: bool| Module {
            name: name.into(),
            file: root.join(format!("{name}.lean")),
            package: Some("r".into()),
            module: false,
            imports: imports
                .into_iter()
                .map(|m| Import { module: m.into(), import_all: false, is_exported: true, is_meta: false })
                .collect(),
            settings: raw.clone(),
            precompile,
            warnings: Vec::new(),
            olean: None,
            lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            server_options: None,
            skip_stock_olean: false,
            cli_defines: Vec::new(),
            raw_lean: false,
        };

        // 1. olean_only with no natives.json must not panic, returns empty files, marks unverified,
        // and only assigns fingerprints to modules reaching NatLib (not NatPure).
        let mut plan = Plan {
            root: Some("r".into()),
            targets: Vec::new(),
            modules: vec![
                mk_mod("NatLib.Basic", vec![], true),
                mk_mod("NatLib", vec!["NatLib.Basic"], true),
                mk_mod("NatUse", vec!["NatLib"], false),
                mk_mod("NatPure", vec![], false),
            ],
            env: Vec::new(),
            natives: vec![Natives {
                package: "r".into(),
                library: "NatLib".into(),
                modules: vec!["NatLib.Basic".into(), "NatLib".into()],
            }],
            leap_only: false,
            olean_only: true,
            custom_targets: Vec::new(),
            native_files: None,
            root_lean_options: None,
            root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(),
            root_server_options: None,
        };
        let r_unv = plan.resolve_natives_for_run(&plan_path);
        assert!(r_unv.files.is_empty());
        assert!(r_unv.unverified_modules.contains("NatLib.Basic"));
        assert!(r_unv.fingerprints.contains_key("NatUse"));
        assert!(!r_unv.fingerprints.contains_key("NatPure"), "pure module must keep base key");

        // 2. Normal mode with missing embedded native_files must fail closed (panic), never silently drop natives.
        plan.olean_only = false;
        plan.native_files = Some(Vec::new());
        assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            plan.resolve_natives_for_run(&plan_path)
        })).is_err());

        // 3. Unverified legacy row (missing package/library or missing hash/inputs) is rejected.
        let legacy_row = NativeFile {
            package: String::new(),
            library: String::new(),
            modules: vec!["NatLib.Basic".into()],
            file: Some(so.clone()),
            hash: String::new(),
            inputs: Vec::new(),
        };
        plan.olean_only = true;
        plan.native_files = Some(vec![legacy_row]);
        assert!(plan.resolve_natives_for_run(&plan_path).files.is_empty());

        // 4. Matching fresh row uses current plan.natives modules (not stale row.modules) and changes fingerprints with hash.
        let fresh_row = NativeFile {
            package: "r".into(),
            library: "NatLib".into(),
            modules: vec!["NatLib.StaleOnly".into()],
            file: Some(so.clone()),
            hash: "aaaa1111".into(),
            inputs: vec![NativeInput { path: obj.clone(), len, modified, dev, ino }],
        };
        let other_row = NativeFile {
            package: "other".into(),
            library: "OtherLib".into(),
            modules: vec!["Other".into()],
            file: Some(so.clone()),
            hash: "bbbb2222".into(),
            inputs: vec![NativeInput { path: obj.clone(), len, modified, dev, ino }],
        };
        plan.olean_only = false;
        plan.native_files = Some(vec![other_row, fresh_row.clone()]);
        let r1 = plan.resolve_natives_for_run(&plan_path);
        assert_eq!(r1.files.get("NatLib.Basic"), Some(&so));
        assert_eq!(r1.files.get("NatLib"), Some(&so));
        assert!(!r1.files.contains_key("NatLib.StaleOnly"), "stale module list must not be reused");
        assert!(!r1.files.contains_key("Other"), "unrelated library must not be loaded");
        assert!(r1.unverified_modules.is_empty());
        assert_ne!(r1.fingerprints.get("NatUse"), r_unv.fingerprints.get("NatUse"));
        assert!(!r1.fingerprints.contains_key("NatPure"));

        let mut fresh_row_v2 = fresh_row.clone();
        fresh_row_v2.hash = "cccc3333".into();
        plan.native_files = Some(vec![fresh_row_v2]);
        let r2 = plan.resolve_natives_for_run(&plan_path);
        assert_ne!(r1.fingerprints.get("NatUse"), r2.fingerprints.get("NatUse"), "native hash change must change importer key");

        // 5. Modifying input object invalidates the mapping: normal mode fails closed, olean_only rejects without panic.
        std::fs::write(&obj, b"obj-v2-changed-len").unwrap();
        assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            plan.resolve_natives_for_run(&plan_path)
        })).is_err());
        plan.olean_only = true;
        let r_stale = plan.resolve_natives_for_run(&plan_path);
        assert!(r_stale.files.is_empty());
        assert!(r_stale.unverified_modules.contains("NatLib.Basic"));

        // 6. Deleting linked .so invalidates the mapping.
        let st2 = crate::build::plan_cache::stamp(&obj).unwrap();
        let (len2, modified2, dev2, ino2) = st2.parts();
        plan.native_files = Some(vec![NativeFile {
            package: "r".into(),
            library: "NatLib".into(),
            modules: vec!["NatLib.Basic".into()],
            file: Some(so.clone()),
            hash: "dddd4444".into(),
            inputs: vec![NativeInput { path: obj.clone(), len: len2, modified: modified2, dev: dev2, ino: ino2 }],
        }]);
        assert_eq!(plan.resolve_natives_for_run(&plan_path).files.get("NatLib.Basic"), Some(&so));
        std::fs::remove_file(&so).unwrap();
        assert!(plan.resolve_natives_for_run(&plan_path).files.is_empty(), "deleted .so must invalidate mapping");

        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn native_fingerprints_transitive_diamond_pure_and_linear_scale() {
        use super::*;
        let mk_mod = |name: &str, imports: &[&str]| Module {
            name: name.into(),
            file: PathBuf::from(format!("/tmp/{name}.lean")),
            package: Some("r".into()),
            module: false,
            imports: imports.iter().map(|i| Import {
                module: (*i).into(),
                is_exported: true,
                import_all: false,
                is_meta: false,
            }).collect(),
            settings: serde_json::value::RawValue::from_string("[]".into()).unwrap(),
            precompile: false,
            warnings: Vec::new(),
            olean: None,
            lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            server_options: None,
            skip_stock_olean: false,
            cli_defines: Vec::new(),
            raw_lean: false,
        };
        let mk_row = |lib: &str, hash: &str| NativeFile {
            package: "r".into(),
            library: lib.into(),
            modules: vec![lib.into()],
            file: Some(PathBuf::from(format!("/tmp/{lib}.so"))),
            hash: hash.into(),
            inputs: Vec::new(),
        };

        // Diamond: Top -> {Left, Right} -> Base, with Base + Left + Right owning native libs, plus an isolated pure branch.
        // Deliberately placed out of topological order to verify order-independence.
        let plan = Plan {
            root: Some("r".into()),
            targets: Vec::new(),
            modules: vec![
                mk_mod("Top", &["Left", "Right", "PureTop"]),
                mk_mod("Left", &["Base"]),
                mk_mod("Right", &["Base"]),
                mk_mod("Base", &[]),
                mk_mod("PureTop", &["PureLeaf"]),
                mk_mod("PureLeaf", &[]),
            ],
            env: Vec::new(),
            natives: vec![
                Natives { package: "r".into(), library: "Right".into(), modules: vec!["Right".into()] },
                Natives { package: "r".into(), library: "Base".into(), modules: vec!["Base".into()] },
                Natives { package: "r".into(), library: "Left".into(), modules: vec!["Left".into()] },
            ],
            custom_targets: Vec::new(),
            leap_only: false,
            olean_only: false,
            native_files: None,
            root_lean_options: None,
            root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(),
            root_server_options: None,
        };
        let rows = vec![mk_row("Base", "h_base_1"), mk_row("Left", "h_left_1"), mk_row("Right", "h_right_1")];
        let mut verified: rustc_hash::FxHashSet<(String, String)> = Default::default();
        verified.insert(("r".into(), "Base".into()));
        verified.insert(("r".into(), "Left".into()));
        // Leave Right unverified: Base & Left stay verified ("v:"), Right & Top become unverified ("u:").
        let fp_partial = plan.native_fingerprints(&rows, &verified);
        assert!(!fp_partial.contains_key("PureLeaf"), "pure leaf must be excluded");
        assert!(!fp_partial.contains_key("PureTop"), "pure branch must be excluded");
        assert!(fp_partial["Base"].starts_with("v:"));
        assert!(fp_partial["Left"].starts_with("v:"));
        assert!(fp_partial["Right"].starts_with("u:"));
        assert!(fp_partial["Top"].starts_with("u:"));
        assert_ne!(fp_partial["Left"], fp_partial["Base"]);
        assert_ne!(fp_partial["Top"], fp_partial["Right"]);

        // Verifying Right transitions both Right and Top to "v:" without changing Base/Left.
        verified.insert(("r".into(), "Right".into()));
        let fp_all = plan.native_fingerprints(&rows, &verified);
        assert_eq!(fp_all["Base"], fp_partial["Base"]);
        assert_eq!(fp_all["Left"], fp_partial["Left"]);
        assert!(fp_all["Right"].starts_with("v:"));
        assert!(fp_all["Top"].starts_with("v:"));

        // Changing Base's hash invalidates Base, Left, Right, and Top, while Pure stays absent.
        let rows_v2 = vec![mk_row("Base", "h_base_2"), mk_row("Left", "h_left_1"), mk_row("Right", "h_right_1")];
        let fp_v2 = plan.native_fingerprints(&rows_v2, &verified);
        for m in ["Base", "Left", "Right", "Top"] {
            assert_ne!(fp_v2[m], fp_all[m], "{m} must change when transitive native Base changes");
        }

        // Scale check: 2,000-module linear chain over 1 FFI library + 1,000-module pure chain must stay fast (non-quadratic).
        let mut big_mods = Vec::with_capacity(3000);
        big_mods.push(mk_mod("N0", &[]));
        for i in 1..2000 {
            let prev = format!("N{}", i - 1);
            big_mods.push(mk_mod(&format!("N{i}"), &[&prev]));
        }
        big_mods.push(mk_mod("P0", &[]));
        for i in 1..1000 {
            let prev = format!("P{}", i - 1);
            big_mods.push(mk_mod(&format!("P{i}"), &[&prev]));
        }
        let big_plan = Plan {
            root: Some("r".into()),
            targets: Vec::new(),
            modules: big_mods,
            env: Vec::new(),
            natives: vec![Natives { package: "r".into(), library: "N0".into(), modules: vec!["N0".into()] }],
            custom_targets: Vec::new(),
            leap_only: false,
            olean_only: false,
            native_files: None,
            root_lean_options: None,
            root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(),
            root_server_options: None,
        };
        let mut big_ver = rustc_hash::FxHashSet::default();
        big_ver.insert(("r".into(), "N0".into()));
        let big_rows = vec![mk_row("N0", "h_n0")];
        let t0 = std::time::Instant::now();
        let big_fp = big_plan.native_fingerprints(&big_rows, &big_ver);
        assert!(t0.elapsed() < std::time::Duration::from_secs(2), "native_fingerprints must be linear, took {:?}", t0.elapsed());
        assert_eq!(big_fp.len(), 2000);
        assert_eq!(big_fp["N0"], big_fp["N1999"]);
        assert!(!big_fp.contains_key("P0"));
        assert!(!big_fp.contains_key("P999"));
    }

    #[test]
    fn extract_lean_arg_defines_and_plan_settings_precedence() {
        use super::*;
        let s = |v: &[&str]| v.iter().map(|x| (*x).to_owned()).collect::<Vec<_>>();

        // Attached, split, clustered, non-D arg-taking flags, `--` stop, and `=` inside values.
        assert_eq!(
            extract_lean_arg_defines(
                &s(&[
                    "-j1",
                    "-R", "-Dignored=1",
                    "--root", "-DalsoIgnored=2",
                    "--root=-DstillIgnored=3",
                    "-DmaxHeartbeats=20000",
                    "-D", "weak.foo=a=b",
                    "-qDbar=true",
                    "-qD", "baz=",
                    "--",
                    "-DafterDashDash=99",
                ]),
                true,
            ),
            Ok(vec![
                ("maxHeartbeats".into(), "20000".into()),
                ("weak.foo".into(), "a=b".into()),
                ("bar".into(), "true".into()),
                ("baz".into(), "".into()),
            ]),
        );

        // Missing `=` and trailing `-D` errors match stock build/lean vs serve.
        assert_eq!(
            extract_lean_arg_defines(&s(&["-Dfoo"]), true),
            Err("invalid -D parameter, argument must contain '='".into()),
        );
        assert_eq!(
            extract_lean_arg_defines(&s(&["-D"]), true),
            Err("invalid -D parameter, argument must contain '='".into()),
        );
        assert_eq!(
            extract_lean_arg_defines(&s(&["-D"]), false),
            Err("argument missing for option '-D'".into()),
        );
        assert_eq!(extract_lean_arg_defines(&s(&["-j1", "-q", "--profile"]), true), Ok(vec![]));

        // Plan::settings(), Plan::server_settings(), and strip_target_weak_lean_args() scoping.
        let empty = RawValue::from_string("[]".into()).unwrap();
        let server_opts = RawValue::from_string(
            r#"[{"name":"pp.explicit","value":true,"frontend":true}]"#.into(),
        )
        .unwrap();
        let mut plan = Plan {
            root: Some("r".into()),
            targets: Vec::new(),
            modules: vec![
                Module {
                    name: "Dep".into(),
                    file: PathBuf::from("/tmp/Dep.lean"),
                    package: Some("dep".into()),
                    module: false,
                    imports: Vec::new(),
                    settings: empty.clone(),
                    precompile: false,
                    warnings: Vec::new(),
                    olean: None,
                    lean_args: s(&["-DmaxHeartbeats=88888"]),
                    weak_lean_args: s(&["-DmaxHeartbeats=11111"]),
                    server_options: None,
                    skip_stock_olean: false,
                    cli_defines: Vec::new(),
                    raw_lean: false,
                },
                Module {
                    name: "Root".into(),
                    file: PathBuf::from("/tmp/Root.lean"),
                    package: Some("r".into()),
                    module: false,
                    imports: Vec::new(),
                    settings: empty.clone(),
                    precompile: false,
                    warnings: Vec::new(),
                    olean: None,
                    lean_args: s(&["-D", "maxHeartbeats=44444"]),
                    weak_lean_args: s(&["-DmaxHeartbeats=33333"]),
                    server_options: Some(server_opts.clone()),
                    skip_stock_olean: false,
                    cli_defines: Vec::new(),
                    raw_lean: false,
                },
                Module {
                    name: "Plain".into(),
                    file: PathBuf::from("/tmp/Plain.lean"),
                    package: Some("r".into()),
                    module: false,
                    imports: Vec::new(),
                    settings: empty,
                    precompile: false,
                    warnings: Vec::new(),
                    olean: None,
                    lean_args: s(&["-j1"]),
                    weak_lean_args: Vec::new(),
                    server_options: None,
                    skip_stock_olean: false,
                    cli_defines: Vec::new(),
                    raw_lean: false,
                },
            ],
            env: Vec::new(),
            natives: Vec::new(),
            leap_only: false,
            olean_only: false,
            custom_targets: Vec::new(),
            native_files: None,
            root_lean_options: Some(RawValue::from_string(
                r#"[{"name":"pp.proofs","value":true,"frontend":true}]"#.into(),
            ).unwrap()),
            root_lean_args: s(&["-DmaxHeartbeats=33333"]),
            more_global_server_args: s(&["-DmaxHeartbeats=15000"]),
            root_server_options: Some(server_opts),
        };

        let settings = plan.settings();
        let dep_v: serde_json::Value = serde_json::from_str(settings["Dep"].get()).unwrap();
        assert_eq!(
            dep_v["cliDefines"],
            serde_json::json!([["maxHeartbeats", "11111"], ["maxHeartbeats", "88888"]]),
        );
        let root_v: serde_json::Value = serde_json::from_str(settings["Root"].get()).unwrap();
        assert_eq!(
            root_v["cliDefines"],
            serde_json::json!([["maxHeartbeats", "33333"], ["maxHeartbeats", "44444"]]),
        );
        // Non-`-D` flags produce byte-for-byte identical settings (no cliDefines key).
        let plain_v: serde_json::Value = serde_json::from_str(settings["Plain"].get()).unwrap();
        assert!(plain_v.get("cliDefines").is_none() && plain_v.get("cliDefineError").is_none());

        // Editor uses serverOptions + moreGlobalServerArgs, NOT leanArgs/weakLeanArgs.
        let srv_v: serde_json::Value = serde_json::from_str(plan.server_settings("Root").unwrap().get()).unwrap();
        assert_eq!(srv_v["cliDefines"], serde_json::json!([["maxHeartbeats", "15000"]]));
        assert_eq!(srv_v["settings"][0]["name"], "pp.explicit");

        // `leap lean` strips weak_lean_args only on the target module and marks skip_stock_olean.
        assert!(plan.strip_target_weak_lean_args("Root"));
        assert!(!plan.strip_target_weak_lean_args("Plain"));
        assert!(plan.modules[1].skip_stock_olean);
        assert!(!plan.modules[0].skip_stock_olean);
        let settings_after = plan.settings();
        let root_after: serde_json::Value = serde_json::from_str(settings_after["Root"].get()).unwrap();
        assert_eq!(root_after["cliDefines"], serde_json::json!([["maxHeartbeats", "44444"]]));
        let dep_after: serde_json::Value = serde_json::from_str(settings_after["Dep"].get()).unwrap();
        assert_eq!(
            dep_after["cliDefines"],
            serde_json::json!([["maxHeartbeats", "11111"], ["maxHeartbeats", "88888"]]),
        );

        // Explicit CLI `-D` appends after Lake's `lean_args` in `cliDefines`.
        apply_cli_defines(&mut plan.modules[1], &[("maxHeartbeats".into(), "99999".into())]);
        let settings_cli = plan.settings();
        let root_cli: serde_json::Value = serde_json::from_str(settings_cli["Root"].get()).unwrap();
        assert_eq!(
            root_cli["cliDefines"],
            serde_json::json!([["maxHeartbeats", "44444"], ["maxHeartbeats", "99999"]]),
        );

        // `resolve_from_meta` carries `rootLeanOptions` / `rootLeanArgs` and omits empty `"[]"`.
        let tmp = std::env::temp_dir().join(format!("leap-root-opts-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();
        let meta: WorkspaceMeta = serde_json::from_value(serde_json::json!({
            "root": "ws",
            "rootBaseName": "ws",
            "targets": [],
            "seedModules": [],
            "rootModules": [],
            "libs": [],
            "env": [],
            "customTargets": [],
            "rootLeanOptions": [{"name": "maxHeartbeats", "value": 20000, "frontend": true}],
            "rootLeanArgs": ["-Dpp.all=true"],
            "moreGlobalServerArgs": ["-Dpp.notation=false"],
            "rootServerOptions": []
        }))
        .unwrap();
        let (ws_plan, _) = resolve_from_meta(meta, &tmp.join("missing.txt"), &tmp).unwrap();
        let root_opts_v: serde_json::Value =
            serde_json::from_str(ws_plan.root_lean_options.as_deref().unwrap().get()).unwrap();
        assert_eq!(root_opts_v[0]["name"], "maxHeartbeats");
        assert_eq!(root_opts_v[0]["value"], 20000);
        assert_eq!(ws_plan.root_lean_args, vec!["-Dpp.all=true"]);
        assert!(ws_plan.root_server_options.is_none(), "empty [] rootServerOptions must normalize to None");
        let _ = std::fs::remove_dir_all(&tmp);
    }
}
