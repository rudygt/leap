//! The build's module artifacts (`crate::artifact`): where they are stored, and the artifact hash of every module the
//! build has in its environment, which the artifacts of its importers name in their manifests, and the kernel section
//! of every module the kernel has installed, which the kernel's sections of its importers name.
use super::layout::Layout;
use crate::artifact::{DirectImport, Hash, Header, Import, Manifest, Origin};
use crate::kernel::worker::{BootstrapSections, NativeModule, SectionAt, WireName, wire_name};
use std::path::PathBuf;

#[derive(Clone, Default)]
struct ArtifactsStatic {
    names: Vec<String>,
    /// The artifact of each dependency, and whether it is a stand-in.
    dep_artifacts: Vec<(Hash, bool)>,
    /// Each module's direct imports in source order, repeats included.
    direct: Vec<Vec<(usize, DirectImport)>>,
    /// Each module's place in the canonical order of all modules.
    rank: Vec<usize>,
}

pub(super) struct Artifacts {
    /// The store the build's artifacts are named by hash in.
    pub(super) dir: PathBuf,
    /// The identity of the toolchain's set the build lies over (`DependencySet::toolchain_key`).
    base: Hash,
    /// The number of dependencies, which come first in the build's order.
    deps: usize,
    /// The number of the toolchain's modules among them, which come first.
    toolchain: usize,
    /// Build-constant module graph tables, frozen once before fork/dispatch so module threads share them without cloning.
    static_data: crate::shared::Shared<ArtifactsStatic>,
    /// The artifact of each module of the build in the environment, and whether it is a stand-in (64-entry chunks).
    present: crate::shared::Shared<Vec<crate::shared::Shared<Vec<Option<(Hash, bool)>>>>>,
    /// The hash of each installed module's kernel section (64-entry chunks).
    kernel: crate::shared::Shared<Vec<crate::shared::Shared<Vec<Option<Hash>>>>>,
    /// Partial definitions that their declaring module exports as axioms.
    partial_axioms: crate::shared::AppendVec<(u32, WireName)>,
}

const ARTIFACT_CHUNK: usize = 32;

fn make_chunks<T: Clone + 'static>(n: usize, init: T) -> crate::shared::Shared<Vec<crate::shared::Shared<Vec<T>>>> {
    let mut chunks = Vec::with_capacity(n.div_ceil(ARTIFACT_CHUNK));
    let mut rem = n;
    while rem > 0 {
        let len = rem.min(ARTIFACT_CHUNK);
        chunks.push(crate::shared::Shared::from(vec![init.clone(); len]));
        rem -= len;
    }
    crate::shared::Shared::from(chunks)
}

impl Artifacts {
    pub(super) fn new(dir: PathBuf, set: &super::deps::DependencySet, layout: &Layout, partial_axioms: Vec<(u32, WireName)>) -> Self {
        let direct: Vec<Vec<(usize, DirectImport)>> = layout.imports.iter().map(|is| is.iter().map(|(j, flags)| (*j, DirectImport {
            module: layout.names[*j].clone(),
            public: flags.contains('p'), all: flags.contains('a'), meta: flags.contains('m'),
        })).collect()).collect();
        let all: Vec<usize> = (0..layout.names.len()).collect();
        let order = crate::artifact::canonical_order(&all, &|j| direct[j].iter().map(|&(i, _)| i).collect(), &|j| layout.names[j].clone());
        let mut rank = vec![0; layout.names.len()];
        for (i, k) in order.into_iter().enumerate() { rank[k] = i; }
        let n = layout.names.len();
        let dep_artifacts = set.modules[..layout.deps].iter().map(|m| (m.hash, m.header.origin == Origin::StandIn)).collect();
        let static_data = crate::shared::Shared::from(ArtifactsStatic {
            names: layout.names.clone(),
            dep_artifacts,
            direct,
            rank,
        });
        Artifacts { dir, base: set.toolchain_key(), deps: layout.deps, toolchain: set.toolchain_len(),
            static_data, present: make_chunks(n, None), kernel: make_chunks(n, None), partial_axioms: partial_axioms.into() }
    }

    /// Drop the per-module graph tables (`names`, `direct`, `rank`, `dep_artifacts`) in a template before forking:
    /// every forked worker rebuilds them from its extended layout in [`Artifacts::extended`], so keeping them in the
    /// template only holds dead memory and causes workers to free inherited pages on replace.
    pub(super) fn trim_for_template(&mut self) {
        self.static_data = crate::shared::Shared::from(ArtifactsStatic::default());
    }

    /// The artifacts over `layout`, which extends the layout these are over by modules after the same dependencies,
    /// with the dependencies' environment and kernel entries these hold.
    pub(super) fn extended(&self, set: &super::deps::DependencySet, layout: &Layout) -> Self {
        assert_eq!(layout.deps, self.deps, "an extended layout has the same dependencies");
        let mut a = Artifacts::new(self.dir.clone(), set, layout, self.partial_axioms.iter().cloned().collect());
        for k in 0..self.deps {
            if let Some(v) = self.present[k / ARTIFACT_CHUNK][k % ARTIFACT_CHUNK] {
                a.present[k / ARTIFACT_CHUNK][k % ARTIFACT_CHUNK] = Some(v);
            }
            if let Some(v) = self.kernel[k / ARTIFACT_CHUNK][k % ARTIFACT_CHUNK] {
                a.kernel[k / ARTIFACT_CHUNK][k % ARTIFACT_CHUNK] = Some(v);
            }
        }
        a
    }

    pub(super) fn freeze_for_fork(&mut self) {
        self.static_data.freeze();
        self.present.freeze_with(|chunks| {
            for c in chunks.iter_mut() {
                c.freeze();
            }
        });
        self.kernel.freeze_with(|chunks| {
            for c in chunks.iter_mut() {
                c.freeze();
            }
        });
        self.partial_axioms.freeze();
    }

    pub(super) fn layer_for_lane(&mut self) {
        self.static_data.freeze_in_lane();
        self.present.freeze_in_lane();
        self.kernel.freeze_in_lane();
        self.partial_axioms.layer_for_lane();
    }

    #[allow(dead_code)]
    pub(super) fn view(sealed: &'static Self) -> Self {
        Self {
            dir: sealed.dir.clone(),
            base: sealed.base,
            deps: sealed.deps,
            toolchain: sealed.toolchain,
            static_data: crate::shared::Shared::view(&sealed.static_data),
            present: crate::shared::Shared::view(&sealed.present),
            kernel: crate::shared::Shared::view(&sealed.kernel),
            partial_axioms: crate::shared::AppendVec::view(&sealed.partial_axioms),
        }
    }

    /// Module `k` is in the environment, from the artifact `hash` of origin `origin`.
    pub(super) fn set(&mut self, k: usize, hash: Hash, origin: Origin) {
        let chunk = &mut self.present[k / ARTIFACT_CHUNK];
        chunk[k % ARTIFACT_CHUNK] = Some((hash, origin == Origin::StandIn));
    }

    /// Module `k`'s kernel section, of hash `hash`, is installed in the kernel.
    pub(super) fn set_kernel(&mut self, k: usize, hash: Hash) {
        let chunk = &mut self.kernel[k / ARTIFACT_CHUNK];
        chunk[k % ARTIFACT_CHUNK] = Some(hash);
    }

    pub(super) fn kernel_hash(&self, k: usize) -> Option<Hash> {
        self.kernel[k / ARTIFACT_CHUNK][k % ARTIFACT_CHUNK]
    }

    pub(super) fn record_partial_axioms<'a>(&mut self, k: usize, st: &crate::env::Store,
        consts: impl IntoIterator<Item = &'a crate::env::Const>, visibility: &serde_json::Value,
    ) {
        let Some(axioms) = visibility["axioms"].as_array().filter(|axioms| !axioms.is_empty()) else { return };
        for item in consts.into_iter().filter_map(|c| {
            if !matches!(c.kind, crate::env::Kind::Def { partial: true, .. }) {
                return None;
            }
            axioms.contains(&crate::record::name_json(&st.names, c.name))
                .then(|| (k as u32, wire_name(&st.names, c.name)))
        }) {
            self.partial_axioms.push(item);
        }
    }

    pub(super) fn partial_axioms_json<'a>(st: &crate::env::Store,
        consts: impl IntoIterator<Item = &'a crate::env::Const>, visibility: &serde_json::Value,
    ) -> Vec<serde_json::Value> {
        let Some(axioms) = visibility["axioms"].as_array().filter(|axioms| !axioms.is_empty()) else { return Vec::new() };
        consts.into_iter().filter_map(|c| {
            if !matches!(c.kind, crate::env::Kind::Def { partial: true, .. }) {
                return None;
            }
            let j = crate::record::name_json(&st.names, c.name);
            axioms.contains(&j).then_some(j)
        }).collect()
    }

    pub(super) fn record_partial_axioms_json(&mut self, k: usize, names: &mut crate::name::Names, partial_axioms: &[serde_json::Value]) {
        for j in partial_axioms {
            let n = crate::info::name(names, j);
            self.partial_axioms.push((k as u32, wire_name(names, n)));
        }
    }

    /// The partial definitions the build's modules export as axioms, by module.
    pub(super) fn partial_axioms(&self) -> &crate::shared::AppendVec<(u32, WireName)> {
        &self.partial_axioms
    }

    pub(super) fn name(&self, k: usize) -> &str {
        &self.static_data.names[k]
    }

    /// The artifact hash of module `k`, when it is in the environment.
    pub(super) fn artifact(&self, k: usize) -> Option<Hash> {
        self.present[k / ARTIFACT_CHUNK][k % ARTIFACT_CHUNK].map(|(hash, _)| hash)
    }

    /// The artifact hash of module `k`.
    pub(super) fn hash(&self, k: usize) -> Hash {
        self.present[k / ARTIFACT_CHUNK][k % ARTIFACT_CHUNK].unwrap_or_else(|| panic!("{} has no artifact", self.static_data.names[k])).0
    }

    /// Module `k`'s import closure, in canonical order.
    pub(super) fn closure(&self, k: usize) -> Vec<usize> {
        let mut closure = Vec::new();
        let mut seen = vec![false; self.static_data.names.len()];
        let mut todo: Vec<usize> = self.static_data.direct[k].iter().map(|&(j, _)| j).collect();
        while let Some(j) = todo.pop() {
            if std::mem::replace(&mut seen[j], true) { continue; }
            closure.push(j);
            todo.extend(self.static_data.direct[j].iter().map(|&(i, _)| i));
        }
        // Restricting a topological order with lexical tie-breaking to an import closure preserves its order.
        closure.sort_unstable_by_key(|&j| self.static_data.rank[j]);
        closure
    }

    /// The header of the artifact of module `k` of origin `origin`.
    pub(super) fn header(&self, k: usize, origin: Origin) -> Header {
        Header { module: self.static_data.names[k].clone(), origin, base: self.base, direct: self.static_data.direct[k].iter().map(|(_, d)| d.clone()).collect() }
    }

    /// The manifest of module `k`'s artifact: its import closure outside the toolchain's set, the dependencies' and the
    /// build's, in canonical order, so that a module's artifact is the same however a build splits the modules over the
    /// toolchain between its dependencies and itself. Every module of the closure is in the environment.
    pub(super) fn manifest(&self, k: usize) -> Manifest {
        self.manifest_of(k, |j| self.present[j / ARTIFACT_CHUNK][j % ARTIFACT_CHUNK]).unwrap_or_else(|j| panic!("{} imports {}, which is not in the environment", self.static_data.names[k], self.static_data.names[j]))
    }

    pub(super) fn manifest_refs(&self, k: usize) -> Vec<crate::artifact::ImportRef<'_>> {
        self.closure(k).into_iter().filter(|&j| j >= self.toolchain).map(|j| {
            let (hash, stand_in) = if j < self.deps {
                self.static_data.dep_artifacts[j]
            } else {
                self.present[j / ARTIFACT_CHUNK][j % ARTIFACT_CHUNK].unwrap_or_else(|| panic!("{} imports {}, which is not in the environment", self.static_data.names[k], self.static_data.names[j]))
            };
            crate::artifact::ImportRef { module: &self.static_data.names[j], hash, stand_in }
        }).collect()
    }

    /// The manifest of module `k`'s artifact when each module `j` of its closure has the artifact `artifact(j)` (its
    /// hash, and whether it is a stand-in's): the first module of the closure without one when there is one.
    pub(super) fn manifest_of(&self, k: usize, artifact: impl Fn(usize) -> Option<(Hash, bool)>) -> Result<Manifest, usize> {
        self.closure(k).into_iter().filter(|&j| j >= self.toolchain).map(|j| {
            let (hash, stand_in) = if j < self.deps { self.static_data.dep_artifacts[j] } else { artifact(j).ok_or(j)? };
            Ok(Import { module: self.static_data.names[j].clone(), hash, stand_in })
        }).collect()
    }

    /// Module `k` as the kernel's sections name it: the kernel section of each direct import, in source order, repeats
    /// included. Every direct import is installed in the kernel.
    pub(super) fn native(&self, k: usize, modules: &crate::modules::Modules) -> NativeModule {
        self.native_with(k, module_partial_axioms(&self.partial_axioms, modules, k as u32))
    }

    pub(super) fn native_without_axioms(&self, k: usize) -> NativeModule {
        self.native_with(k, Vec::new())
    }

    /// The dependency set's modules, whose kernel sections are `placed`, as the kernel's bootstrap replay takes them.
    pub(super) fn bootstrap_sections(&self, placed: &[SectionAt], modules: &crate::modules::Modules) -> BootstrapSections {
        let sections = placed.iter().enumerate().map(|(k, at)| {
            let seen = seen_by_module(&self.partial_axioms, modules, k as u32).into_iter().map(|i| i as u32).collect();
            (self.native_with(k, seen), at.clone())
        }).collect();
        BootstrapSections { partial_axioms: self.partial_axioms.iter().cloned().collect(), sections }
    }

    fn native_with<A>(&self, k: usize, partial_axioms: Vec<A>) -> NativeModule<A> {
        let imports = self.static_data.direct[k].iter().map(|&(j, _)| {
            (j as u32, self.kernel[j / ARTIFACT_CHUNK][j % ARTIFACT_CHUNK].unwrap_or_else(|| panic!("{} imports {}, which the kernel does not have", self.static_data.names[k], self.static_data.names[j])))
        }).collect();
        NativeModule { index: k as u32, name: self.static_data.names[k].clone(), imports, partial_axioms }
    }
}

/// The exported partial axioms `all` the build's module `k` sees as axioms.
pub(crate) fn module_partial_axioms(all: &crate::shared::AppendVec<(u32, WireName)>, modules: &crate::modules::Modules, k: u32) -> Vec<(u32, WireName)> {
    seen_by_module(all, modules, k).into_iter().map(|i| all[i].clone()).collect()
}

/// The indices in `all` of the exported partial axioms the build's module `k` sees as axioms.
fn seen_by_module(all: &crate::shared::AppendVec<(u32, WireName)>, modules: &crate::modules::Modules, k: u32) -> Vec<usize> {
    if all.is_empty() { return Vec::new(); }
    let current = modules.index(modules.name(k)).expect("known module");
    seen(all, modules, &modules.visible(current)).collect()
}

/// The exported partial axioms `all` a module of view `view` sees as axioms: those of the modules it sees, but not
/// those of a module whose private part it sees, as it sees their definitions.
pub(crate) fn seen_as_axioms(all: &crate::shared::AppendVec<(u32, WireName)>, modules: &crate::modules::Modules, view: &crate::modules::ModuleSet) -> Vec<(u32, WireName)> {
    seen(all, modules, view).map(|i| all[i].clone()).collect()
}

/// The indices in `all` of the exported partial axioms a module of view `view` sees as axioms ([`seen_as_axioms`]).
fn seen<'a>(all: &'a crate::shared::AppendVec<(u32, WireName)>, modules: &'a crate::modules::Modules, view: &'a crate::modules::ModuleSet) -> impl Iterator<Item = usize> + 'a {
    let mut last: Option<(u32, bool)> = None;
    all.iter().enumerate().filter(move |&(_, &(owner, _))| {
        if let Some((prev, vis)) = last && prev == owner {
            return vis;
        }
        let m = modules.index(modules.name(owner)).expect("known partial axiom owner");
        let vis = view.contains(m) && !view.private(m);
        last = Some((owner, vis));
        vis
    }).map(|(i, _)| i)
}
