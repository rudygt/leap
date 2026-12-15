//! Immutable module results shared by the workers of a dependency build: each published module's status row, which
//! names a built module's artifact in the store `artifacts/`.
use super::module_data::ModuleData;
use super::driver::Cx;
use super::layout::Layout;
use crate::artifact::{Artifact, Section};
use crate::modules::Exported;
use crate::parse::state::Module;
use rustc_hash::FxHashMap;
use serde_json::Value;
use std::{fs, path::{Path, PathBuf}, time::Duration};

pub(super) struct Stripe {
    dir: PathBuf,
    index: usize,
    count: usize,
    /// Restored modules and the instructions their ingest, kernel check and metadata took.
    restores: std::cell::Cell<[u64; 4]>,
}

/// Whether to cryptographically verify an artifact on restore, and optionally with which reusable scratch buffer.
pub(super) enum Verify<'a> {
    Skip,
    Alloc,
    WithBuf(&'a mut [u8]),
}

impl Verify<'_> {
    fn from_flag(verify: bool) -> Self {
        if verify { Self::Alloc } else { Self::Skip }
    }
}

impl Stripe {
    /// Where a lane's process leaves what it learned about the runtime's functions for the zygote
    /// (`lean_rt::learned`): a file per module, under the checkpoints.
    pub(super) fn learned_dir(&self) -> PathBuf { self.dir.join("learned") }

    pub(super) fn from_env() -> Option<Self> {
        let text = std::env::var("LEAP_BUILD_STRIPE").ok()?;
        let (index, count) = text.split_once('/').expect("stripe INDEX/COUNT");
        let index = index.parse().expect("stripe index");
        let count = count.parse().expect("stripe count");
        assert!(index < count, "stripe index must be below count");
        let dir = std::env::var_os("LEAP_BUILD_CHECKPOINTS").expect("shared module checkpoint directory").into();
        Some(Self::lane(dir, index, count))
    }

    /// Lane `index` of `count` sharing the checkpoints in `dir`.
    pub(super) fn lane(dir: PathBuf, index: usize, count: usize) -> Self {
        Self { dir, index, count, restores: Default::default() }
    }

    /// The lane's plan: every selected module in build order (the imports it plans views and the meta layer for), and
    /// the scheduler that hands out the modules it builds or restores, besides those it `held` when it started.
    pub(super) fn plan(&self, layout: &Layout, selected: &[bool], held: &[bool]) -> (Vec<usize>, Lane) {
        let order: Vec<usize> = (layout.deps..layout.names.len()).filter(|&k| selected[k]).collect();
        (order, Lane::new(self, layout, selected, held))
    }

    fn published(&self, k: usize) -> bool { published(&self.dir, k) }

    /// The plan of a process the build's zygote forked to build module `k`, whose imports it installed: `k` alone, none
    /// restored, and no other lane's state read from the checkpoint directory.
    pub(super) fn forked(&self, layout: &Layout, k: usize, held: &[bool]) -> Lane {
        let n = layout.names.len();
        let mut owned = vec![false; n];
        owned[k] = true;
        let mut local = held.to_vec();
        local[k] = true;
        Lane { selected: Vec::new(), priority: Vec::new(), importers: Vec::new(), unpublished_imports: Vec::new(),
            newly_published: Vec::new(), newly_ready: Vec::new(), changes: 0, owned, local, queue: [k].into(), deps: layout.deps,
            imports: Vec::new(), published: Vec::new(), claimed: Vec::new(), watch: None,
            gone: Vec::new(), released: false, held: false, starved: None }
    }

    /// Claim module `k` for this lane: false when another lane has.
    fn claim(&self, k: usize) -> bool { self.claim_for(k, self.index) }

    /// Claim module `k` for lane `lane`: false when another lane has.
    fn claim_for(&self, k: usize, lane: usize) -> bool {
        match fs::OpenOptions::new().write(true).create_new(true).open(self.dir.join(format!("claim-{k}"))) {
            Ok(mut f) => { std::io::Write::write_all(&mut f, lane.to_string().as_bytes()).expect("write module claim"); true }
            Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => false,
            Err(err) => panic!("claim module {k}: {err}"),
        }
    }

    fn claimed_by(&self, k: usize) -> Option<usize> {
        fs::read_to_string(self.dir.join(format!("claim-{k}"))).ok()?.trim().parse().ok()
    }

    /// Whether lane `i` ended for good, or retired: it builds nothing more, and holds no claim.
    fn gone(&self, i: usize) -> bool { self.dir.join(format!("gone-{i}")).exists() }

    /// Mark this lane gone, which wakes the others.
    fn mark_gone(&self) {
        fs::write(self.dir.join(format!("gone-{}", self.index)), "").expect("mark a lane gone");
    }

    /// This lane ended for good, as its supervisor saw: publish `failed`, the status row of the module it ended in
    /// (`(k, row)`), release its other claims, which the other lanes then take, and mark it gone, so that no lane waits
    /// for it.
    pub(super) fn abandon(&self, failed: Option<(usize, Value)>) {
        if let Some((k, row)) = failed && !self.published(k) {
            self.publish(k, &row);
        }
        for entry in fs::read_dir(&self.dir).expect("lane checkpoints").flatten() {
            let Some(k) = entry.file_name().to_str().and_then(|n| n.strip_prefix("claim-")?.parse::<usize>().ok()) else { continue };
            if self.claimed_by(k) == Some(self.index) && !self.published(k) {
                fs::remove_file(entry.path()).expect("release a claim");
            }
        }
        self.mark_gone();
    }

    /// The store of the build's artifacts.
    pub(super) fn artifacts(&self) -> PathBuf {
        self.dir.join("artifacts")
    }

    pub(super) fn load(&self, k: usize, wait: bool) -> Option<Value> {
        loop {
            match fs::read(self.dir.join(k.to_string()).join("status.json")) {
                Ok(bytes) => return Some(serde_json::from_slice(&bytes).expect("checkpoint status")),
                Err(err) if err.kind() == std::io::ErrorKind::NotFound && wait => {
                    std::thread::sleep(Duration::from_millis(50));
                }
                Err(err) if err.kind() == std::io::ErrorKind::NotFound => return None,
                Err(err) => panic!("read module checkpoint: {err}"),
            }
        }
    }

    /// Import module `k`, `module`, from the artifact its status row `row` names.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn restore(&self, cx: &mut Cx, k: usize, module: &str, row: &Value, verify: Verify<'_>, cache_store: Option<&Path>, defer_kernel: bool) -> bool {
        let hash = crate::artifact::of_hex(row["artifact"].as_str().expect("a built module's artifact")).expect("an artifact hash");
        let store = cache_store.map(Path::to_path_buf).unwrap_or_else(|| cx.artifacts.dir.clone());
        let Some([ingest, kernel, rest]) = restore_artifact_with_trust(cx, &store, k, module, &hash, verify, true, cache_store.is_some(), defer_kernel) else { return false };
        let [n, i, kn, r] = self.restores.get();
        self.restores.set([n + 1, i + ingest, kn + kernel, r + rest]);
        true
    }
}

/// Import module `k`, `module`, from its artifact `hash` in the build's store, which must be the artifact this build
/// would make of it (its header and manifest the build's): the instructions it took (reading, the kernel section, the
/// rest), or none when it is another's. When `verify` is true (artifacts arriving from outside this build's own lanes),
/// every section's BLAKE3 hash is checked before installing.
pub(super) fn restore_artifact(cx: &mut Cx, k: usize, module: &str, hash: &crate::artifact::Hash, verify: bool) -> Option<[u64; 3]> {
    let store = cx.artifacts.dir.clone();
    restore_artifact_from(cx, &store, k, module, hash, verify, true)
}

/// Like [`restore_artifact`], reading the artifact from `store` and optionally skipping section verification or
/// `lean_meta::install_module_entries` when `module` is already mapped as a dependency image in `lean-rt`.
pub(super) fn restore_artifact_from(
    cx: &mut Cx,
    store: &Path,
    k: usize,
    module: &str,
    hash: &crate::artifact::Hash,
    verify: bool,
    load_entries: bool,
) -> Option<[u64; 3]> {
    restore_artifact_with_trust(cx, store, k, module, hash, Verify::from_flag(verify), load_entries, false, false)
}

pub(super) fn restore_artifact_from_cache(
    cx: &mut Cx,
    cache_store: &Path,
    k: usize,
    module: &str,
    hash: &crate::artifact::Hash,
) -> Option<[u64; 3]> {
    restore_artifact_with_trust(cx, cache_store, k, module, hash, Verify::Alloc, true, true, false)
}

#[allow(clippy::too_many_arguments)]
fn restore_artifact_with_trust(
    cx: &mut Cx,
    store: &Path,
    k: usize,
    module: &str,
    hash: &crate::artifact::Hash,
    verify: Verify<'_>,
    load_entries: bool,
    from_user_cache: bool,
    defer_kernel: bool,
) -> Option<[u64; 3]> {
    // An artifact the build did not make comes from another process's store, often another machine's.
    let artifact = Artifact::open(store, hash).unwrap_or_else(|e| panic!("{module}: {e}"));
    let check_manifest = match verify {
        Verify::Skip => false,
        Verify::Alloc => {
            artifact.verify().unwrap_or_else(|e| panic!("{module}: {e}"));
            true
        }
        Verify::WithBuf(buf) => {
            artifact.verify_with_buf(buf).unwrap_or_else(|e| panic!("{module}: {e}"));
            true
        }
    };
    if check_manifest
        && (artifact.header != cx.artifacts.header(k, artifact.header.origin)
            || artifact.manifest().unwrap_or_else(|e| panic!("{module}: {e}")) != cx.artifacts.manifest(k))
    {
        return None;
    }
    let section = |s| artifact.section(s).unwrap_or_else(|e| panic!("{module}: {e}"));
    let output: ModuleData = crate::json::from_slice_deep(section(Section::Module)).expect("module data");
    if output.visibility["unknown"].as_array().is_some_and(|names| !names.is_empty()) {
        return None;
    }
    let t0 = crate::instr::count_with_workers();
    if !super::recovery::in_lane() {
        super::driver::enter_module_restore(cx, module);
        super::driver::enter_module_lean_meta(cx);
    } else {
        super::driver::enter_module(cx, module);
    }
    if load_entries {
        crate::elab::lean_meta::install_module_entries(
            &mut cx.e, module, &artifact, output.entries_immutable,
            output.cold_entries_immutable, output.cold_entries_exts,
            output.ir_immutable, output.ir_exts, output.ir_decls,
        ).expect("read module entries");
    }
    let meta = &mut cx.e.m;
    let index = meta.modules.as_ref().expect("the build's modules").current.expect("the module entered");
    let (const_off, const_len, _) = artifact.place(Section::Constants).unwrap_or_else(|e| panic!("{module}: {e}"));
    let sec = super::const_section::ConstSection::parse(artifact.section_lazy(Section::Constants).unwrap_or_else(|e| panic!("{module}: {e}")))
        .unwrap_or_else(|e| panic!("{module}: parse constants: {e}"));
    let mut name_memo = super::const_section::DecodeMemo::default();
    let mut const_entries = Vec::with_capacity(sec.const_count());
    let mut wf_names = Vec::with_capacity(sec.wf_count());
    let mut structural_names = Vec::with_capacity(sec.structural_count());
    {
        let empty = FxHashMap::default();
        let mut sink = super::const_section::MutStoreSink { st: &mut meta.st, persist: true, renamed: &empty };
        for i in 0..sec.const_count() {
            let (name_id, lparams) = sec.const_name_and_lparams(i);
            let name = sec.decode_name(name_id, &mut sink, &mut name_memo);
            const_entries.push((i as u32, name, lparams));
        }
        for i in 0..sec.wf_count() {
            let name = sec.decode_name(sec.wf_name_id(i), &mut sink, &mut name_memo);
            wf_names.push((i as u32, name));
        }
        for i in 0..sec.structural_count() {
            let name = sec.decode_name(sec.structural_name_id(i), &mut sink, &mut name_memo);
            structural_names.push((i as u32, name));
        }
    }
    let mapped = crate::env::MappedModule::deferred(artifact.path.clone(), const_off, const_len, artifact.hash);
    let mapped_mod = meta.env.add_mapped_module(mapped);
    for (wf_idx, name) in wf_names {
        meta.env.push_lazy_wf(name, mapped_mod, wf_idx, index);
    }
    for (struct_idx, name) in structural_names {
        meta.env.push_lazy_structural(name, mapped_mod, struct_idx, index);
    }
    let mut forms = FxHashMap::default();
    for (key, form) in [("absent", Exported::Absent), ("axioms", Exported::Axiom)] {
        for n in output.visibility[key].as_array().into_iter().flatten() {
            forms.insert(crate::info::name(&mut meta.st.names, n), form);
        }
    }
    let is_zygote = !super::recovery::in_lane();
    let already_in_kernel = is_zygote && meta.kernel_preinstalled.remove(&(k as u32));
    let prev_partial_axioms = cx.artifacts.partial_axioms().len();
    if !already_in_kernel {
        cx.artifacts.record_partial_axioms_json(k, &mut meta.st.names, &output.partial_axioms);
    }
    for (const_idx, name, lparams) in const_entries {
        let form = forms.get(&name).copied().unwrap_or(Exported::AsIs);
        if meta.loaded_copy(name).is_some() {
            let c = meta.env.decode_mapped_const(mapped_mod, const_idx, &meta.st);
            if meta.adopt_const(&c, form) {
                continue;
            }
            meta.add_const(c, form);
        } else {
            meta.add_lazy_const(name, (mapped_mod, const_idx), lparams, form);
        }
    }
    let t1 = crate::instr::count_with_workers();
    // The kernel installs the module from its section, as the lane that built it committed it.
    let (offset, len, kernel_hash) = artifact.place(Section::Kernel).unwrap_or_else(|e| panic!("{module}: {e}"));
    if already_in_kernel {
        assert_eq!(cx.artifacts.kernel_hash(k), Some(kernel_hash), "{module}: preinstalled kernel section hash mismatch");
    } else {
        let at = crate::kernel::worker::SectionAt { path: artifact.path.clone(), offset: offset as u64, len: len as u64, hash: kernel_hash };
        let modules = meta.modules.as_ref().expect("the build's modules");
        let native = cx.artifacts.native(k, modules);
        if is_zygote && defer_kernel {
            meta.kernel_deferred.push((native.clone(), at.clone(), from_user_cache));
        } else {
            meta.with_live_kernel(|kernel| {
                match (is_zygote, from_user_cache) {
                    (true, false) => kernel.import_section_async(native.clone(), at.clone()),
                    (false, false) => kernel.import_section(native.clone(), at.clone()),
                    (true, true) => kernel.import_cached_section_async(native.clone(), at.clone()),
                    (false, true) => kernel.import_cached_section(native.clone(), at.clone()),
                }
            }).expect("checkpoint imports use the kernel")
                .unwrap_or_else(|e| panic!("{module}: installing its kernel section: {e}"));
            if is_zygote {
                meta.kernel_replayed.push((native.clone(), at.clone(), from_user_cache));
            }
        }
        meta.root_kernels.sources.imported.push((crate::kernel::worker::NativeModule { partial_axioms: Vec::new(), ..native }, at));
        if meta.root_kernels.sources.partial_axioms.len() == prev_partial_axioms {
            meta.root_kernels.sources.partial_axioms.extend_from_slice(&cx.artifacts.partial_axioms()[prev_partial_axioms..]);
        } else {
            meta.root_kernels.sources.partial_axioms = cx.artifacts.partial_axioms().to_vec();
        }
        cx.artifacts.set_kernel(k, kernel_hash);
    }
    let meta = &mut cx.e.m;
    meta.kernel_pending.clear();
    let t2 = crate::instr::count_with_workers();
    cx.e.restore_recursion(&output.recursion);
    let meta = &mut cx.e.m;
    crate::record_bin::decode_each(meta, |m| &mut m.st.names, section(Section::Records), |m, record| {
        m.install_entry(&record);
    }).expect("checkpoint records");
    crate::elab::lean_meta::drop_records(module);
    meta.entries_changed();
    let entries: Vec<_> = output.parser.as_array().expect("parser entries").iter()
        .map(|entry| crate::parse::state::entry_of(&mut meta.st.names, entry).expect("parser entry")).collect();
    let has_parser_entries = !entries.is_empty();
    cx.export.add(module.into(), Module { imports: output.imports, entries });
    if !has_parser_entries {
        cx.export.mark_empty_built(module);
    }
    cx.renamed.insert(index, output.renames.iter().map(|(stock, ours)| {
        (crate::info::name(&mut meta.st.names, stock), crate::info::name(&mut meta.st.names, ours))
    }).collect());
    cx.artifacts.set(k, *hash, artifact.header.origin);
    if load_entries && !super::recovery::in_lane() {
        let warmed = cx.e.lean_meta_warm_module_parser_decodes(module, has_parser_entries);
        if warmed {
            cx.e.m.root_kernels.close();
        }
        crate::elab::lean_meta::warm_restored_module_caches(&mut cx.e, module);
        crate::elab::lean_meta::on_zygote_restore(&cx.e, module, warmed);
    }
    Some([t1 - t0, t2 - t1, crate::instr::count_with_workers() - t2])
}

impl Stripe {
    /// Install published module `k` from its checkpoint `row` into `held`, restoring it from its artifact when it is built
    /// or stood in and `held` has every module of the build it imports.
    pub(super) fn install(&self, cx: &mut Cx, layout: &Layout, k: usize, row: &Value, held: &mut Held) -> Install {
        self.install_checked(cx, layout, k, row, held, Verify::Alloc, None, false)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn install_checked(&self, cx: &mut Cx, layout: &Layout, k: usize, row: &Value, held: &mut Held, verify: Verify<'_>, cache_store: Option<&Path>, defer_kernel: bool) -> Install {
        let m = &layout.names[k];
        assert_eq!(row["module"], m.as_str(), "checkpoint at build index {k}");
        let imports = || layout.imports[k].iter().map(|&(j, _)| j).filter(|&j| j >= layout.deps);
        if row.get("artifact").is_none() || !imports().all(|j| held.present[j]) { return Install::Left; }
        if !self.restore(cx, k, m, row, verify, cache_store, defer_kernel) { return Install::Stale; }
        held.present[k] = true;
        held.on_stand_ins[k] = layout.imports[k].iter().any(|&(j, _)| held.on_stand_ins[j]) || row["onStandIns"] == true || row["standIn"] == true
            || row["olean"] == true;
        held.stand_in[k] = row["standIn"] == true || row["olean"] == true;
        if let Some(reference) = &mut cx.reference { reference.drop_module(m, layout.stock[k]); }
        cx.e.reset();
        Install::Installed
    }

    /// Withdraw module `k`'s checkpoint, which is not this build's, and release its claim, so that any lane builds and
    /// publishes it again: the lane that claimed it takes back its claims only when forked again, and other lanes would
    /// wait for it meanwhile.
    fn unpublish(&self, k: usize) {
        fs::remove_dir_all(self.dir.join(k.to_string())).expect("withdraw a stale checkpoint");
        match fs::remove_file(self.dir.join(format!("claim-{k}"))) {
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => panic!("release module {k}'s claim: {e}"),
            _ => {}
        }
    }

    pub(super) fn report_restores(&self) {
        let [n, ingest, kernel, rest] = self.restores.get();
        let [ingest, kernel, rest] = [ingest, kernel, rest].map(|x| x as f64 / 1e9);
        eprintln!("restored {n} modules: ingest {ingest:.3} G, kernel {kernel:.3} G, metadata {rest:.3} G instructions");
    }

    /// Publish module `k`'s status row, which names its artifact when it is built.
    pub(super) fn publish(&self, k: usize, row: &Value) { publish(&self.dir, k, row) }

    pub(super) fn index(&self) -> usize { self.index }
}

/// What [`Stripe::install`] made of a published module.
#[derive(PartialEq)]
pub(super) enum Install {
    Installed,
    /// Not installed: it has no artifact (it failed), or an import of the build is not held; its importers build it again.
    Left,
    /// Its artifact is not the one this build makes of it (its header or manifest is another build's): its checkpoint is
    /// a stale one, left by a build of other inputs.
    Stale,
}

/// The modules of a build a process holds, by build index: whether each is in its environment (ours or its stand-in), and
/// whether its import closure holds a stand-in.
pub(super) struct Held {
    pub(super) present: Vec<bool>,
    pub(super) on_stand_ins: Vec<bool>,
    /// Whether the module is itself a stand-in: of a stock reference's export or converted from stock's `.olean`.
    pub(super) stand_in: Vec<bool>,
}

impl Held {
    pub(super) fn new(n: usize) -> Self { Held { present: vec![false; n], on_stand_ins: vec![false; n], stand_in: vec![false; n] } }
}

/// The lanes' parent, between the processes it forks for the lanes' modules: it installs each published module that a
/// module still unpublished imports, once, so that the processes forked after inherit it, and claims for each process
/// it forks the ready module of highest priority among those whose imports it installed.
/// What the zygote takes modules from the user's cache with: the cache, the key and artifacts of the set the build is
/// over, the plan's Lake settings by module, and whether it takes only leap's own builds (`--no-olean`:
/// [`super::user_cache::leap_built`]).
pub(super) struct CacheInputs<'a> {
    pub(super) cache: &'a super::user_cache::UserCache,
    pub(super) base: crate::artifact::Hash,
    pub(super) set_hashes: &'a [crate::artifact::Hash],
    pub(super) settings: &'a std::collections::HashMap<String, Box<serde_json::value::RawValue>>,
    pub(super) native_keys: &'a std::collections::HashMap<String, String>,
    pub(super) leap_only: bool,
}

pub(super) struct Zygote<'a> {
    cx: &'a mut Cx,
    layout: &'a Layout,
    stripe: Stripe,
    lane: Lane,
    held: &'a mut Held,
    /// The published modules it installed or found it cannot install, which a lane then builds again. A published
    /// module whose imports are all held but whose artifact is another build's is withdrawn instead (unpublished, not
    /// settled), so that one lane builds it again for all; one with an import still unsettled waits for it.
    settled: Vec<bool>,
    /// Its restores, units of the build's trace (`zygote.jsonl` of the lanes' root).
    trace: Option<fs::File>,
    /// The kernel workers it forked.
    kernels: usize,
    /// The lanes' root, where its kernel images are written ([`Zygote::restage_kernel`]), and how many it wrote.
    root: std::path::PathBuf,
    restages: usize,
    /// Restaged flat simp files written by [`Zygote::restage_simp`] and the last file written (unlinked on next restage).
    simp_restages: usize,
    last_simp_file: Option<std::path::PathBuf>,
    /// Restaged flat instance-trie files written by [`Zygote::restage_inst`] and the last file written.
    inst_restages: usize,
    last_inst_file: Option<std::path::PathBuf>,
    installed_count: usize,
    /// The modules whose processes' learned functions it took.
    learned: rustc_hash::FxHashSet<String>,
    /// Process-independent absorbed learned flags per encoded name: bit 0 = seen, bit 1 = computed, bit 2 = had addr.
    persisted_learned: rustc_hash::FxHashMap<Vec<u8>, u8>,
    /// Functions prepared since the last `release_ir_pages` sweep in `absorb_learned`.
    prepared_since_ir_release: usize,
    /// The modules whose processes' parser reports it read.
    parser_reports: rustc_hash::FxHashSet<String>,
    /// The module each lane's process builds, the modules whose processes ended since [`Zygote::absorb`] took what
    /// they learned, and whether it took the whole learned directory yet.
    lane_module: Vec<Option<usize>>,
    ended: Vec<usize>,
    absorbed_directory: bool,
    /// The modules the user's cache lacks, counted, and the lane's changes and that count at the last install.
    uncached_count: usize,
    install_stamp: (u64, usize),
    /// The user's cache, which a plan's build takes modules from ([`Zygote::publish_cached`]), the modules it looked up
    /// there and the cache lacks, and the published modules' artifacts it read from their checkpoints.
    cache: Option<CacheInputs<'a>>,
    uncached: Vec<bool>,
    /// The selected modules the user's cache has no entry of under any key (`UserCache::has_module`): built whatever
    /// their imports' artifacts, so their imports are installed as they publish, not once the module is ready.
    unrecorded: Vec<bool>,
    /// The module keys of the selected modules, for the cache's lookups.
    module_keys: Vec<Option<crate::artifact::Hash>>,
    published: Vec<Option<Option<crate::artifact::Hash>>>,
    /// Live progress stream (`progress.jsonl` in the build's output directory), written as modules publish.
    progress: fs::File,
    reported: Vec<bool>,
    /// Modules whose checkpoint came from outside this run's lanes (pre-existing checkpoint or user cache) and must be verified.
    needs_verify: Vec<bool>,
    /// Modules published from `UserCache` in this run (imported from `cache.store()` via `import_cached_section`).
    cached_from_user: Vec<bool>,
    /// Whether `info` has received installs since the last `prepare_for_fork`.
    info_dirty: bool,
    /// In-flight asynchronous kernel image write (`StartWriteImage` running on a worker thread).
    pending_kernel_restage: Option<PendingKernelRestage>,
    /// In-flight asynchronous `simp-restage` helper child.
    pending_simp_restage: Option<PendingFileRestage>,
    /// In-flight asynchronous `inst-restage` helper child.
    pending_inst_restage: Option<PendingFileRestage>,
    /// Target for publishing the exact `0..dep_end` dependency kernel image once all dependencies publish.
    dep_kernel_cache: Option<DepKernelCache>,
    /// Whether the `0..dep_end` dependency boundary has already been captured (or permanently skipped).
    dep_kernel_boundary_done: bool,
}

pub(super) struct DepKernelCache {
    pub(super) base_hashes: Vec<crate::artifact::Hash>,
    pub(super) cache_source: std::path::PathBuf,
    pub(super) dep_end: usize,
}

struct PendingKernelRestage {
    number: usize,
    worker_pid: u32,
    image: std::path::PathBuf,
    replayed_bytes: u64,
    snapshot_sections: Vec<(u32, crate::artifact::Hash)>,
    snapshot_replayed_len: usize,
    start: (u64, u64),
    dep_cache: Option<(std::path::PathBuf, String)>,
    swap_worker: bool,
}

struct PendingFileRestage {
    number: usize,
    path: std::path::PathBuf,
    flushed: usize,
    pid: libc::pid_t,
    pidfd: std::os::fd::OwnedFd,
    start: (u64, u64),
}

impl Drop for Zygote<'_> {
    fn drop(&mut self) {
        for helper in [self.pending_simp_restage.take(), self.pending_inst_restage.take()].into_iter().flatten() {
            leap_sys::process::kill_and_reap(helper.pid);
            let _ = fs::remove_file(helper.path.with_extension("tmp"));
            let _ = fs::remove_file(&helper.path);
        }
        if let Some(k) = self.pending_kernel_restage.take() {
            let _ = fs::remove_file(k.image.with_extension("tmp"));
            let _ = fs::remove_file(k.image.with_extension("err"));
            let _ = fs::remove_file(&k.image);
        }
    }
}

impl<'a> Zygote<'a> {
    /// Append the structure census of the zygote's state to `path`, after `installs` installs.
    pub(super) fn census(&self, path: &std::path::Path, installs: usize) {
        super::census::append(path, &self.cx.e.m, &self.cx.ps, "zygote", &installs.to_string());
    }

    pub(super) fn new(cx: &'a mut Cx, layout: &'a Layout, selected: &[bool], lanes: &super::recovery::Lanes,
                      held: &'a mut Held, cache: Option<CacheInputs<'a>>, dep_kernel_cache: Option<DepKernelCache>) -> Self {
        let stripe = Stripe::lane(lanes.checkpoints.clone(), 0, lanes.count);
        withdraw_stale(&stripe, cx, layout, selected);
        let (_, lane) = stripe.plan(layout, selected, &held.present);
        let trace = crate::instr::enabled().then(|| fs::File::create(lanes.root.join("zygote.jsonl")).expect("the zygote's trace"));
        let progress = fs::File::options().create(true).write(true).append(true)
            .open(cx.out.join("progress.jsonl")).expect("the build's progress stream");
        let n = layout.names.len();
        let needs_verify: Vec<bool> = (0..n).map(|k| lane.is_published(k)).collect();
        // Register kernel section digests of checkpoints already present on disk before any lane forks.
        let mut preexisting = Vec::new();
        let art_store = stripe.artifacts();
        for k in layout.deps..n {
            if !lane.is_published(k) { continue; }
            if let Some(row) = stripe.load(k, false)
                && let Some(hex) = row["artifact"].as_str()
                && let Ok(hash) = crate::artifact::of_hex(hex)
                && let Ok(art) = Artifact::open(&art_store, &hash)
                && let Ok((_, _, k_hash)) = art.place(Section::Kernel)
            {
                preexisting.push((k as u32, k_hash));
            }
        }
        if !preexisting.is_empty()
            && let Some(kernel) = cx.e.m.kernel.as_mut()
        {
            kernel.allow_preexisting(preexisting).expect("register preexisting checkpoint sections");
        }
        let to_key: Vec<usize> = (layout.deps..n).filter(|&k| cache.is_some() && selected[k]).collect();
        let keys = super::par::map(&to_key, |&k| {
            let c = cache.as_ref().expect("the user's cache");
            let settings = c.settings.get(&layout.names[k]).map_or("", |raw| raw.get());
            let native_key = c.native_keys.get(&layout.names[k]).map(String::as_str);
            let key = super::driver::module_cache_key(layout, &c.base, k, settings, native_key);
            (key, c.cache.has_module(&key))
        });
        let (mut module_keys, mut unrecorded) = (vec![None; n], vec![false; n]);
        for (&k, (key, recorded)) in to_key.iter().zip(keys) {
            module_keys[k] = Some(key);
            unrecorded[k] = !recorded;
        }
        let mut zygote = Zygote { cx, layout, stripe, lane, held, settled: vec![false; n], trace, kernels: 0, root: lanes.root.clone(), restages: 0,
            simp_restages: 0, last_simp_file: None, inst_restages: 0, last_inst_file: None, installed_count: 0,
            learned: Default::default(), persisted_learned: Default::default(), prepared_since_ir_release: 0, cache,
            uncached: vec![false; n], unrecorded, module_keys, published: vec![None; n], parser_reports: Default::default(), lane_module: vec![None; lanes.count],
            ended: Vec::new(), absorbed_directory: false, uncached_count: 0, install_stamp: (u64::MAX, 0), progress, reported: vec![false; n], needs_verify,
            cached_from_user: vec![false; n], info_dirty: true,
            pending_kernel_restage: None, pending_simp_restage: None, pending_inst_restage: None,
            dep_kernel_cache, dep_kernel_boundary_done: false };
        zygote.restage_inst_sync();
        zygote
    }

    /// Close this zygote's file descriptors in a forked lane and leak its inherited heap collections so dropping
    /// them does not touch or CoW-dirty inherited zygote pages.
    pub(super) fn forget_in_lane(mut self) {
        // Close this zygote's file descriptors in the forked lane without running `Drop` (which would kill helpers)
        // and leak its inherited heap collections so dropping them does not CoW-dirty inherited zygote pages.
        let _ = self.trace.take();
        let _ = self.lane.watch.take();
        if let Some(h) = self.pending_simp_restage.take() {
            drop(h.pidfd);
            std::mem::forget(h.path);
        }
        if let Some(h) = self.pending_inst_restage.take() {
            drop(h.pidfd);
            std::mem::forget(h.path);
        }
        if let Some(k) = self.pending_kernel_restage.take() {
            std::mem::forget(k);
        }
        let mut this = std::mem::ManuallyDrop::new(self);
        // Replace `progress` with `/dev/null`? Even simpler: leave `progress` closed via fd? No, ManuallyDrop leaks the
        // struct cleanly; `progress` is append-only and never written by lanes.
        let _ = &mut this;
    }

    /// How many selected modules remain unpublished (still needing elaboration or conversion).
    pub(super) fn remaining_unpublished(&self) -> usize {
        (self.layout.deps..self.layout.names.len())
            .filter(|&k| self.lane.selected[k] && !self.lane.is_published(k))
            .count()
    }

    /// Build shared image entry tables before forking multiple lanes, then release clean dependency
    /// `Section::Ir`, `Section::Entries`, and `Section::Constants` pages so only pages lanes actually touch stay mapped.
    pub(super) fn build_image_caches(&mut self) {
        crate::elab::lean_meta::build_image_caches(&mut self.cx.e);
        crate::elab::lean_meta::assert_initializers_pending(&mut self.cx.e);
        super::startup_files::snapshot_before_release();
        crate::elab::lean_meta::release_image_pages(&mut self.cx.e);
        self.cx.e.m.env.release_mapped_pages();
    }

    /// Append any newly published module status rows to `out/progress.jsonl` so `leap build` streams progress live.
    pub(super) fn emit_progress(&mut self) {
        let mut wrote = false;
        for k in std::mem::take(&mut self.lane.newly_published) {
            if !self.lane.selected[k] || self.reported[k] || !self.lane.is_published(k) { continue; }
            let Some(row) = self.stripe.load(k, false) else { continue };
            self.reported[k] = true;
            std::io::Write::write_all(&mut self.progress, format!("{row}\n").as_bytes()).expect("write progress");
            wrote = true;
        }
        if wrote {
            let _ = std::io::Write::flush(&mut self.progress);
        }
    }

    /// The artifact of published module `j`, from its checkpoint: none for one without (a module that failed).
    fn published_artifact(&mut self, j: usize) -> Option<crate::artifact::Hash> {
        if let Some(hash) = self.published[j] { return hash; }
        let row = self.stripe.load(j, false).expect("a published module's checkpoint");
        let hash = row["artifact"].as_str().map(|hex| crate::artifact::of_hex(hex).expect("an artifact hash"));
        self.published[j] = Some(hash);
        hash
    }

    /// Publish the modules the user's cache has among those ready (unpublished, unclaimed, their imports published), as
    /// a lane that took one from the cache would: its artifact in the store, its messages and its row, keyed by its
    /// imports' published artifacts, none of them installed. Only the modules to build then fork a lane; those the
    /// cache lacks it marks, so that [`Zygote::install`] installs their imports. Whether it published or marked any.
    pub(super) fn publish_cached(&mut self) -> bool {
        if self.cache.is_none() { return false; }
        let mut changed = false;
        // In waves: the modules ready now, their cache entries looked up at once (each a source and the files its
        // elaboration read, hashed), then published, which readies their importers.
        loop {
            let mut ready: Vec<usize> = std::mem::take(&mut self.lane.newly_ready).into_iter()
                .filter(|&k| self.lane.selected[k] && !self.uncached[k] && !self.lane.is_published(k) && !self.lane.is_claimed(k)
                    && self.lane.unpublished_imports[k] == 0)
                .collect();
            ready.sort_unstable();
            ready.dedup();
            if ready.is_empty() { return changed; }
            changed = true;
            let imports: Vec<Vec<(usize, Option<crate::artifact::Hash>)>> = ready.iter()
                .map(|&k| self.lane.imports[k].clone().into_iter().map(|j| (j, self.published_artifact(j))).collect()).collect();
            let (c, layout) = (self.cache.as_ref().expect("the user's cache"), self.layout);
            let module_keys = &self.module_keys;
            let workspace = std::env::current_dir().unwrap_or_default();
            let entries = super::par::map(&ready.iter().zip(&imports).collect::<Vec<_>>(), |&(&k, imports)| {
                let module = module_keys[k].as_ref().expect("a selected module's module key");
                let artifact = |j| imports.iter().find(|&&(i, _)| i == j).and_then(|&(_, hash)| hash);
                super::driver::cache_key(layout, module, c.set_hashes, k, artifact)
                    .and_then(|key| c.cache.lookup_in(&key, &layout.files[k], &workspace, c.leap_only))
                    .filter(|entry| {
                        !(c.native_keys.get(&layout.names[k]).is_some_and(|nk| nk.starts_with("u:"))
                            && layout.oleans[k].is_none()
                            && super::user_cache::stand_in(c.cache, entry))
                    })
            });
            for (k, entry) in ready.into_iter().zip(entries) {
                let Some(entry) = entry else {
                    self.uncached[k] = true;
                    self.uncached_count += 1;
                    continue;
                };
                let m = &self.layout.names[k];
                let c = self.cache.as_ref().expect("the user's cache");
                c.cache.fetch(&entry.artifact, &self.stripe.artifacts());
                if !entry.messages.is_empty() {
                    let file = self.cx.out.join(format!("{m}.messages"));
                    fs::write(&file, &entry.messages).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
                }
                // A plan's build stands nothing in but the conversions of stock's `.olean` files the cache kept.
                self.needs_verify[k] = true;
                self.cached_from_user[k] = true;
                let mut row = serde_json::json!({"module": m, "status": "built", "artifact": crate::artifact::hex(&entry.artifact),
                    "cached": true, "onStandIns": false});
                if super::user_cache::stand_in(c.cache, &entry) { row["olean"] = serde_json::json!(true); }
                self.lane.publish(&self.stripe, k, &row);
            }
        }
    }

    /// Install the modules published since, in build order, that a module still unpublished imports, directly or not.
    /// Once a lane's module is published, its process is about to end and its lane to fork again: install stops after
    /// the module it restored then, and the next pass goes on from there, so that no lane waits for a pass of restores.
    pub(super) fn install(&mut self, leaving_reaped: &mut dyn FnMut() -> bool) -> bool {
        // Nothing turned published, unpublished or missing from the user's cache since the last pass: nothing new to install.
        let stamp = (self.lane.changes, self.uncached_count);
        if stamp == self.install_stamp { return false; }
        self.install_stamp = stamp;
        let remaining = self.remaining_unpublished();
        if remaining == 0 {
            return false;
        }
        let n = self.layout.names.len();
        // Lazily compute the full transitive `needed` bitmap only if a candidate module has no direct unpublished dependent.
        let mut needed_full: Option<Vec<bool>> = None;
        let has_cache = self.cache.is_some();
        let installed_before = self.installed_count;
        let mut installed = false;
        let mut paused = false;
        let mut verify_buf: Option<Vec<u8>> = None;
        for k in self.layout.deps..n {
            if self.settled[k] || !self.lane.is_published(k) { continue; }
            let directly_needed = self.lane.importers[k].iter().any(|&d| {
                self.lane.selected[d] && !self.lane.is_published(d) && (!has_cache || self.uncached[d] || self.unrecorded[d])
            });
            if !directly_needed {
                let needed = needed_full.get_or_insert_with(|| {
                    let mut needed = vec![false; n];
                    for d in (self.layout.deps..n).rev() {
                        let to_build = !self.lane.is_published(d) && (!has_cache || self.uncached[d] || self.unrecorded[d]);
                        if self.lane.selected[d] && (needed[d] || to_build) {
                            for &j in &self.lane.imports[d] { needed[j] = true; }
                        }
                    }
                    needed
                });
                if !needed[k] { continue; }
            }
            // An import still to be built decides whether this module's checkpoint is this build's once it is.
            if self.lane.imports[k].iter().any(|&j| !self.settled[j]) { continue; }
            let row = self.stripe.load(k, false).expect("a published module's checkpoint");
            let start = (crate::instr::count_with_workers(), crate::instr::cycles_with_workers());
            let cache_store = self.cached_from_user[k].then(|| self.cache.as_ref().expect("user cache").cache.store());
            let defer_kernel = self.defer_workspace_kernel() && k >= self.layout.dep_end;
            let verify = if self.needs_verify[k] {
                Verify::WithBuf(verify_buf.get_or_insert_with(|| vec![0u8; crate::artifact::VERIFY_BUF]).as_mut_slice())
            } else {
                Verify::Skip
            };
            let install = self.stripe.install_checked(self.cx, self.layout, k, &row, self.held, verify, cache_store, defer_kernel);
            if install == Install::Stale {
                self.stripe.unpublish(k);
                self.lane.withdraw(k);
                continue;
            }
            if install == Install::Installed {
                let m = &self.layout.names[k];
                // Its parser entries, read once here for the processes forked next.
                let boot = self.cx.parser_boot.as_deref().map(|(ex, env)| (ex, env));
                let mut src = crate::parse::parsers::Src::new(&mut self.cx.e, boot);
                self.cx.ps.compile_module(&mut src, &self.cx.export, m);
                if let Some(trace) = &mut self.trace {
                    let unit = serde_json::json!({"unit": format!("{m}/restore"), "module": m, "stage": "restore",
                        "instructions": crate::instr::count_with_workers() - start.0, "cycles": crate::instr::cycles_with_workers() - start.1,
                        "after": [format!("{m}/write")], "resource": "zygote"});
                    std::io::Write::write_all(trace, format!("{unit}\n").as_bytes()).expect("write the zygote's trace");
                }
                installed = true;
                self.installed_count += 1;
                self.info_dirty = true;
            }
            self.settled[k] = true;
            if install == Install::Installed && (leaving_reaped() || self.a_lane_finished()) {
                // Unfinished: the next pass installs the rest.
                self.install_stamp = (u64::MAX, 0);
                paused = true;
                break;
            }
        }
        // The restored terms stay in the file the lanes map; their pages are the page cache's.
        let mut restaged_heap = self.poll_restages();
        if !paused {
            self.try_capture_dep_boundary();
        }
        if installed {
            self.cx.e.m.st.ex.release_file_pages();
            self.restage_kernel(remaining);
            if remaining > 1 {
                restaged_heap |= self.restage_simp();
                restaged_heap |= self.restage_inst();
            }
        }
        if self.info_dirty {
            self.cx.e.m.info.prepare_for_fork(&self.cx.e.m.st.names);
            self.info_dirty = false;
        }
        if installed && self.installed_count / 64 > installed_before / 64 {
            crate::elab::lean_meta::release_image_pages(&mut self.cx.e);
            self.cx.e.m.st.ex.release_file_pages();
            self.cx.e.m.env.release_mapped_pages();
        }
        if installed && self.installed_count / 200 > installed_before / 200 {
            if !restaged_heap {
                crate::elab::return_freed_memory();
            }
        }
        if installed && std::env::var_os("LEAP_ZYGOTE_MEM_STATS").is_some()
            && self.installed_count / 100 > installed_before / 100
        {
            let anon_kib = fs::read_to_string("/proc/self/status").ok()
                .and_then(|s| s.lines().find_map(|l| l.strip_prefix("RssAnon:")?.split_whitespace().next()?.parse::<u64>().ok()))
                .unwrap_or(0);
            let closures = self.cx.e.m.modules.as_ref().map_or(0, |m| m.closures_len());
            let renamed: usize = self.cx.renamed.values().map(Vec::len).sum();
            let export_entries: usize = self.cx.export.modules.values().map(|m| m.entries.len()).sum();
            eprintln!(
                "[zygote-mem] installed={} RssAnon={} MiB | {} | env_consts={} mapped_mods={} names={} closures={} renamed={} export_mods={}({}) learned={} parsers={}",
                self.installed_count, anon_kib / 1024, self.cx.e.m.info.mem_stats(),
                self.cx.e.m.env.len(), self.cx.e.m.env.mapped_count(), self.cx.e.m.st.names.len(),
                closures, renamed, self.cx.export.modules.len(), export_entries,
                self.learned.len(), self.parser_reports.len(),
            );
        }
        paused
    }

    /// Poll any in-flight asynchronous restages (`kernel`, `simp`, `inst`) and swap completed files into the zygote
    /// without blocking lane dispatch. Returns `true` if `return_freed_memory()` was already called.
    pub(super) fn poll_restages(&mut self) -> bool {
        let mut reclaimed = false;
        if let Some(kernel) = self.cx.e.m.kernel.as_mut() {
            let _ = kernel.drain_ready();
        }
        if let Some(pending) = &self.pending_kernel_restage {
            let current_pid = self.cx.e.m.kernel.as_ref().and_then(|k| k.worker_pid());
            let err_path = pending.image.with_extension("err");
            if current_pid != Some(pending.worker_pid) {
                let pending = self.pending_kernel_restage.take().unwrap();
                let _ = fs::remove_file(&err_path);
                let _ = fs::remove_file(pending.image.with_extension("tmp"));
                let _ = fs::remove_file(&pending.image);
            } else if err_path.exists() {
                let pending = self.pending_kernel_restage.take().unwrap();
                let msg = fs::read_to_string(&err_path).unwrap_or_else(|_| "unknown error".into());
                let _ = fs::remove_file(&err_path);
                let _ = fs::remove_file(pending.image.with_extension("tmp"));
                eprintln!("kernel restage {} skipped: {msg}", pending.number);
            } else if pending.image.exists() {
                let pending = self.pending_kernel_restage.take().unwrap();
                if let Some((ref cache_source, ref cache_key)) = pending.dep_cache {
                    if validate_dep_sections(&pending.snapshot_sections, self.layout.dep_end, &self.cx.artifacts) {
                        if let Err(e) = publish_kernel_image_file(cache_source, cache_key, &pending.image, &pending.snapshot_sections) {
                            eprintln!("dependency kernel image skipped: {e}");
                        }
                    } else {
                        eprintln!("dependency kernel image skipped: boundary snapshot did not match 0..{}", self.layout.dep_end);
                    }
                }
                if pending.swap_worker {
                    let tail: Vec<_> = self.cx.e.m.kernel_replayed[pending.snapshot_replayed_len..].to_vec();
                    let res = self.cx.e.m.kernel.as_mut()
                        .expect("live kernel worker during restage")
                        .restage(&pending.image, pending.snapshot_sections, &tail);
                    match res {
                        Ok(()) => {
                            self.cx.e.m.kernel_replayed = tail;
                            if let Some(trace) = &mut self.trace {
                                let unit = serde_json::json!({"unit": format!("kernel-restage-{}", pending.number), "module": null, "stage": "restore",
                                    "instructions": crate::instr::count_with_workers() - pending.start.0, "cycles": crate::instr::cycles_with_workers() - pending.start.1,
                                    "after": [], "resource": "zygote"});
                                std::io::Write::write_all(trace, format!("{unit}\n").as_bytes()).expect("write the zygote's trace");
                            }
                            eprintln!("kernel restage {}: {} MiB of sections replayed since the last image", pending.number, pending.replayed_bytes >> 20);
                        }
                        Err(e) => eprintln!("kernel restage {} skipped: {e}", pending.number),
                    }
                } else {
                    let _ = fs::remove_file(&pending.image);
                }
            }
        }
        if let Some(pending) = &self.pending_simp_restage
            && let Ok(Some(status)) = leap_sys::process::try_wait(pending.pid)
        {
            let pending = self.pending_simp_restage.take().unwrap();
            if libc::WIFEXITED(status) && libc::WEXITSTATUS(status) == 0 && pending.path.exists() {
                self.cx.e.m.info.finish_async_restage_simp(&pending.path);
                crate::elab::return_freed_memory();
                reclaimed = true;
                if let Some(old) = self.last_simp_file.replace(pending.path) {
                    let _ = fs::remove_file(old);
                }
                if let Some(trace) = &mut self.trace {
                    let unit = serde_json::json!({"unit": format!("simp-restage-{}", pending.number), "module": null, "stage": "restore",
                        "instructions": crate::instr::count_with_workers() - pending.start.0, "cycles": crate::instr::cycles_with_workers() - pending.start.1,
                        "after": [], "resource": "zygote"});
                    std::io::Write::write_all(trace, format!("{unit}\n").as_bytes()).expect("write the zygote's trace");
                }
                eprintln!("simp restage {}: flushed {} added simp theorems to flat file", pending.number, pending.flushed);
            } else {
                self.cx.e.m.info.abort_async_restage_simp();
                let _ = fs::remove_file(pending.path.with_extension("tmp"));
                let _ = fs::remove_file(&pending.path);
                eprintln!("simp restage {} skipped: helper exited with status {status:#x}", pending.number);
            }
        }
        if let Some(pending) = &self.pending_inst_restage
            && let Ok(Some(status)) = leap_sys::process::try_wait(pending.pid)
        {
            let pending = self.pending_inst_restage.take().unwrap();
            if libc::WIFEXITED(status) && libc::WEXITSTATUS(status) == 0 && pending.path.exists() {
                self.cx.e.m.info.finish_async_restage_inst(&pending.path);
                self.cx.e.m.initialize_instance_view();
                self.cx.e.reset();
                crate::elab::return_freed_memory();
                reclaimed = true;
                if let Some(old) = self.last_inst_file.replace(pending.path) {
                    let _ = fs::remove_file(old);
                }
                if let Some(trace) = &mut self.trace {
                    let unit = serde_json::json!({"unit": format!("inst-restage-{}", pending.number), "module": null, "stage": "restore",
                        "instructions": crate::instr::count_with_workers() - pending.start.0, "cycles": crate::instr::cycles_with_workers() - pending.start.1,
                        "after": [], "resource": "zygote"});
                    std::io::Write::write_all(trace, format!("{unit}\n").as_bytes()).expect("write the zygote's trace");
                }
                eprintln!("inst restage {}: flushed {} overlay instance-trie nodes to flat file", pending.number, pending.flushed);
            } else {
                self.cx.e.m.info.abort_async_restage_inst();
                let _ = fs::remove_file(pending.path.with_extension("tmp"));
                let _ = fs::remove_file(&pending.path);
                eprintln!("inst restage {} skipped: helper exited with status {status:#x}", pending.number);
            }
        }
        self.try_capture_dep_boundary();
        reclaimed
    }

    /// File descriptors of running async restage helper children, so the supervisor's `poll()` wakes when one exits.
    pub(super) fn restage_pidfds(&self) -> [Option<std::os::fd::RawFd>; 2] {
        use std::os::fd::AsRawFd;
        [
            self.pending_simp_restage.as_ref().map(|h| h.pidfd.as_raw_fd()),
            self.pending_inst_restage.as_ref().map(|h| h.pidfd.as_raw_fd()),
        ]
    }

    /// Synchronous initial `inst_trie` restage before the first lane fork.
    fn restage_inst_sync(&mut self) -> bool {
        let added = self.cx.e.m.info.added_inst_trie_nodes();
        if added < inst_restage_threshold() { return false; }
        self.inst_restages += 1;
        let path = self.root.join(format!("inst-{}.bin", self.inst_restages));
        let start = (crate::instr::count_with_workers(), crate::instr::cycles_with_workers());
        match self.cx.e.m.info.restage_inst(&path) {
            Ok(flushed) => {
                self.cx.e.m.initialize_instance_view();
                self.cx.e.reset();
                crate::elab::return_freed_memory();
                if let Some(old) = self.last_inst_file.replace(path) {
                    let _ = fs::remove_file(old);
                }
                if let Some(trace) = &mut self.trace {
                    let unit = serde_json::json!({"unit": format!("inst-restage-{}", self.inst_restages), "module": null, "stage": "restore",
                        "instructions": crate::instr::count_with_workers() - start.0, "cycles": crate::instr::cycles_with_workers() - start.1,
                        "after": [], "resource": "zygote"});
                    std::io::Write::write_all(trace, format!("{unit}\n").as_bytes()).expect("write the zygote's trace");
                }
                eprintln!("inst restage {}: flushed {} overlay instance-trie nodes to flat file", self.inst_restages, flushed);
                true
            }
            Err(e) => { eprintln!("inst restage {} skipped: {e}", self.inst_restages); false }
        }
    }

    /// Whether any asynchronous restage (`kernel`, `simp`, or `inst`) is already running.
    /// Keeping at most one restage in flight bounds temporary anon + file memory spikes during peak lane concurrency.
    fn any_restage_in_flight(&self) -> bool {
        self.pending_kernel_restage.is_some()
            || self.pending_simp_restage.is_some()
            || self.pending_inst_restage.is_some()
    }

    /// Start an asynchronous helper child to merge `simp_sets` + `simp_data` into `simp-N.bin` off the dispatch path.
    fn restage_simp(&mut self) -> bool {
        if self.any_restage_in_flight() { return false; }
        let added = self.cx.e.m.info.added_simp_thms();
        if added < simp_restage_threshold() { return false; }
        self.simp_restages += 1;
        let number = self.simp_restages;
        let path = self.root.join(format!("simp-{number}.bin"));
        let start = (crate::instr::count_with_workers(), crate::instr::cycles_with_workers());
        self.cx.e.m.info.begin_async_restage_simp();
        match leap_sys::process::fork_child_pidfd("simp-restage") {
            Ok(None) => {
                crate::kernel::worker::allocator_after_fork();
                crate::build::recovery::yield_to_zygote();
                let code = match self.cx.e.m.info.write_restage_simp(&path) {
                    Ok(_) => 0,
                    Err(e) => { eprintln!("simp restage {number} helper failed: {e}"); 1 }
                };
                leap_sys::process::exit_now(code);
            }
            Ok(Some((pid, pidfd))) => {
                self.pending_simp_restage = Some(PendingFileRestage { number, path, flushed: added, pid, pidfd, start });
                false
            }
            Err(e) => {
                self.cx.e.m.info.abort_async_restage_simp();
                eprintln!("simp restage {number} skipped: fork helper: {e}");
                false
            }
        }
    }

    /// Start an asynchronous helper child to merge `inst_trie` into `inst-N.bin` off the dispatch path.
    fn restage_inst(&mut self) -> bool {
        if self.any_restage_in_flight() { return false; }
        let added = self.cx.e.m.info.added_inst_trie_nodes();
        if added < inst_restage_threshold() { return false; }
        self.inst_restages += 1;
        let number = self.inst_restages;
        let path = self.root.join(format!("inst-{number}.bin"));
        let start = (crate::instr::count_with_workers(), crate::instr::cycles_with_workers());
        self.cx.e.m.info.begin_async_restage_inst();
        match leap_sys::process::fork_child_pidfd("inst-restage") {
            Ok(None) => {
                crate::kernel::worker::allocator_after_fork();
                crate::build::recovery::yield_to_zygote();
                let code = match self.cx.e.m.info.write_restage_inst(&path) {
                    Ok(_) => 0,
                    Err(e) => { eprintln!("inst restage {number} helper failed: {e}"); 1 }
                };
                leap_sys::process::exit_now(code);
            }
            Ok(Some((pid, pidfd))) => {
                self.pending_inst_restage = Some(PendingFileRestage { number, path, flushed: added, pid, pidfd, start });
                false
            }
            Err(e) => {
                self.cx.e.m.info.abort_async_restage_inst();
                eprintln!("inst restage {number} skipped: fork helper: {e}");
                false
            }
        }
    }

    /// Kick off an asynchronous kernel image write inside the base kernel worker once `replayed >= threshold`
    /// and no earlier retired kernel worker is still alive (keeping peak kernel memory bounded).
    fn restage_kernel(&mut self, remaining: usize) {
        if self.any_restage_in_flight() { return; }
        if self.defer_workspace_kernel() && self.all_deps_published() { return; }
        let Some(threshold) = restage_threshold(remaining) else { return };
        let Some(kernel) = self.cx.e.m.kernel.as_mut() else { return };
        if kernel.has_retired_alive() { return; }
        let replayed = kernel.replayed_since_image();
        if replayed < threshold { return; }
        self.restages += 1;
        let number = self.restages;
        let image = self.root.join(format!("kernel-{number}.image"));
        let start = (crate::instr::count_with_workers(), crate::instr::cycles_with_workers());
        let Some(worker_pid) = kernel.worker_pid() else { return };
        let snapshot_replayed_len = self.cx.e.m.kernel_replayed.len();
        match kernel.start_restage(&image) {
            Ok(snapshot_sections) => {
                self.pending_kernel_restage = Some(PendingKernelRestage {
                    number,
                    worker_pid,
                    image,
                    replayed_bytes: replayed,
                    snapshot_sections,
                    snapshot_replayed_len,
                    start,
                    dep_cache: None,
                    swap_worker: true,
                });
            }
            Err(e) => eprintln!("kernel restage {number} skipped: {e}"),
        }
    }

    /// Read the parser declarations the processes that finished since read ([`save_parser_report`]), so that the
    /// processes forked next inherit them instead of each reading them again.
    fn absorb_parser_reports(&mut self, files: &[PathBuf]) {
        let mut read = 0;
        for path in files {
            let Some(m) = path.file_stem().and_then(|s| s.to_str()).filter(|_| path.extension().is_some_and(|x| x == "parsers")) else { continue };
            if !self.parser_reports.insert(m.to_string()) { continue; }
            let report = fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            let boot = self.cx.parser_boot.as_deref().map(|(ex, env)| (ex, env));
            let mut src = crate::parse::parsers::Src::new(&mut self.cx.e, boot);
            read += self.cx.ps.read_reported(&mut src, &report);
        }
        if read > 0 { eprintln!("[learned] {read} parser declarations read"); }
    }

    /// Take what the processes that finished since learned about the runtime's functions, so that the processes forked
    /// next inherit their declarations and prepared code instead of each resolving and preparing them again.
    fn absorb_learned(&mut self, files: &[PathBuf]) {
        let mut modules = Vec::new();
        let (mut learned, mut slots) = (Vec::new(), Vec::new());
        for path in files {
            let Some(m) = path.file_stem().and_then(|s| s.to_str()).filter(|_| path.extension().is_some_and(|x| x == "bin")) else { continue };
            if self.learned.contains(m) { continue; }
            let bytes = fs::read(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            let (rows, resolved): crate::elab::lean_meta::Learned = bincode::deserialize(&bytes).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            learned.extend(rows);
            slots.extend(resolved);
            self.learned.insert(m.to_string());
            modules.push(m.to_string());
        }
        if modules.is_empty() { return; }
        let start = (crate::instr::count_with_workers(), crate::instr::cycles_with_workers());
        let mut fresh_learned = Vec::new();
        for (name, addr, computed) in learned {
            let need = 1u8 | if computed { 2 } else { 0 } | if addr != 0 { 4 } else { 0 };
            let eff_computed = if let Some(flags) = self.persisted_learned.get_mut(name.as_slice()) {
                if (*flags & need) == need {
                    continue;
                }
                *flags |= need;
                (*flags & 2) != 0
            } else {
                self.persisted_learned.insert(name.clone(), need);
                computed
            };
            fresh_learned.push((name, addr, eff_computed));
        }
        let (added, prepared, resolved) = crate::elab::lean_meta::absorb_learned(&mut self.cx.e, &fresh_learned, &slots);
        self.prepared_since_ir_release += prepared;
        if self.prepared_since_ir_release >= 64 {
            self.prepared_since_ir_release = 0;
            crate::elab::lean_meta::release_ir_pages(&mut self.cx.e);
        }
        if added > 0 || prepared > 0 || resolved > 0 {
            if let Some(trace) = &mut self.trace {
                let unit = serde_json::json!({"unit": format!("learned-{}", self.learned.len()), "module": null, "stage": "restore",
                    "instructions": crate::instr::count_with_workers() - start.0, "cycles": crate::instr::cycles_with_workers() - start.1,
                    "after": modules.iter().map(|m| format!("{m}/write")).collect::<Vec<_>>(), "resource": "zygote"});
                std::io::Write::write_all(trace, format!("{unit}\n").as_bytes()).expect("write the zygote's trace");
            }
            eprintln!("[learned] {} modules' processes: {added} declarations, {prepared} functions prepared, {resolved} slots resolved", modules.len());
        }
    }

    fn defer_workspace_kernel(&self) -> bool {
        self.dep_kernel_cache.is_some() && !self.dep_kernel_boundary_done
    }

    fn all_deps_published(&self) -> bool {
        let Some(cfg) = &self.dep_kernel_cache else { return false };
        (self.layout.deps..cfg.dep_end).all(|k| self.lane.is_published(k))
    }

    fn flush_deferred_workspace_kernel(&mut self) {
        let deferred = std::mem::take(&mut self.cx.e.m.kernel_deferred);
        for (native, at, from_cache) in deferred {
            if let Some(res) = self.cx.e.m.with_live_kernel(|kernel| {
                if from_cache {
                    kernel.import_cached_section_async(native.clone(), at.clone())
                } else {
                    kernel.import_section_async(native.clone(), at.clone())
                }
            }) {
                res.unwrap_or_else(|e| panic!("{}: installing deferred kernel section: {e}", native.name));
                self.cx.e.m.kernel_replayed.push((native, at, from_cache));
            }
        }
    }

    /// Install any dependency modules in `layout.deps..dep_end` not yet present in the zygote's kernel worker
    /// (verified against the build's headers/manifests when `needs_verify` is set), keeping the zygote kernel
    /// purely within `0..dep_end`.
    fn install_missing_dep_sections(
        &mut self,
        dep_end: usize,
        dep_hashes: &[crate::artifact::Hash],
        async_import: bool,
    ) -> Result<(), String> {
        let installed: rustc_hash::FxHashSet<u32> = self.cx.e.m.kernel.as_ref()
            .expect("zygote kernel").installed_sections().iter().map(|&(k, _)| k).collect();
        if installed.iter().any(|&idx| (idx as usize) >= dep_end) {
            return Err("workspace kernel section already installed before dependency boundary".into());
        }
        #[derive(serde::Deserialize)]
        struct LeafModuleMeta {
            #[serde(default)]
            partial_axioms: Vec<serde_json::Value>,
            #[serde(default)]
            visibility: serde_json::Value,
        }
        let store = self.stripe.artifacts();
        let mut verify_buf: Option<Vec<u8>> = None;
        for k in self.layout.deps..dep_end {
            if installed.contains(&(k as u32)) { continue; }
            let m = &self.layout.names[k];
            let hash = &dep_hashes[k - self.layout.deps];
            let from_cache = self.cached_from_user[k] && self.cache.is_some();
            let art_store = if from_cache {
                self.cache.as_ref().unwrap().cache.store().to_path_buf()
            } else {
                store.clone()
            };
            let artifact = Artifact::open(&art_store, hash).map_err(|e| format!("{m}: {e}"))?;
            if self.needs_verify[k] && !self.settled[k] {
                let buf = verify_buf.get_or_insert_with(|| vec![0u8; crate::artifact::VERIFY_BUF]);
                artifact.verify_with_buf(buf).map_err(|e| format!("{m}: {e}"))?;
                if artifact.header != self.cx.artifacts.header(k, artifact.header.origin) {
                    return Err(format!("{m}: stale artifact header"));
                }
                let manifest = artifact.manifest().map_err(|e| format!("{m}: {e}"))?;
                if manifest != self.cx.artifacts.manifest(k) {
                    return Err(format!("{m}: stale artifact manifest"));
                }
            }
            let mod_sec = artifact.section(Section::Module).map_err(|e| format!("{m}: {e}"))?;
            let meta: LeafModuleMeta = crate::json::from_slice_deep(mod_sec).map_err(|e| format!("{m}: {e}"))?;
            if meta.visibility["unknown"].as_array().is_some_and(|names| !names.is_empty()) {
                return Err(format!("{m}: unknown visibility entries"));
            }
            if self.cx.artifacts.artifact(k).is_none() {
                self.cx.artifacts.set(k, *hash, artifact.header.origin);
            }
            if self.cx.artifacts.kernel_hash(k).is_none() {
                let prev_pa = self.cx.artifacts.partial_axioms().len();
                self.cx.artifacts.record_partial_axioms_json(k, &mut self.cx.e.m.st.names, &meta.partial_axioms);
                if self.cx.e.m.root_kernels.sources.partial_axioms.len() == prev_pa {
                    self.cx.e.m.root_kernels.sources.partial_axioms
                        .extend_from_slice(&self.cx.artifacts.partial_axioms()[prev_pa..]);
                } else {
                    self.cx.e.m.root_kernels.sources.partial_axioms = self.cx.artifacts.partial_axioms().to_vec();
                }
            }
            let (offset, len, kernel_hash) = artifact.place(Section::Kernel).map_err(|e| format!("{m}: {e}"))?;
            let at = crate::kernel::worker::SectionAt {
                path: artifact.path.clone(), offset: offset as u64, len: len as u64, hash: kernel_hash,
            };
            let modules = self.cx.e.m.modules.as_ref().expect("the build's modules");
            let native = self.cx.artifacts.native(k, modules);
            self.cx.e.m.with_live_kernel(|kernel| {
                match (async_import, from_cache) {
                    (true, true) => kernel.import_cached_section_async(native.clone(), at.clone()),
                    (true, false) => kernel.import_section_async(native.clone(), at.clone()),
                    (false, true) => kernel.import_cached_section(native.clone(), at.clone()),
                    (false, false) => kernel.import_section(native.clone(), at.clone()),
                }
            })
                .expect("zygote kernel")
                .map_err(|e| format!("{m}: {e}"))?;
            self.cx.e.m.kernel_replayed.push((native.clone(), at.clone(), from_cache));
            self.cx.e.m.root_kernels.sources.imported.push((crate::kernel::worker::NativeModule { partial_axioms: Vec::new(), ..native }, at));
            if !self.settled[k] {
                self.cx.e.m.kernel_preinstalled.insert(k as u32);
            }
            self.cx.artifacts.set_kernel(k, kernel_hash);
        }
        Ok(())
    }

    /// Once every dependency in `layout.deps..dep_end` is published while workspace targets remain,
    /// asynchronously restage the exact `0..dep_end` dependency kernel image for cache publication
    /// and flush any deferred workspace sections into the zygote kernel immediately after the snapshot point.
    fn try_capture_dep_boundary(&mut self) {
        if self.dep_kernel_boundary_done || self.dep_kernel_cache.is_none() || self.cx.e.m.kernel.is_none() {
            return;
        }
        // Pure dependency builds (nothing left to build once deps finish) use the synchronous shutdown path.
        if self.remaining_unpublished() == 0 {
            return;
        }
        if self.any_restage_in_flight() {
            return;
        }
        if self.cx.e.m.kernel.as_mut().is_some_and(|k| k.has_retired_alive()) {
            return;
        }
        let dep_end = self.dep_kernel_cache.as_ref().unwrap().dep_end;
        if !(self.layout.deps..dep_end).all(|k| self.lane.is_published(k)) {
            return;
        }
        let mut dep_hashes = Vec::with_capacity(dep_end - self.layout.deps);
        for k in self.layout.deps..dep_end {
            let Some(hash) = self.published_artifact(k) else {
                self.dep_kernel_boundary_done = true;
                self.flush_deferred_workspace_kernel();
                return;
            };
            dep_hashes.push(hash);
        }
        let (cache_source, cache_key) = {
            let cfg = self.dep_kernel_cache.as_ref().unwrap();
            let set_key = super::deps::DependencySet::key_of(cfg.base_hashes.iter().chain(dep_hashes.iter()));
            let abi = leap_kernel::snapshot::path(Path::new("")).to_string_lossy().trim_start_matches(".kernelbase-").to_string();
            (cfg.cache_source.clone(), format!("{}-image-{abi}", crate::artifact::hex(&set_key)))
        };
        if super::cache::snapshot_complete(&super::cache::cache_root(&cache_source).join(&cache_key), &cache_key) {
            self.dep_kernel_boundary_done = true;
            self.flush_deferred_workspace_kernel();
            return;
        }
        if let Err(e) = self.install_missing_dep_sections(dep_end, &dep_hashes, true) {
            eprintln!("dependency kernel image boundary skipped: {e}");
            self.dep_kernel_boundary_done = true;
            self.flush_deferred_workspace_kernel();
            return;
        }
        let valid = self.cx.e.m.kernel.as_ref()
            .is_some_and(|k| validate_dep_sections(k.installed_sections(), dep_end, &self.cx.artifacts));
        if !valid {
            eprintln!("dependency kernel image boundary skipped: installed sections do not match 0..{dep_end}");
            self.dep_kernel_boundary_done = true;
            self.flush_deferred_workspace_kernel();
            return;
        }
        let replayed = self.cx.e.m.kernel.as_ref().unwrap().replayed_since_image();
        let Some(worker_pid) = self.cx.e.m.kernel.as_ref().and_then(|k| k.worker_pid()) else {
            self.dep_kernel_boundary_done = true;
            self.flush_deferred_workspace_kernel();
            return;
        };
        self.restages += 1;
        let number = self.restages;
        let image = self.root.join(format!("kernel-{number}.image"));
        let start = (crate::instr::count_with_workers(), crate::instr::cycles_with_workers());
        let swap_worker = restage_threshold(self.remaining_unpublished()).is_some_and(|t| replayed >= t);
        let snapshot_replayed_len = self.cx.e.m.kernel_replayed.len();
        match self.cx.e.m.kernel.as_mut().unwrap().start_restage(&image) {
            Ok(snapshot_sections) => {
                self.pending_kernel_restage = Some(PendingKernelRestage {
                    number,
                    worker_pid,
                    image,
                    replayed_bytes: replayed,
                    snapshot_sections,
                    snapshot_replayed_len,
                    start,
                    dep_cache: Some((cache_source, cache_key)),
                    swap_worker,
                });
            }
            Err(e) => eprintln!("dependency kernel image boundary restage skipped: {e}"),
        }
        self.dep_kernel_boundary_done = true;
        self.flush_deferred_workspace_kernel();
    }

    /// Wait for an in-flight dependency-boundary `StartWriteImage` at build shutdown and publish it directly
    /// without spawning a replacement kernel worker.
    fn finish_pending_dep_kernel_restage(&mut self) -> bool {
        if !self.pending_kernel_restage.as_ref().is_some_and(|p| p.dep_cache.is_some()) {
            return false;
        }
        while let Some(pending) = &self.pending_kernel_restage {
            let err_path = pending.image.with_extension("err");
            let alive = self.cx.e.m.kernel.as_mut()
                .is_some_and(|k| k.worker_pid() == Some(pending.worker_pid) && k.alive());
            if pending.image.exists() || err_path.exists() || !alive {
                break;
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        let pending = self.pending_kernel_restage.take().unwrap();
        let err_path = pending.image.with_extension("err");
        if pending.image.exists() {
            if let Some((ref cache_source, ref cache_key)) = pending.dep_cache {
                if validate_dep_sections(&pending.snapshot_sections, self.layout.dep_end, &self.cx.artifacts) {
                    if let Err(e) = publish_kernel_image_file(cache_source, cache_key, &pending.image, &pending.snapshot_sections) {
                        eprintln!("dependency kernel image skipped: {e}");
                    }
                }
            }
            let _ = fs::remove_file(&pending.image);
        } else if err_path.exists() {
            let msg = fs::read_to_string(&err_path).unwrap_or_else(|_| "unknown error".into());
            eprintln!("dependency kernel image skipped: {msg}");
            let _ = fs::remove_file(&err_path);
        }
        let _ = fs::remove_file(pending.image.with_extension("tmp"));
        true
    }

    /// When this build completed a contiguous canonical-order dependency set (`layout.deps..dep_end`),
    /// finish any in-flight boundary capture or synchronously publish its `kernel.image` + `sections.bin`
    /// under the resulting dependency set's cache key so subsequent builds map it directly.
    pub(super) fn save_dependency_kernel_image(&mut self, set: &super::deps::DependencySet, cache_source: &Path, dep_end: usize) {
        if self.finish_pending_dep_kernel_restage() || self.dep_kernel_boundary_done {
            return;
        }
        if dep_end <= self.layout.deps || self.cx.e.m.kernel.is_none() { return; }
        if !(self.layout.deps..dep_end).all(|k| self.lane.selected[k]) {
            return;
        }
        let mut dep_hashes = Vec::with_capacity(dep_end - self.layout.deps);
        for k in self.layout.deps..dep_end {
            if !self.lane.is_published(k) { return; }
            let Some(hash) = self.published_artifact(k) else { return };
            dep_hashes.push(hash);
        }
        let set_key = super::deps::DependencySet::key_of(
            set.modules[..self.layout.deps].iter().map(|m| &m.hash).chain(dep_hashes.iter()),
        );
        let abi = leap_kernel::snapshot::path(Path::new("")).to_string_lossy().trim_start_matches(".kernelbase-").to_string();
        let key = format!("{}-image-{abi}", crate::artifact::hex(&set_key));
        if super::cache::snapshot_complete(&super::cache::cache_root(cache_source).join(&key), &key) {
            return;
        }
        if let Err(e) = self.install_missing_dep_sections(dep_end, &dep_hashes, false) {
            eprintln!("dependency kernel image skipped: {e}");
            return;
        }
        if !validate_dep_sections(self.cx.e.m.kernel.as_ref().unwrap().installed_sections(), dep_end, &self.cx.artifacts) {
            eprintln!("dependency kernel image skipped: installed sections do not match 0..{dep_end}");
            return;
        }
        let mut lease = super::cache::Lease::acquire(cache_source, &key);
        let mut failed: Option<String> = None;
        let res = lease.prepare_snapshot(|staging| {
            let kernel = self.cx.e.m.kernel.as_mut().expect("zygote kernel");
            let section_bytes = super::driver::encode_kernel_sections_pairs(kernel.installed_sections());
            if let Err(e) = kernel.write_image(&staging.join("kernel.image")) {
                failed = Some(e);
                return;
            }
            if let Err(e) = fs::write(staging.join(super::driver::KERNEL_SECTIONS_FILE), &section_bytes) {
                failed = Some(e.to_string());
            }
        });
        if let Some(err) = failed {
            let _ = fs::remove_dir_all(&lease.path);
            eprintln!("dependency kernel image skipped: {err}");
            return;
        }
        if let Err(e) = res {
            eprintln!("dependency kernel image skipped: {e}");
            return;
        }
        lease.published();
    }

    /// Persist the union of functions learned by this build's lanes for `set_key` so `lsp-template`
    /// over the same dependency set pre-resolves them before its first fork.
    pub(super) fn save_persisted_learned(&self, set_key: &str) {
        if self.persisted_learned.is_empty() { return; }
        let rows: Vec<(Vec<u8>, bool)> = self.persisted_learned.iter().map(|(n, &f)| (n.clone(), (f & 2) != 0)).collect();
        crate::elab::lean_meta::merge_persisted_learned(set_key, &rows);
    }

    /// Take what the processes that ended learned (their functions and parser reports), so that the processes forked
    /// next inherit it instead of each resolving it again: the whole learned directory the first time, then the files
    /// of the modules whose processes ended since ([`Zygote::lane_ended`]). The lanes' shared state is then ready for
    /// the next fork.
    pub(super) fn absorb(&mut self) {
        if !self.absorbed_directory || !self.ended.is_empty() {
            let dir = self.stripe.learned_dir();
            let files: Vec<PathBuf> = if self.absorbed_directory {
                std::mem::take(&mut self.ended).into_iter()
                    .flat_map(|k| ["bin", "parsers"].map(|x| dir.join(format!("{}.{x}", self.layout.names[k]))))
                    .filter(|p| p.is_file()).collect()
            } else {
                self.absorbed_directory = true;
                self.ended.clear();
                fs::read_dir(&dir).map_or_else(|_| Vec::new(), |files| files.map(|f| f.expect("a learned file").path()).collect())
            };
            if !files.is_empty() && self.remaining_unpublished() > 1 {
                self.absorb_learned(&files);
                self.absorb_parser_reports(&files);
            }
        }
        if self.info_dirty {
            self.cx.e.m.info.prepare_for_fork(&self.cx.e.m.st.names);
            self.info_dirty = false;
        }
    }

    /// Lane `lane`'s process ended: what it learned about its module, [`Zygote::absorb`] takes.
    pub(super) fn lane_ended(&mut self, lane: usize) {
        if let Some(k) = self.lane_module[lane] { self.ended.push(k); }
    }

    /// Lane `lane` builds no module now: it is free for the next claim.
    pub(super) fn lane_free(&mut self, lane: usize) {
        self.lane_module[lane] = None;
    }

    /// The module lane `lane` was claimed for, which its process builds.
    pub(super) fn module_of(&self, lane: usize) -> usize {
        self.lane_module[lane].expect("a lane's module")
    }

    /// Whether a lane's process published its module since: it is about to end.
    fn a_lane_finished(&mut self) -> bool {
        self.lane.drain(&self.stripe);
        self.lane_module.iter().flatten().any(|&k| self.lane.is_published(k))
    }

    /// Claim for lane `lane` the ready module of highest priority whose imports are settled: false when there is none.
    pub(super) fn claim(&mut self, lane: usize) -> bool {
        let prefer_dep_end = if self.defer_workspace_kernel()
            && self.lane_module.iter().flatten().any(|&k| k >= self.layout.dep_end)
        {
            self.layout.dep_end
        } else {
            0
        };
        loop {
            let settled = &self.settled;
            let Some(k) = self.lane.best(&self.stripe, |j| settled[j], prefer_dep_end).0 else { return false };
            // Claimed either way: by `lane`, or by another lane first.
            self.lane.claimed[k] = true;
            if self.stripe.claim_for(k, lane) {
                self.lane_module[lane] = Some(k);
                return true;
            }
        }
    }

    /// Wait for an in-flight kernel restage when `LEAP_KERNEL_RESTAGE_BYTES` explicitly requests restaging so tests
    /// that lower the threshold fork importers from the restaged worker.
    fn wait_pending_kernel_restage(&mut self) {
        while let Some(pending) = &self.pending_kernel_restage {
            let err_path = pending.image.with_extension("err");
            let alive = self.cx.e.m.kernel.as_mut()
                .is_some_and(|k| k.worker_pid() == Some(pending.worker_pid) && k.alive());
            if pending.image.exists() || err_path.exists() || !alive {
                break;
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        self.poll_restages();
    }

    /// Open a session of the zygote's kernel, which holds the dependencies and the modules it installed, for lane
    /// `lane`'s next process: the abstract socket the session listens on and its endpoint; none when the build has no
    /// kernel.
    pub(super) fn fork_kernel(&mut self, lane: usize) -> Option<(String, crate::kernel::worker::EndpointId)> {
        if self.pending_kernel_restage.is_some() && std::env::var_os("LEAP_KERNEL_RESTAGE_BYTES").is_some() {
            self.wait_pending_kernel_restage();
        }
        self.cx.e.m.kernel_lane_extra.clear();
        self.kernels += 1;
        let name = format!("leap-kernel-{}-{lane}-{}", std::process::id(), self.kernels);
        let (session, frozen_count) = self.cx.e.m.with_live_kernel(|kernel| kernel.fork_async(&name))?
            .unwrap_or_else(|e| panic!("open a kernel session for lane {lane}: {e}"));
        let tail = &self.cx.e.m.kernel_replayed[frozen_count.min(self.cx.e.m.kernel_replayed.len())..];
        let deferred = &self.cx.e.m.kernel_deferred;
        if (!tail.is_empty() || !deferred.is_empty())
            && let Some(module_k) = self.lane_module[lane]
        {
            // `kernel_replayed[..frozen_count]` is downward-closed under imports (all `< dep_end` while `deferred`
            // is non-empty), so every transitive import of `module_k` outside the forked kernel lies in `tail ∪ deferred`
            // and is reachable from `module_k` within `tail ∪ deferred` alone. Iterating `tail` before `deferred`
            // preserves topological import order.
            let extra_set: rustc_hash::FxHashSet<usize> = tail.iter().chain(deferred.iter())
                .map(|(n, _, _)| n.index as usize)
                .collect();
            let mut needed = rustc_hash::FxHashSet::default();
            let mut stack: Vec<usize> = self.lane.imports[module_k].iter().copied().filter(|j| extra_set.contains(j)).collect();
            while let Some(j) = stack.pop() {
                if needed.insert(j as u32) {
                    for &dep in &self.lane.imports[j] {
                        if extra_set.contains(&dep) && !needed.contains(&(dep as u32)) {
                            stack.push(dep);
                        }
                    }
                }
            }
            if !needed.is_empty() {
                for (native, at, from_cache) in tail.iter().chain(deferred.iter()) {
                    if needed.contains(&native.index) {
                        self.cx.e.m.kernel_lane_extra.push((native.clone(), at.clone(), *from_cache));
                    }
                }
            }
        }
        Some((name, session))
    }

    pub(super) fn clear_kernel_lane_extra(&mut self) {
        self.cx.e.m.kernel_lane_extra.clear();
    }

    /// Whether every module of the build is published.
    pub(super) fn done(&mut self) -> bool {
        (self.layout.deps..self.layout.names.len()).all(|k| !self.lane.selected[k] || self.lane.is_published(k))
    }

    /// The checkpoint directory's watch, readable when a lane claims or publishes a module; [`Zygote::drain`] discards its events.
    pub(super) fn watch(&self) -> std::os::fd::RawFd { std::os::fd::AsRawFd::as_raw_fd(&self.lane.watch.as_ref().expect("zygote watch").0) }

    pub(super) fn drain(&mut self) { self.lane.drain(&self.stripe) }
    pub(super) fn report_restores(&self) { self.stripe.report_restores(); }
}

/// Withdraw the checkpoints of the store that are not this build's, before any lane starts, so that the lanes build those
/// modules again, each once, and the build reports no result of other inputs: a checkpoint whose artifact is missing, or
/// whose header or manifest is not the one this build makes of the module given the artifacts of its imports' checkpoints,
/// or that imports a module withdrawn. A checkpoint without an artifact (a module that failed) stays; so does one whose
/// closure holds one, which nothing here can judge.
fn withdraw_stale(stripe: &Stripe, cx: &Cx, layout: &Layout, selected: &[bool]) {
    withdraw_stale_with(stripe, &cx.artifacts, layout, selected);
}

fn withdraw_stale_with(stripe: &Stripe, artifacts: &super::artifacts::Artifacts, layout: &Layout, selected: &[bool]) {
    let n = layout.names.len();
    let mut valid: Vec<Option<(crate::artifact::Hash, bool)>> = vec![None; n];
    let mut withdrawn = vec![false; n];
    // Why each withdrawn checkpoint is not this build's, by reason, and the first module of each reason.
    let mut reasons: std::collections::BTreeMap<&'static str, (usize, String)> = Default::default();
    let mut verify_buf: Option<Vec<u8>> = None;
    for k in layout.deps..n {
        if !selected[k] || !stripe.published(k) { continue; }
        let row = stripe.load(k, false).expect("a published module's checkpoint");
        let Some(hex) = row["artifact"].as_str() else { continue };
        let hash = crate::artifact::of_hex(hex).expect("an artifact hash");
        let manifest = artifacts.manifest_of(k, |j| valid[j]);
        let stale: Result<bool, &'static str> = match (&manifest, Artifact::open(&artifacts.dir, &hash)) {
            (Err(j), _) if withdrawn[*j] => Err("imports a module withdrawn"),
            (_, Err(_)) => Err("no artifact in the store"),
            (manifest, Ok(artifact)) => {
                let expected = artifacts.header(k, artifact.header.origin);
                let buf = verify_buf.get_or_insert_with(|| vec![0u8; crate::artifact::VERIFY_BUF]);
                if artifact.verify_with_buf(buf).is_err() { Err("artifact does not verify") }
                else if artifact.header.module != expected.module { Err("header: another module") }
                else if artifact.header.base != expected.base { Err("header: another dependency set (base)") }
                else if artifact.header.direct != expected.direct { Err("header: other direct imports") }
                else if manifest.as_ref().is_ok_and(|m| artifact.manifest().map_or(true, |a| a != *m)) { Err("manifest: other import artifacts") }
                else { Ok(artifact.header.origin == crate::artifact::Origin::StandIn) }
            }
        };
        match stale {
            Ok(stand_in) => valid[k] = Some((hash, stand_in)),
            Err(reason) => {
                stripe.unpublish(k);
                withdrawn[k] = true;
                let entry = reasons.entry(reason).or_insert_with(|| (0, layout.names[k].clone()));
                entry.0 += 1;
            }
        }
    }
    let count: usize = reasons.values().map(|(c, _)| c).sum();
    if count > 0 {
        let why: Vec<String> = reasons.iter().map(|(r, (c, first))| format!("{c} {r} (first {first})")).collect();
        eprintln!("withdrew {count} checkpoints of another build's modules: {}", why.join(", "));
    }
}

/// Whether the build starts another module with `running` modules in flight: with [`ADMISSION_MARGIN`] of memory
/// available, or when none is in flight, so that a build short of memory goes on one module at a time.
pub(super) fn admits_another(running: usize) -> bool {
    if running == 0 { return true; }
    thread_local! {
        static CACHED: std::cell::Cell<Option<(std::time::Instant, u64)>> = const { std::cell::Cell::new(None) };
    }
    let now = std::time::Instant::now();
    if let Some((at, avail)) = CACHED.get()
        && avail >= 2 * ADMISSION_MARGIN
        && now.duration_since(at) < ADMISSION_POLL
    {
        return true;
    }
    let avail = available_memory();
    CACHED.set(Some((now, avail)));
    avail >= ADMISSION_MARGIN
}

fn published(dir: &Path, k: usize) -> bool { dir.join(k.to_string()).join("status.json").is_file() }

/// Publish module `k`'s status row in the checkpoints `dir`: staged under a name of this publisher's own, then renamed
/// into place. A module another publisher made first keeps that checkpoint, and this one's is dropped.
fn publish(dir: &Path, k: usize, row: &Value) {
    static STAGED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = STAGED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let staging = dir.join(format!(".{k}.{}.{n}", std::process::id()));
    if staging.exists() { fs::remove_dir_all(&staging).expect("discard an incomplete checkpoint"); }
    fs::create_dir(&staging).expect("stage module checkpoint");
    fs::write(staging.join("status.json"), format!("{row}\n")).expect("write checkpoint status");
    match fs::rename(&staging, dir.join(k.to_string())) {
        Ok(()) => {}
        Err(e) if matches!(e.kind(), std::io::ErrorKind::DirectoryNotEmpty | std::io::ErrorKind::AlreadyExists) => {
            fs::remove_dir_all(&staging).expect("drop a checkpoint published already");
        }
        Err(e) => panic!("publish module checkpoint: {e}"),
    }
}

/// Once every lane of a build ended: publish `row(name)` for each selected module (by build index) that no lane
/// published, so that the build has a status row for every module.
pub(super) fn publish_unbuilt(dir: &Path, names: &[String], selected: &[bool], row: impl Fn(&str) -> Value) {
    for (k, name) in names.iter().enumerate() {
        if selected[k] && !published(dir, k) { publish(dir, k, &row(name)); }
    }
}

/// The memory a lane needs to start a module (see [`admits`]): a build near its memory limit holds lanes back rather than
/// have the kernel kill one.
const ADMISSION_MARGIN: u64 = 1 << 30;
/// How often a lane held back for memory looks again.
const ADMISSION_POLL: Duration = Duration::from_millis(250);
/// How long a lane other than lane 0 stays held back, with at most one other lane building, before it retires and gives
/// its memory back: memory that stays short without the modules of several lanes in flight is the lanes' retained
/// memory, and the build goes on in fewer lanes.
const RETIRE_AFTER: Duration = Duration::from_secs(30);

/// What a lane does about the next module it could start, by the build's memory.
enum Admission { Start, Wait, Retire }

/// The memory the build can still take: the system's available memory, within the limit of each cgroup it runs in (its
/// headroom there counts the inactive file pages, which the kernel reclaims first).
fn available_memory() -> u64 {
    let meminfo = fs::read_to_string("/proc/meminfo").expect("read /proc/meminfo");
    let mut available = meminfo.lines().find_map(|l| l.strip_prefix("MemAvailable:")?.split_whitespace().next()?.parse::<u64>().ok())
        .expect("MemAvailable") * 1024;
    let cgroup = fs::read_to_string("/proc/self/cgroup").expect("read /proc/self/cgroup");
    let mut dir = Path::new("/sys/fs/cgroup").join(cgroup.trim().split_once("::").expect("a cgroup v2 path").1.trim_start_matches('/'));
    loop {
        let read = |f: &str| fs::read_to_string(dir.join(f)).ok();
        if let (Some(max), Some(current), Some(stat)) = (read("memory.max"), read("memory.current"), read("memory.stat"))
            && let (Ok(max), Ok(current)) = (max.trim().parse::<u64>(), current.trim().parse::<u64>())
        {
            let inactive_file = stat.lines().find_map(|l| l.strip_prefix("inactive_file ")?.parse::<u64>().ok()).unwrap_or(0);
            available = available.min((max + inactive_file).saturating_sub(current));
        }
        if !dir.pop() || dir == Path::new("/sys/fs") { return available; }
    }
}

/// Whether lane `index` starts a module, with `available` memory, the lanes `gone` and the other lanes `building` one:
/// with [`ADMISSION_MARGIN`] available; with less, only the first lane not gone and only while no other lane builds,
/// so that the build goes on one module at a time whatever its memory. A lane holds no unpublished claim while it
/// waits, and the first lane not gone always runs (its supervisor forks it again after a crash, and marks it gone when
/// it ends for good, which makes the next lane the first).
fn admits(index: usize, available: u64, gone: &[bool], building: &std::collections::BTreeSet<usize>) -> bool {
    available >= ADMISSION_MARGIN || building.is_empty() && (0..gone.len()).find(|&i| !gone[i]) == Some(index)
}

/// One lane's share of a build with others: it claims the ready module with the longest remaining import path, then
/// restores the imports it lacks from their checkpoints and builds it. Lanes share nothing but the checkpoint directory.
pub(super) struct Lane {
    selected: Vec<bool>,
    /// Each module's source size plus its heaviest chain of importers'.
    priority: Vec<u64>,
    /// Each module's selected importers, and how many of each module's imports are unpublished.
    importers: Vec<Vec<usize>>,
    unpublished_imports: Vec<u32>,
    /// The modules published since the zygote last took them ([`Zygote::emit_progress`]), and those whose imports all
    /// turned published, or that turned unclaimed, since it last took them ([`Zygote::publish_cached`]): what changed,
    /// so that the zygote's passes look at that, not at every module.
    newly_published: Vec<usize>,
    newly_ready: Vec<usize>,
    /// How many times a module turned published or unpublished: [`Zygote::install`] has nothing new to install while
    /// it stays the same.
    changes: u64,
    /// The modules this lane builds.
    pub(super) owned: Vec<bool>,
    /// The modules this lane holds or has queued, built or restored.
    local: Vec<bool>,
    queue: std::collections::VecDeque<usize>,
    deps: usize,
    imports: Vec<Vec<usize>>,
    /// Modules known published or claimed: both only ever become true.
    published: Vec<bool>,
    claimed: Vec<bool>,
    /// Wakes the lane when another lane claims or publishes a module.
    watch: Option<Watch>,
    /// The lanes known gone: those only ever become gone.
    gone: Vec<bool>,
    /// Whether a lane went since the claims were last read again.
    released: bool,
    /// Whether the lane is held back for memory, which it reported.
    held: bool,
    /// Since when it is held back with at most one other lane building.
    starved: Option<std::time::Instant>,
}

/// An inotify watch on the checkpoint directory for created claims and published modules.
struct Watch(fs::File);

impl Watch {
    fn new(dir: &Path) -> Self {
        let file = leap_sys::fs::watch_dir_created(dir)
            .unwrap_or_else(|e| panic!("watch {}: {e}", dir.display()));
        Watch(file)
    }

    /// Take the events so far, passing `seen` the name of each entry created or moved into the directory; false when
    /// the kernel dropped some (its queue overflowed), so that only a scan of the directory sees them all.
    fn drain(&self, mut seen: impl FnMut(&[u8])) -> bool {
        use std::io::Read;
        let mut buf = [0u8; 4096];
        let mut complete = true;
        loop {
            let n = match (&self.0).read(&mut buf) {
                Ok(n) if n > 0 => n,
                _ => return complete,
            };
            let mut at = 0;
            while at < n {
                // `struct inotify_event`: wd, mask, cookie, len, then `len` bytes of NUL-padded name.
                let mask = u32::from_ne_bytes(buf[at + 4..at + 8].try_into().unwrap());
                let len = u32::from_ne_bytes(buf[at + 12..at + 16].try_into().unwrap()) as usize;
                let name = &buf[at + 16..at + 16 + len];
                if mask & libc::IN_Q_OVERFLOW != 0 { complete = false; }
                seen(&name[..name.iter().position(|&b| b == 0).unwrap_or(len)]);
                at += 16 + len;
            }
        }
    }

    /// Block until an event arrives after the last drain, or `timeout` passes.
    fn wait(&self, timeout: Option<Duration>) {
        let fd = std::os::fd::AsRawFd::as_raw_fd(&self.0);
        let timeout = timeout.map_or(-1, |t| t.as_millis() as libc::c_int);
        while let Err(err) = leap_sys::process::poll_read(fd, timeout) {
            assert_eq!(err.kind(), std::io::ErrorKind::Interrupted, "poll checkpoint watch: {err}");
        }
    }
}

impl Lane {
    fn new(stripe: &Stripe, layout: &Layout, selected: &[bool], held: &[bool]) -> Self {
        let n = layout.names.len();
        let imports: Vec<Vec<usize>> = layout.imports.iter().map(|is| is.iter().map(|&(j, _)| j).filter(|&j| j >= layout.deps).collect()).collect();
        let mut importers = vec![Vec::new(); n];
        for k in layout.deps..n {
            if selected[k] { for &j in &imports[k] { importers[j].push(k); } }
        }
        let mut priority = vec![0u64; n];
        for k in (layout.deps..n).rev() {
            if !selected[k] { continue; }
            let weight = fs::metadata(&layout.files[k]).map_or(1, |m| m.len().max(1));
            priority[k] = weight + importers[k].iter().map(|&d| priority[d]).max().unwrap_or(0);
        }
        let unpublished_imports = imports.iter().map(|is| is.len() as u32).collect();
        let mut lane = Lane { selected: selected.to_vec(), priority, importers, unpublished_imports, newly_published: Vec::new(),
            newly_ready: Vec::new(), changes: 0, owned: vec![false; n], local: held.to_vec(),
            queue: Default::default(), deps: layout.deps, imports, published: vec![false; n], claimed: vec![false; n],
            watch: Some(Watch::new(&stripe.dir)), gone: vec![false; stripe.count], released: false, held: false, starved: None };
        lane.scan(stripe);
        lane.newly_ready = (layout.deps..n).filter(|&k| lane.unpublished_imports[k] == 0).collect();
        // A restarted lane takes back the modules it claimed and has not published.
        for k in layout.deps..n {
            if selected[k] && !lane.published[k] && lane.claimed[k] && stripe.claimed_by(k) == Some(stripe.index) { lane.enqueue(k); }
        }
        lane
    }

    /// Queue `k` to build after the imports this lane does not hold yet, in build order.
    fn enqueue(&mut self, k: usize) {
        let mut need = Vec::new();
        let mut todo = self.imports[k].clone();
        while let Some(j) = todo.pop() {
            if self.local[j] { continue; }
            self.local[j] = true;
            need.push(j);
            todo.extend(self.imports[j].iter().copied());
        }
        need.sort_unstable();
        self.queue.extend(need);
        self.owned[k] = true;
        self.local[k] = true;
        self.queue.push_back(k);
    }

    /// The next module to restore or build, waiting for other lanes' checkpoints; none once every module is published, or
    /// when the lane retires for want of memory. A lane forked by the build's [`Zygote`] builds only the module the
    /// zygote claimed for it.
    pub(super) fn next(&mut self, stripe: &Stripe) -> Option<usize> {
        loop {
            if let Some(k) = self.queue.pop_front() { return Some(k); }
            if super::recovery::in_lane() { return None; }
            self.drain(stripe);
            match self.best(stripe, |_| true, 0) {
                (Some(k), _) => match self.admission(stripe) {
                    Admission::Start => if stripe.claim(k) { self.enqueue(k) } else { self.claimed[k] = true },
                    Admission::Wait => self.watch.as_ref().expect("lane watch").wait(Some(ADMISSION_POLL)),
                    // A lane holds no unpublished claim here: what it built, the others restore.
                    Admission::Retire => {
                        eprintln!("lane {} retires: the build's memory stayed short for {} s with at most one other lane building",
                            stripe.index, RETIRE_AFTER.as_secs());
                        stripe.mark_gone();
                        return None;
                    }
                },
                (None, true) => self.watch.as_ref().expect("lane watch").wait(None),
                (None, false) => return None,
            }
        }
    }

    /// The ready module of highest priority: selected, neither held, published nor claimed, with its imports published and
    /// `settled`; and whether any selected module this lane does not hold is unpublished. When `prefer_dep_end > 0`,
    /// ready modules `< prefer_dep_end` are preferred over `>= prefer_dep_end` without leaving lanes idle.
    fn best(&mut self, stripe: &Stripe, settled: impl Fn(usize) -> bool, prefer_dep_end: usize) -> (Option<usize>, bool) {
        // A lane gone releases its claims, then marks itself gone: what this lane knew claimed may be free again.
        if self.released {
            self.released = false;
            self.claimed.fill(false);
            self.scan(stripe);
            self.newly_ready.extend((self.deps..self.selected.len()).filter(|&k| self.unpublished_imports[k] == 0));
        }
        let mut best: Option<usize> = None;
        let mut unfinished = false;
        for k in self.deps..self.selected.len() {
            if !self.selected[k] || self.local[k] || self.is_published(k) { continue; }
            unfinished = true;
            if self.is_claimed(k) || !(0..self.imports[k].len()).all(|i| {
                let j = self.imports[k][i];
                self.is_published(j) && settled(j)
            }) { continue; }
            if best.is_none_or(|b| (k < prefer_dep_end, self.priority[k]) > (b < prefer_dep_end, self.priority[b])) {
                best = Some(k);
            }
        }
        (best, unfinished)
    }

    /// Whether the lane starts a module ([`admits`]), waits, or retires after [`RETIRE_AFTER`] held back with at most
    /// one other lane building, unless it is the first lane not gone, which never retires.
    fn admission(&mut self, stripe: &Stripe) -> Admission {
        let available = available_memory();
        let mut building: std::collections::BTreeSet<usize> = (self.deps..self.selected.len())
            .filter(|&j| self.selected[j] && !self.is_published(j) && self.is_claimed(j))
            .filter_map(|j| stripe.claimed_by(j)).collect();
        building.retain(|&i| i != stripe.index && !self.gone[i]);
        if admits(stripe.index, available, &self.gone, &building) {
            self.held = false;
            self.starved = None;
            return Admission::Start;
        }
        if !self.held {
            eprintln!("lane {} holds back: {:.2} GiB of memory available", stripe.index, available as f64 / f64::from(1 << 30));
            self.held = true;
        }
        if building.len() > 1 {
            self.starved = None;
            return Admission::Wait;
        }
        let since = *self.starved.get_or_insert_with(std::time::Instant::now);
        let first = (0..stripe.count).find(|&i| !self.gone[i]);
        if first != Some(stripe.index) && since.elapsed() >= RETIRE_AFTER { Admission::Retire } else { Admission::Wait }
    }

    /// Module `k`'s checkpoint was withdrawn: it is unpublished and unclaimed again.
    fn withdraw(&mut self, k: usize) {
        if self.published[k] {
            self.published[k] = false;
            self.changes += 1;
            for &d in &self.importers[k] { self.unpublished_imports[d] += 1; }
        }
        self.claimed[k] = false;
        if self.unpublished_imports[k] == 0 { self.newly_ready.push(k); }
    }

    /// Module `k` is published: its importers wait for one import fewer.
    fn set_published(&mut self, k: usize) {
        if self.published[k] { return; }
        self.published[k] = true;
        self.changes += 1;
        self.newly_published.push(k);
        for i in 0..self.importers[k].len() {
            let d = self.importers[k][i];
            self.unpublished_imports[d] -= 1;
            if self.unpublished_imports[d] == 0 { self.newly_ready.push(d); }
        }
    }

    /// Learn the checkpoints, claims and gone lanes made since the last drain, from the watch's events: a scan of every
    /// module's checkpoint would stat each unpublished module, as many times as modules are published.
    fn drain(&mut self, stripe: &Stripe) {
        let mut names = Vec::new();
        if !self.watch.as_ref().expect("lane watch").drain(|name| names.push(name.to_vec())) { return self.scan(stripe); }
        for name in names { self.note(&name); }
    }

    /// Learn every checkpoint, claim and gone lane in the checkpoint directory.
    fn scan(&mut self, stripe: &Stripe) {
        use std::os::unix::ffi::OsStrExt;
        for e in fs::read_dir(&stripe.dir).expect("the checkpoint directory").flatten() {
            self.note(e.file_name().as_bytes());
        }
    }

    /// Learn from the checkpoint directory's entry `name`: a module's checkpoint (`K`), its claim (`claim-K`) or a lane
    /// gone (`gone-I`). Each only ever appears; a withdrawn checkpoint is the zygote's own (`withdraw`).
    fn note(&mut self, name: &[u8]) {
        let number = |s: &[u8]| std::str::from_utf8(s).ok()?.parse::<usize>().ok();
        if let Some(k) = number(name) && k < self.published.len() {
            self.set_published(k);
        } else if let Some(k) = name.strip_prefix(b"claim-").and_then(number) && k < self.claimed.len() {
            self.claimed[k] = true;
        } else if let Some(i) = name.strip_prefix(b"gone-").and_then(number) && i < self.gone.len() && !self.gone[i] {
            self.gone[i] = true;
            self.released = true;
        }
    }

    /// Publish module `k`'s checkpoint `row`: published for this lane from now on, before its watch reports it.
    fn publish(&mut self, stripe: &Stripe, k: usize, row: &Value) {
        stripe.publish(k, row);
        self.set_published(k);
    }

    fn is_published(&self, k: usize) -> bool { self.published[k] }

    fn is_claimed(&self, k: usize) -> bool { self.claimed[k] }
}

fn validate_dep_sections_with(
    sections: &[(u32, crate::artifact::Hash)],
    dep_end: usize,
    kernel_hash: impl Fn(usize) -> Option<crate::artifact::Hash>,
) -> bool {
    if sections.len() != dep_end {
        return false;
    }
    let mut seen = vec![false; dep_end];
    for &(idx, hash) in sections {
        let i = idx as usize;
        if i >= dep_end || std::mem::replace(&mut seen[i], true) {
            return false;
        }
        if kernel_hash(i) != Some(hash) {
            return false;
        }
    }
    true
}

fn validate_dep_sections(
    sections: &[(u32, crate::artifact::Hash)],
    dep_end: usize,
    artifacts: &super::artifacts::Artifacts,
) -> bool {
    validate_dep_sections_with(sections, dep_end, |i| artifacts.kernel_hash(i))
}

fn publish_kernel_image_file(
    cache_source: &Path,
    cache_key: &str,
    image: &Path,
    sections: &[(u32, crate::artifact::Hash)],
) -> Result<(), String> {
    let mut lease = super::cache::Lease::acquire(cache_source, cache_key);
    let mut failed: Option<String> = None;
    let res = lease.prepare_snapshot(|staging| {
        let dst = staging.join("kernel.image");
        if fs::hard_link(image, &dst).is_err() {
            if let Err(e) = fs::copy(image, &dst) {
                failed = Some(format!("copy {}: {e}", image.display()));
                return;
            }
        }
        let section_bytes = super::driver::encode_kernel_sections_pairs(sections);
        if let Err(e) = fs::write(staging.join(super::driver::KERNEL_SECTIONS_FILE), &section_bytes) {
            failed = Some(e.to_string());
        }
    });
    if let Some(err) = failed {
        let _ = fs::remove_dir_all(&lease.path);
        return Err(err);
    }
    res.map_err(|e| e.to_string())?;
    lease.published();
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn lane_best_prefer_dep_end_respects_critical_path_when_zero_and_prefers_deps_when_set() {
        let dir = std::env::temp_dir().join(format!("leap-lane-prefer-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let stripe = Stripe::lane(dir.clone(), 0, 2);
        let layout = Layout {
            deps: 1,
            dep_end: 3,
            names: ["Base", "DepA", "DepB", "WsA", "WsB"].map(String::from).to_vec(),
            imports: vec![vec![], vec![(0, String::new())], vec![(1, String::new())], vec![(0, String::new())], vec![(3, String::new())]],
            stock: vec![0; 5],
            files: vec![PathBuf::new(); 5],
            module: vec![false; 5],
            unbuildable: Default::default(),
            sourceless: vec![false; 5],
            oleans: vec![None; 5],
        };
        let selected = vec![true; 5];
        let held = vec![true, false, false, false, false];
        let mut lane = Lane::new(&stripe, &layout, &selected, &held);
        lane.priority[3] = 10_000;
        lane.priority[1] = 10;
        // With prefer_dep_end == 0 (no workspace lane running), highest-priority workspace WsA wins.
        assert_eq!(lane.best(&stripe, |j| j == 0, 0).0, Some(3));
        // With prefer_dep_end == 3 (a workspace lane already running), ready dep DepA wins.
        assert_eq!(lane.best(&stripe, |j| j == 0, 3).0, Some(1));
        // Once DepA is claimed, WsA is still returned immediately (no idle lane).
        lane.claimed[1] = true;
        assert_eq!(lane.best(&stripe, |j| j == 0, 3).0, Some(3));
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn validate_dep_sections_checks_exact_boundary() {
        let h0 = [0x10u8; 32];
        let h1 = [0x20u8; 32];
        let h2 = [0x30u8; 32];
        let hashes = [Some(h0), Some(h1), Some(h2)];
        let lookup = |i: usize| hashes.get(i).copied().flatten();
        // Exact 0..2 in arbitrary permutation passes.
        assert!(validate_dep_sections_with(&[(1, h1), (0, h0)], 2, lookup));
        // Missing dependency fails.
        assert!(!validate_dep_sections_with(&[(0, h0)], 2, lookup));
        // Workspace index >= dep_end fails.
        assert!(!validate_dep_sections_with(&[(0, h0), (2, h2)], 2, lookup));
        // Duplicate index fails.
        assert!(!validate_dep_sections_with(&[(0, h0), (0, h0)], 2, lookup));
        // Wrong hash fails.
        assert!(!validate_dep_sections_with(&[(0, h0), (1, [0x99u8; 32])], 2, lookup));
    }

    #[test]
    fn publish_kernel_image_file_publishes_complete_snapshot_via_hard_link() {
        let dir = std::env::temp_dir().join(format!("leap-pub-kimg-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let export_src = dir.join("export");
        fs::create_dir_all(&export_src).unwrap();
        let src_img = dir.join("kernel-1.image");
        fs::write(&src_img, b"fake-kernel-image-bytes").unwrap();
        let sections = vec![(0u32, [0x11u8; 32]), (1u32, [0x22u8; 32])];
        let key = "0123456789abcdef-image-testabi";
        let root = super::super::cache::cache_root(&export_src);
        let _ = fs::remove_dir_all(&root);
        publish_kernel_image_file(&export_src, key, &src_img, &sections).unwrap();
        fs::remove_file(&src_img).unwrap();
        let snap_dir = root.join(key);
        assert!(super::super::cache::snapshot_complete(&snap_dir, key));
        assert_eq!(fs::read(snap_dir.join("kernel.image")).unwrap(), b"fake-kernel-image-bytes");
        assert_eq!(fs::read(snap_dir.join(super::super::driver::KERNEL_SECTIONS_FILE)).unwrap(), super::super::driver::encode_kernel_sections_pairs(&sections));
        let _ = fs::remove_dir_all(&root);
        let _ = fs::remove_dir_all(&dir);
    }


    /// Two publishers of one module at once: both return, and one checkpoint stays, with no staging left.
    #[test]
    fn concurrent_publishers_of_a_module_leave_one_checkpoint() {
        let dir = std::env::temp_dir().join(format!("leap-publish-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        for k in 0..64 {
            let barrier = std::sync::Arc::new(std::sync::Barrier::new(2));
            let threads: Vec<_> = (0..2).map(|i| {
                let (dir, barrier) = (dir.clone(), barrier.clone());
                std::thread::spawn(move || {
                    barrier.wait();
                    publish(&dir, k, &serde_json::json!({"module": format!("M{k}"), "publisher": i}));
                })
            }).collect();
            for t in threads { t.join().unwrap(); }
            assert!(published(&dir, k));
        }
        let left: Vec<_> = fs::read_dir(&dir).unwrap().flatten().filter(|e| e.file_name().to_string_lossy().starts_with('.')).collect();
        assert!(left.is_empty(), "staging left: {left:?}");
        fs::remove_dir_all(&dir).unwrap();
    }

    /// A lane's own checkpoint is published for it at once, before its watch's events are drained: a wave of cached
    /// modules published by the zygote is not found ready again.
    #[test]
    fn a_lane_sees_its_own_checkpoints_before_draining() {
        let dir = std::env::temp_dir().join(format!("leap-lane-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let stripe = Stripe::lane(dir.clone(), 0, 1);
        let n = 3;
        let layout = Layout { names: (0..n).map(|k| format!("M{k}")).collect(), imports: vec![Vec::new(); n], stock: vec![usize::MAX; n],
            files: vec![PathBuf::new(); n], module: vec![false; n], deps: 0, dep_end: 0, unbuildable: Default::default(), sourceless: vec![false; n], oleans: vec![None; n] };
        let mut lane = Lane::new(&stripe, &layout, &[true; 3], &[false; 3]);
        lane.publish(&stripe, 1, &serde_json::json!({"module": "M1"}));
        assert!(lane.is_published(1));
        assert!(!lane.is_published(2));
        // Another publisher of the same module meanwhile: dropped, the lane's checkpoint stays.
        publish(&dir, 1, &serde_json::json!({"module": "M1", "again": true}));
        lane.drain(&stripe);
        assert!(lane.is_published(1));
        assert_eq!(stripe.load(1, false).unwrap()["module"], "M1");
        assert!(stripe.load(1, false).unwrap().get("again").is_none());
        fs::remove_dir_all(&dir).unwrap();
    }

    /// Short of memory, the first lane not gone builds alone: when lane 0 ended for good, lane 1 takes over.
    #[test]
    fn the_first_lane_not_gone_builds_alone_short_of_memory() {
        let none = std::collections::BTreeSet::new();
        let low = ADMISSION_MARGIN - 1;
        assert!(admits(0, low, &[false, false, false], &none));
        assert!(!admits(1, low, &[false, false, false], &none));
        assert!(admits(1, low, &[true, false, false], &none));
        assert!(!admits(2, low, &[true, false, false], &none));
        assert!(!admits(1, low, &[true, false, false], &[2].into()));
        assert!(admits(2, ADMISSION_MARGIN, &[false, false, false], &[0, 1].into()));
    }

    /// A checkpoint withdrawn after its lane published it is free for any lane: the lane that built it does not take it
    /// back when forked again, and another lane claims it.
    #[test]
    fn a_withdrawn_checkpoint_is_free_for_any_lane() {
        let dir = std::env::temp_dir().join(format!("leap-withdraw-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let n = 2;
        let layout = Layout { names: (0..n).map(|k| format!("M{k}")).collect(), imports: vec![Vec::new(), vec![(0, String::new())]],
            stock: vec![usize::MAX; n], files: vec![PathBuf::new(); n], module: vec![false; n], deps: 0,
            unbuildable: Default::default(), sourceless: vec![false; n], oleans: vec![None; n], dep_end: 0 };
        let builder = Stripe::lane(dir.clone(), 0, 2);
        assert!(builder.claim(0));
        builder.publish(0, &serde_json::json!({"module": "M0"}));
        builder.unpublish(0);
        let again = Lane::new(&builder, &layout, &[true; 2], &[false; 2]);
        assert!(again.queue.is_empty(), "the builder takes back no withdrawn module");
        let other = Stripe::lane(dir.clone(), 1, 2);
        let mut lane = Lane::new(&other, &layout, &[true; 2], &[false; 2]);
        assert_eq!(lane.best(&other, |_| true, 0).0, Some(0));
        assert!(other.claim(0));
        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn withdraw_stale_rejects_corrupt_header_manifest_eager_lazy_truncated_and_cascades_to_importers() {
        use crate::artifact::{DirectImport, Header, Import, Origin, Section, store};
        let dir = std::env::temp_dir().join(format!("leap-withdraw-verify-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let stripe = Stripe::lane(dir.clone(), 0, 1);
        let store_dir = stripe.artifacts();
        // Modules: 0=Good, 1=BadHeader, 2=BadManifest, 3=BadEager, 4=BadLazy, 5=ImportsBadLazy, 6=Truncated
        let names = ["Good", "BadHeader", "BadManifest", "BadEager", "BadLazy", "ImportsBadLazy", "Truncated"].map(String::from).to_vec();
        let imports = vec![
            vec![],
            vec![],
            vec![(0, String::new())],
            vec![],
            vec![],
            vec![(4, String::new())],
            vec![],
        ];
        let n = names.len();
        let layout = Layout {
            names: names.clone(),
            imports,
            stock: vec![usize::MAX; n],
            files: vec![PathBuf::new(); n],
            module: vec![false; n],
            deps: 0,
            dep_end: 0,
            unbuildable: Default::default(),
            sourceless: vec![false; n],
            oleans: vec![None; n],
        };
        let empty_set = super::super::deps::DependencySet { dir: dir.clone(), modules: Vec::new(), layers: None, reader_lease: None };
        let artifacts = super::super::artifacts::Artifacts::new(store_dir.clone(), &empty_set, &layout, Vec::new());
        let base = empty_set.toolchain_key();

        let make_art = |module: &str, direct: Vec<DirectImport>, manifest: Vec<Import>| {
            let h = Header { module: module.into(), origin: Origin::Built, base, direct };
            let eager = b"{\"ok\":true}".to_vec();
            let lazy = vec![0xABu8; 8192];
            let sections: [(Section, &[u8]); 2] = [(Section::Module, &eager), (Section::Ir, &lazy)];
            store(&store_dir, &h, &manifest, &sections).unwrap()
        };

        let h0 = make_art("Good", vec![], vec![]);
        let h1 = make_art("BadHeader", vec![], vec![]);
        let h2 = make_art("BadManifest",
            vec![DirectImport { module: "Good".into(), public: false, all: false, meta: false }],
            vec![Import { module: "Good".into(), hash: h0, stand_in: false }]);
        let h3 = make_art("BadEager", vec![], vec![]);
        let h4 = make_art("BadLazy", vec![], vec![]);
        let h5 = make_art("ImportsBadLazy",
            vec![DirectImport { module: "BadLazy".into(), public: false, all: false, meta: false }],
            vec![Import { module: "BadLazy".into(), hash: h4, stand_in: false }]);
        let h6 = make_art("Truncated", vec![], vec![]);

        let corrupt_at = |hash: &crate::artifact::Hash, idx: usize| {
            let p = crate::artifact::path(&store_dir, hash);
            let mut b = fs::read(&p).unwrap();
            b[idx] ^= 1;
            fs::write(&p, &b).unwrap();
        };
        {
            let b1 = fs::read(crate::artifact::path(&store_dir, &h1)).unwrap();
            let pos = b1.windows(9).position(|w| w == b"BadHeader").unwrap();
            corrupt_at(&h1, pos);
        }
        {
            let b2 = fs::read(crate::artifact::path(&store_dir, &h2)).unwrap();
            let pos = b2.windows(32).position(|w| w == h0).unwrap();
            corrupt_at(&h2, pos);
        }
        {
            let a3 = Artifact::open(&store_dir, &h3).unwrap();
            let (off, _, _) = a3.place(Section::Module).unwrap();
            corrupt_at(&h3, off);
        }
        {
            let a4 = Artifact::open(&store_dir, &h4).unwrap();
            let (off, len, _) = a4.place(Section::Ir).unwrap();
            corrupt_at(&h4, off + len - 1);
        }
        {
            let p6 = crate::artifact::path(&store_dir, &h6);
            let b6 = fs::read(&p6).unwrap();
            fs::write(&p6, &b6[..b6.len() - 32]).unwrap();
        }

        for (k, h) in [h0, h1, h2, h3, h4, h5, h6].into_iter().enumerate() {
            stripe.publish(k, &serde_json::json!({"module": names[k], "status": "built", "artifact": crate::artifact::hex(&h)}));
        }

        withdraw_stale_with(&stripe, &artifacts, &layout, &vec![true; n]);

        assert!(stripe.published(0), "Good stays published");
        assert!(!stripe.published(1), "BadHeader must be withdrawn");
        assert!(!stripe.published(2), "BadManifest must be withdrawn");
        assert!(!stripe.published(3), "BadEager must be withdrawn");
        assert!(!stripe.published(4), "BadLazy (never-read Ir) must be withdrawn");
        assert!(!stripe.published(5), "ImportsBadLazy must cascade-withdraw");
        assert!(!stripe.published(6), "Truncated must be withdrawn");

        fs::remove_dir_all(&dir).unwrap();
    }
}

/// Leave the parser report of the process that built `module` (`Parsers::report`) in `dir` for its zygote.
pub(super) fn save_parser_report(dir: &Path, module: &str, report: &str) {
    if report.is_empty() { return; }
    fs::create_dir_all(dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
    let (path, tmp) = (dir.join(format!("{module}.parsers")), dir.join(format!("{module}.parsers.tmp")));
    fs::write(&tmp, report).and_then(|_| fs::rename(&tmp, &path)).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
}

/// The bytes of kernel sections a zygote's kernel worker replays before it restages ([`Zygote::restage_kernel`]):
/// `LEAP_KERNEL_RESTAGE_BYTES`, which `bench/restage-check.sh` and the fixture build tests set small to restage every few
/// modules, or by default 32 MiB when more than one module remains unpublished.
fn restage_threshold(remaining: usize) -> Option<u64> {
    if let Ok(v) = std::env::var("LEAP_KERNEL_RESTAGE_BYTES") {
        Some(v.parse().expect("LEAP_KERNEL_RESTAGE_BYTES is a number of bytes"))
    } else if remaining > 1 {
        Some(32 << 20)
    } else {
        None
    }
}

/// The number of in-memory simp theorems the zygote accumulates before restaging them to a flat mapped file
/// ([`Zygote::restage_simp`]): `LEAP_SIMP_RESTAGE_THMS`, or by default 4,000.
fn simp_restage_threshold() -> usize {
    std::env::var("LEAP_SIMP_RESTAGE_THMS").map_or(4_000, |v| v.parse().expect("LEAP_SIMP_RESTAGE_THMS is a number"))
}

/// The number of in-memory instance-trie overlay nodes the zygote accumulates before restaging them to a flat mapped
/// file ([`Zygote::restage_inst`]): `LEAP_INST_RESTAGE_NODES`, or by default 15,000.
fn inst_restage_threshold() -> usize {
    std::env::var("LEAP_INST_RESTAGE_NODES").map_or(15_000, |v| v.parse().expect("LEAP_INST_RESTAGE_NODES is a number"))
}
