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
        for name in leap_sys::allocator::read_dir_names(&self.dir).expect("lane checkpoints") {
            let Some(k) = name.to_str().and_then(|n| n.strip_prefix("claim-")?.parse::<usize>().ok()) else { continue };
            if self.claimed_by(k) == Some(self.index) && !self.published(k) {
                fs::remove_file(self.dir.join(&name)).expect("release a claim");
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
    pub(super) fn restore(&self, cx: &mut Cx, k: usize, module: &str, row: &Value, verify: bool, cache_store: Option<&Path>) -> bool {
        let hash = crate::artifact::of_hex(row["artifact"].as_str().expect("a built module's artifact")).expect("an artifact hash");
        let store = cache_store.map(Path::to_path_buf).unwrap_or_else(|| cx.artifacts.dir.clone());
        let Some([ingest, kernel, rest]) = restore_artifact_with_trust(cx, &store, k, module, &hash, verify, true, cache_store.is_some()) else { return false };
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
    restore_artifact_with_trust(cx, store, k, module, hash, verify, load_entries, false)
}

pub(super) fn restore_artifact_from_cache(
    cx: &mut Cx,
    cache_store: &Path,
    k: usize,
    module: &str,
    hash: &crate::artifact::Hash,
) -> Option<[u64; 3]> {
    restore_artifact_with_trust(cx, cache_store, k, module, hash, true, true, true)
}

#[allow(clippy::too_many_arguments)]
fn restore_artifact_with_trust(
    cx: &mut Cx,
    store: &Path,
    k: usize,
    module: &str,
    hash: &crate::artifact::Hash,
    verify: bool,
    load_entries: bool,
    from_user_cache: bool,
) -> Option<[u64; 3]> {
    let is_zygote = !super::recovery::in_lane();
    let (artifact, output) = {
        let _priv = is_zygote.then(leap_sys::allocator::enter_zygote_private);
        // An artifact the build did not make comes from another process's store, often another machine's.
        let artifact = Artifact::open(store, hash).unwrap_or_else(|e| panic!("{module}: {e}"));
        if verify {
            artifact.verify().unwrap_or_else(|e| panic!("{module}: {e}"));
            if artifact.header != cx.artifacts.header(k, artifact.header.origin)
                || artifact.manifest().unwrap_or_else(|e| panic!("{module}: {e}")) != cx.artifacts.manifest(k) { return None; }
        }
        let output: ModuleData = crate::json::from_slice_deep(
            artifact.section(Section::Module).unwrap_or_else(|e| panic!("{module}: {e}")),
        ).expect("module data");
        if output.visibility["unknown"].as_array().is_some_and(|names| !names.is_empty()) {
            return None;
        }
        (artifact, output)
    };
    let section = |s| artifact.section(s).unwrap_or_else(|e| panic!("{module}: {e}"));
    let t0 = crate::instr::count_with_workers();
    let pa0 = leap_sys::allocator::pub_used_bytes();
    {
        let _ow = is_zygote.then(|| leap_sys::allocator::enter_pub_owner(leap_sys::allocator::PUB_OWNER_RESTORE_ENTER));
        if !super::recovery::in_lane() {
            super::driver::enter_module_restore(cx, module);
        } else {
            super::driver::enter_module(cx, module);
        }
    }
    let pa1 = leap_sys::allocator::pub_used_bytes();
    if load_entries {
        let _ow = is_zygote.then(|| leap_sys::allocator::enter_pub_owner(leap_sys::allocator::PUB_OWNER_RESTORE_ENTRIES));
        crate::elab::lean_meta::install_module_entries(
            &mut cx.e, module, &artifact, output.entries_immutable,
            output.cold_entries_immutable, output.cold_entries_exts,
            output.ir_immutable, output.ir_exts, output.ir_decls,
        ).expect("read module entries");
    }
    let pa2 = leap_sys::allocator::pub_used_bytes();
    let _ow_consts = is_zygote.then(|| leap_sys::allocator::enter_pub_owner(leap_sys::allocator::PUB_OWNER_RESTORE_CONSTS));
    let meta = &mut cx.e.m;
    let index = meta.modules.as_ref().expect("the build's modules").current.expect("the module entered");
    let (const_off, const_len, _) = artifact.place(Section::Constants).unwrap_or_else(|e| panic!("{module}: {e}"));
    let (const_entries, wf_names, structural_names, forms) = {
        let _priv = is_zygote.then(leap_sys::allocator::enter_zygote_private);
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
        let mut forms = FxHashMap::default();
        for (key, form) in [("absent", Exported::Absent), ("axioms", Exported::Axiom)] {
            for n in output.visibility[key].as_array().into_iter().flatten() {
                forms.insert(crate::info::name(&mut meta.st.names, n), form);
            }
        }
        (const_entries, wf_names, structural_names, forms)
    };
    // In threaded builds, pack `Section::Constants` once into `ZYGOTE_CONST_ARENA` on the publisher
    // so module threads never issue thousands of per-import `mmap`/`munmap` calls against one `mmap_lock`.
    let mapped = if is_zygote && leap_sys::allocator::threads_mode() {
        crate::env::MappedModule::open(&artifact.file, const_off, const_len, artifact.hash)
            .unwrap_or_else(|e| panic!("{module}: map constants: {e}"))
    } else {
        crate::env::MappedModule::deferred(artifact.path.clone(), const_off, const_len, artifact.hash)
    };
    let mapped_mod = meta.env.add_mapped_module(mapped);
    for (wf_idx, name) in wf_names {
        meta.env.push_lazy_wf(name, mapped_mod, wf_idx, index);
    }
    for (struct_idx, name) in structural_names {
        meta.env.push_lazy_structural(name, mapped_mod, struct_idx, index);
    }
    let prev_partial_axioms = cx.artifacts.partial_axioms().len();
    cx.artifacts.record_partial_axioms_json(k, &mut meta.st.names, &output.partial_axioms);
    if let Some(modules) = meta.modules.as_mut() {
        modules.reserve_module_consts(index, const_entries.len());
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
    let pa3 = leap_sys::allocator::pub_used_bytes();
    drop(_ow_consts);
    let _ow_kern = is_zygote.then(|| leap_sys::allocator::enter_pub_owner(leap_sys::allocator::PUB_OWNER_RESTORE_KERNEL));
    let t1 = crate::instr::count_with_workers();
    // The kernel installs the module from its section, as the lane that built it committed it.
    let (offset, len, kernel_hash) = artifact.place(Section::Kernel).unwrap_or_else(|e| panic!("{module}: {e}"));
    let at = crate::kernel::worker::SectionAt { path: artifact.path.clone(), offset: offset as u64, len: len as u64, hash: kernel_hash };
    let modules = meta.modules.as_ref().expect("the build's modules");
    let native_for_kernel = {
        let _priv = is_zygote.then(leap_sys::allocator::enter_zygote_private);
        cx.artifacts.native(k, modules)
    };
    {
        let _priv = is_zygote.then(leap_sys::allocator::enter_zygote_private);
        meta.with_live_kernel(|kernel| {
            match (is_zygote, from_user_cache) {
                (true, false) => kernel.import_section_async(native_for_kernel.clone(), at.clone()),
                (false, false) => kernel.import_section(native_for_kernel.clone(), at.clone()),
                (true, true) => kernel.import_cached_section_async(native_for_kernel.clone(), at.clone()),
                (false, true) => kernel.import_cached_section(native_for_kernel.clone(), at.clone()),
            }
        }).expect("checkpoint imports use the kernel")
            .unwrap_or_else(|e| panic!("{module}: installing its kernel section: {e}"));
    }
    if is_zygote {
        let _priv = leap_sys::allocator::enter_zygote_private();
        meta.kernel_replayed.push((native_for_kernel, at.clone(), from_user_cache, None));
    }
    meta.root_kernels.sources.imported.push(crate::shared::Shared::immutable((cx.artifacts.native_without_axioms(k), at)));
    let pa = cx.artifacts.partial_axioms();
    if meta.root_kernels.sources.partial_axioms.len() == prev_partial_axioms {
        for i in prev_partial_axioms..pa.len() {
            meta.root_kernels.sources.partial_axioms.push(pa[i].clone());
        }
    } else {
        meta.root_kernels.sources.partial_axioms = pa.clone();
    }
    cx.artifacts.set_kernel(k, kernel_hash);
    let meta = &mut cx.e.m;
    meta.kernel_pending.clear();
    let pa4 = leap_sys::allocator::pub_used_bytes();
    drop(_ow_kern);
    let _ow_rec = is_zygote.then(|| leap_sys::allocator::enter_pub_owner(leap_sys::allocator::PUB_OWNER_RESTORE_RECORDS));
    let t2 = crate::instr::count_with_workers();
    cx.e.restore_recursion(&output.recursion);
    let meta = &mut cx.e.m;
    let rec_bytes = {
        let _priv = is_zygote.then(leap_sys::allocator::enter_zygote_private);
        section(Section::Records)
    };
    crate::record_bin::decode_each_ref(meta, |m| &mut m.st.names, rec_bytes, |m, record| {
        m.install_entry(record);
    }).expect("checkpoint records");
    let pa5 = leap_sys::allocator::pub_used_bytes();
    drop(_ow_rec);
    let _ow_warm = is_zygote.then(|| leap_sys::allocator::enter_pub_owner(leap_sys::allocator::PUB_OWNER_RESTORE_WARM));
    crate::elab::lean_meta::drop_records(module);
    meta.entries_changed();
    let entries: Vec<_> = output.parser.as_array().expect("parser entries").iter()
        .map(|entry| crate::parse::state::entry_of(&mut meta.st.names, entry).expect("parser entry")).collect();
    let has_parser_entries = !entries.is_empty();
    let imports = if is_zygote {
        output.imports.clone()
    } else {
        output.imports
    };
    cx.export.add(module.into(), Module { imports, entries });
    if !has_parser_entries {
        cx.export.mark_empty_built(module);
    }
    if !output.renames.is_empty() {
        let _shared = is_zygote.then(leap_sys::allocator::enter_zygote_shared);
        let pairs: Vec<_> = output.renames.iter().map(|(stock, ours)| {
            (crate::info::name(&mut meta.st.names, stock), crate::info::name(&mut meta.st.names, ours))
        }).collect();
        cx.renamed.insert(index, pairs);
    }
    cx.artifacts.set(k, *hash, artifact.header.origin);
    if load_entries && !super::recovery::in_lane() {
        let entered_meta = crate::elab::lean_meta::needs_warm_module_decodes(&mut cx.e, module, has_parser_entries);
        let warmed = if entered_meta {
            let _priv = is_zygote.then(leap_sys::allocator::enter_zygote_private);
            super::driver::enter_module_lean_meta(cx);
            cx.e.lean_meta_warm_module_parser_decodes(module, has_parser_entries)
        } else {
            false
        };
        if warmed {
            cx.e.m.root_kernels.close();
        }
        crate::elab::lean_meta::warm_restored_module_caches(&mut cx.e, module);
        crate::elab::lean_meta::on_zygote_restore(&cx.e, module, warmed || entered_meta);
        if is_zygote {
            lean_rt::obj::release_unused_priv_small_objects();
        }
    }
    if is_zygote && leap_sys::allocator::pub_trace() {
        let pa6 = leap_sys::allocator::pub_used_bytes();
        let mb = |a: usize, b: usize| (b.saturating_sub(a)) as f64 / (1024.0 * 1024.0);
        eprintln!("[pub-restore] {module}: enter={:.2} entries={:.2} consts={:.2} kern={:.2} rec={:.2} warm={:.2} MiB",
            mb(pa0, pa1), mb(pa1, pa2), mb(pa2, pa3), mb(pa3, pa4), mb(pa4, pa5), mb(pa5, pa6));
    }
    Some([t1 - t0, t2 - t1, crate::instr::count_with_workers() - t2])
}

impl Stripe {
    /// Install published module `k` from its checkpoint `row` into `held`, restoring it from its artifact when it is built
    /// or stood in and `held` has every module of the build it imports.
    pub(super) fn install(&self, cx: &mut Cx, layout: &Layout, k: usize, row: &Value, held: &mut Held) -> Install {
        self.install_checked(cx, layout, k, row, held, true, None)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn install_checked(&self, cx: &mut Cx, layout: &Layout, k: usize, row: &Value, held: &mut Held, verify: bool, cache_store: Option<&Path>) -> Install {
        let m = &layout.names[k];
        assert_eq!(row["module"], m.as_str(), "checkpoint at build index {k}");
        let imports = || layout.imports[k].iter().map(|&(j, _)| j).filter(|&j| j >= layout.deps);
        if row.get("artifact").is_none() || !imports().all(|j| held.present(j)) { return Install::Left; }
        if !self.restore(cx, k, m, row, verify, cache_store) { return Install::Stale; }
        let on_stand_ins = layout.imports[k].iter().any(|&(j, _)| held.on_stand_ins(j)) || row["onStandIns"] == true || row["standIn"] == true
            || row["olean"] == true;
        held.set_installed(k, on_stand_ins, row["standIn"] == true || row["olean"] == true);
        if let Some(reference) = &mut cx.reference { reference.drop_module(m, layout.stock[k]); }
        {
            let _priv = (!super::recovery::in_lane() && leap_sys::allocator::zygote_routing())
                .then(leap_sys::allocator::enter_zygote_private);
            cx.e.reset();
        }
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

/// The modules of a build a process holds, by build index: whether each is in its environment (ours or its stand-in),
/// whether its import closure holds a stand-in, and whether it is itself a stand-in (of a stock reference's export or
/// converted from stock's `.olean`). The three are bits of a byte per module, in chunks of about `√(24·n)` modules: a
/// zygote's write after a fork copies the chunk it changes and the chunk table (`Shared`'s epochs), never a page a lane
/// maps, and leaves those copies to the lanes that map them, about `2·√(24·n)` bytes a publish epoch.
pub(super) struct Held {
    flags: crate::shared::Shared<Vec<crate::shared::Shared<Vec<u8>>>>,
    chunk: usize,
    len: usize,
}

const PRESENT: u8 = 1;
const ON_STAND_INS: u8 = 2;
const STAND_IN: u8 = 4;

impl Held {
    pub(super) fn new(n: usize) -> Self {
        // A table entry costs 24 bytes and a chunk entry one: chunks of √(24·n) entries make the two copies equal.
        let chunk = ((24 * n.max(1)) as f64).sqrt().ceil() as usize;
        let mut table = Vec::with_capacity(n.div_ceil(chunk));
        let mut rem = n;
        while rem > 0 {
            let len = rem.min(chunk);
            table.push(crate::shared::Shared::from(vec![0u8; len]));
            rem -= len;
        }
        Held { flags: crate::shared::Shared::from(table), chunk, len: n }
    }

    fn get(&self, k: usize, flag: u8) -> bool {
        self.flags[k / self.chunk][k % self.chunk] & flag != 0
    }

    fn put(&mut self, k: usize, flag: u8, on: bool) {
        self.update(k, |b| if on { b | flag } else { b & !flag });
    }

    /// Module `k`'s flag byte changed by `f`. In the zygote the changed chunk is frozen again at once, so that the
    /// table's copy at the next epoch's first write copies a reference to it rather than the chunk.
    fn update(&mut self, k: usize, f: impl FnOnce(u8) -> u8) {
        let chunk = self.chunk;
        let old = self.flags[k / chunk][k % chunk];
        let new = f(old);
        if new == old { return; }
        self.flags.thaw_ephemeral_vec();
        let entry = &mut self.flags[k / chunk];
        entry.thaw_ephemeral_vec();
        entry[k % chunk] = new;
        if crate::shared::in_zygote_mode() {
            entry.freeze();
        }
    }

    /// Module `k` installed, with whether its closure holds a stand-in and whether it is one: one change of its byte.
    pub(super) fn set_installed(&mut self, k: usize, on_stand_ins: bool, stand_in: bool) {
        let bits = PRESENT | if on_stand_ins { ON_STAND_INS } else { 0 } | if stand_in { STAND_IN } else { 0 };
        self.update(k, |b| (b & !(PRESENT | ON_STAND_INS | STAND_IN)) | bits);
    }

    pub(super) fn present(&self, k: usize) -> bool { self.get(k, PRESENT) }
    pub(super) fn on_stand_ins(&self, k: usize) -> bool { self.get(k, ON_STAND_INS) }
    pub(super) fn stand_in(&self, k: usize) -> bool { self.get(k, STAND_IN) }
    pub(super) fn set_present(&mut self, k: usize, on: bool) { self.put(k, PRESENT, on) }
    pub(super) fn set_on_stand_ins(&mut self, k: usize, on: bool) { self.put(k, ON_STAND_INS, on) }
    pub(super) fn set_stand_in(&mut self, k: usize, on: bool) { self.put(k, STAND_IN, on) }

    /// Whether each module is in the environment, by build index.
    pub(super) fn present_all(&self) -> Vec<bool> {
        (0..self.len).map(|k| self.present(k)).collect()
    }

    /// In the zygote, once, before the first fork: what the lanes inherit is frozen, and a later write copies.
    pub(super) fn freeze_for_fork(&mut self) {
        let _ow = leap_sys::allocator::zygote_routing().then(|| leap_sys::allocator::enter_pub_owner(leap_sys::allocator::PUB_OWNER_FORK_SEAL));
        self.flags.freeze_with(|chunks| {
            for c in chunks.iter_mut() {
                c.freeze();
            }
        });
    }

    /// In a lane just forked: its writes go to copies of its own.
    pub(super) fn layer_for_lane(&mut self) {
        self.flags.freeze_in_lane();
    }

    #[allow(dead_code)]
    pub(super) fn view(sealed: &'static Self) -> Self {
        Self { flags: crate::shared::Shared::view(&sealed.flags), chunk: sealed.chunk, len: sealed.len }
    }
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
    fork_dirty: bool,
    ps_dirty: bool,
    /// In-flight asynchronous kernel image write (`StartWriteImage` running on a worker thread).
    pending_kernel_restage: Option<PendingKernelRestage>,
    /// In-flight asynchronous `simp-restage` helper child.
    pending_simp_restage: Option<PendingFileRestage>,
    /// In-flight asynchronous `inst-restage` helper child.
    pending_inst_restage: Option<PendingFileRestage>,
}

struct PendingKernelRestage {
    number: usize,
    worker_pid: u32,
    image: std::path::PathBuf,
    replayed_bytes: u64,
    snapshot_sections: Vec<(u32, crate::artifact::Hash)>,
    snapshot_replayed_len: usize,
    start: (u64, u64),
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

    /// Precompute read-only user-cache module keys and unrecorded flags in parallel BEFORE
    /// `freeze_base()` so they live in the frozen base and `Zygote::new()` spawns no threads.
    pub(super) fn precompute_cache_keys(
        layout: &Layout,
        selected: &[bool],
        cache: Option<&CacheInputs<'_>>,
    ) -> (Vec<Option<crate::artifact::Hash>>, Vec<bool>) {
        let n = layout.names.len();
        let (mut module_keys, mut unrecorded) = (vec![None; n], vec![false; n]);
        let Some(c) = cache else { return (module_keys, unrecorded); };
        let to_key: Vec<usize> = (layout.deps..n).filter(|&k| selected[k]).collect();
        let keys = super::par::map(&to_key, |&k| {
            let settings = c.settings.get(&layout.names[k]).map_or("", |raw| raw.get());
            let key = super::driver::module_cache_key(layout, &c.base, k, settings);
            (key, c.cache.has_module(&key))
        });
        for (&k, (key, recorded)) in to_key.iter().zip(keys) {
            module_keys[k] = Some(key);
            unrecorded[k] = !recorded;
        }
        (module_keys, unrecorded)
    }

    pub(super) fn new(cx: &'a mut Cx, layout: &'a Layout, selected: &[bool], lanes: &super::recovery::Lanes,
                      held: &'a mut Held, cache: Option<CacheInputs<'a>>,
                      cache_keys: (Vec<Option<crate::artifact::Hash>>, Vec<bool>)) -> Self {
        let stripe = Stripe::lane(lanes.checkpoints.clone(), 0, lanes.count);
        withdraw_stale(&stripe, cx, layout, selected);
        let (_, lane) = stripe.plan(layout, selected, &held.present_all());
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
        let (module_keys, unrecorded) = cache_keys;
        let mut zygote = Zygote { cx, layout, stripe, lane, held, settled: vec![false; n], trace, kernels: 0, root: lanes.root.clone(), restages: 0,
            simp_restages: 0, last_simp_file: None, inst_restages: 0, last_inst_file: None, installed_count: 0,
            learned: Default::default(), persisted_learned: Default::default(), prepared_since_ir_release: 0, cache,
            uncached: vec![false; n], unrecorded, module_keys, published: vec![None; n], parser_reports: Default::default(), lane_module: vec![None; lanes.count],
            ended: Vec::new(), absorbed_directory: false, uncached_count: 0, install_stamp: (u64::MAX, 0), progress, reported: vec![false; n], needs_verify,
            cached_from_user: vec![false; n], info_dirty: true, fork_dirty: true, ps_dirty: false,
            pending_kernel_restage: None, pending_simp_restage: None, pending_inst_restage: None };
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
    pub(super) fn installed_count(&self) -> usize { self.installed_count }

    pub(super) fn has_restage_in_flight(&self) -> bool { self.any_restage_in_flight() }

    pub(super) fn freeze_for_fork(&mut self) {
        let _ow = leap_sys::allocator::zygote_routing().then(|| leap_sys::allocator::enter_pub_owner(leap_sys::allocator::PUB_OWNER_FORK_SEAL));
        if !self.fork_dirty {
            return;
        }
        let _shared = leap_sys::allocator::enter_zygote_shared();
        self.fork_dirty = false;
        if self.ps_dirty {
            self.cx.ps.freeze_incremental();
            self.ps_dirty = false;
        }
        self.cx.e.m.info.freeze_incremental();
        if let Some(m) = self.cx.e.m.modules.as_mut() { m.freeze_incremental(); }
        self.cx.e.m.env.freeze_incremental();
        self.cx.e.m.xcands.freeze_incremental();
        self.cx.e.m.xcache.freeze_incremental();
        self.cx.e.m.root_kernels.sources.imported.layer_for_lane();
        self.cx.artifacts.freeze_for_fork();
        crate::elab::lean_meta::freeze_incremental(&mut self.cx.e);
        lean_rt::obj::freeze_tls_for_fork();
        leap_sys::allocator::collect_default_heap(false);
    }

    /// Prepare and freeze the shared dependency base on `cx` before switching the zygote to its
    /// post-base heap and constructing supervisor control structures (`Zygote`, `Lane`, `fork_lanes`).
    pub(super) fn freeze_base(cx: &mut Cx, root: &Path, multi: bool) {
        if cx.e.m.info.added_inst_trie_nodes() >= inst_restage_threshold() {
            let path = root.join("inst-0.bin");
            if let Ok(_) = cx.e.m.info.restage_inst(&path) {
                cx.e.m.initialize_instance_view();
                cx.e.reset();
            }
        }
        if multi {
            crate::elab::lean_meta::build_image_caches(&mut cx.e);
            crate::elab::lean_meta::assert_initializers_pending(&mut cx.e);
            crate::elab::lean_meta::release_image_pages(&mut cx.e);
            cx.e.m.env.release_mapped_pages();
            crate::elab::return_freed_memory();
        }
        cx.e.freeze_for_fork();
        cx.ps.freeze_for_fork();
        cx.e.m.info.freeze_for_fork();
        cx.e.m.xcache.freeze_for_fork();
        cx.e.m.env.freeze_for_fork();
        if let Some(m) = cx.e.m.modules.as_mut() { m.freeze_for_fork(); }
        crate::elab::lean_meta::freeze_for_fork(&mut cx.e);
        crate::parse::tokens::TokenStr::touch_tls();
        crate::elab::hygiene::touch_tls();
        crate::tactic_dump::touch_tls();
        crate::meta::touch_ex_tls();
        crate::env::touch_tls();
        crate::elab::stx_tmpl::touch_tls();
        lean_rt::obj::freeze_tls_for_fork();
        lean_rt::view::init_layouts();
        leap_sys::allocator::collect(true);
        if leap_sys::write_watch::enabled() {
            lean_rt::ensure_segv_handler();
        }
        if leap_sys::write_watch::mode().watch_zygote() {
            leap_sys::write_watch::before_fork();
        }
        leap_sys::allocator::freeze_base();
        crate::shared::set_zygote_mode(true);
        lean_rt::obj::after_base_freeze();
        if let Some(kernel) = cx.e.m.kernel.as_mut() {
            let _priv = leap_sys::allocator::enter_zygote_private();
            kernel.reallocate_buffers();
        }
        {
            let p0 = leap_sys::allocator::pub_used_bytes();
            let _shared = leap_sys::allocator::enter_zygote_shared();
            let _ow = leap_sys::allocator::enter_pub_owner(leap_sys::allocator::PUB_OWNER_FREEZE_BASE);
            cx.e.layer_for_zygote();
            cx.e.m.layer_for_zygote();
            cx.e.m.info.freeze_base();
            crate::env::reseat_artifact_table();
            cx.e.m.env.layer_for_lane();
            if let Some(m) = cx.e.m.modules.as_mut() {
                m.layer_for_lane();
            }
            cx.export.layer_for_lane();
            cx.ps.init_builtins(&mut cx.e.m.st.names);
            cx.ps.rebox_for_lane();
            cx.ps.freeze_base();
            crate::parse::tokens::TokenStr::layer_for_lane();
            crate::elab::hygiene::layer_for_lane();
            crate::elab::stx_tmpl::layer_for_lane();
            crate::elab::lean_meta::layer_for_zygote(&mut cx.e);
            cx.artifacts.freeze_for_fork();
            cx.renamed.freeze_base();
            if leap_sys::allocator::pub_trace() {
                let p1 = leap_sys::allocator::pub_used_bytes();
                eprintln!("[pub-arena] freeze_base +{:.2} MiB (total {:.2} MiB)", (p1 - p0) as f64 / (1024.0 * 1024.0), p1 as f64 / (1024.0 * 1024.0));
            }
        }
    }

    pub(super) fn build_image_caches(&mut self) {
        crate::elab::lean_meta::build_image_caches(&mut self.cx.e);
        crate::elab::lean_meta::assert_initializers_pending(&mut self.cx.e);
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
            let pairs: Vec<_> = ready.iter().zip(&imports).collect();
            let lookup = |&(&k, imports): &(&usize, &Vec<(usize, Option<crate::artifact::Hash>)>)| {
                let module = module_keys[k].as_ref().expect("a selected module's module key");
                let artifact = |j| imports.iter().find(|&&(i, _)| i == j).and_then(|&(_, hash)| hash);
                super::driver::cache_key(layout, module, c.set_hashes, k, artifact).and_then(|key| c.cache.lookup(&key, &layout.files[k]))
                    .filter(|entry| !c.leap_only || super::user_cache::leap_built(c.cache, entry))
            };
            let entries = if pairs.len() <= 8 || leap_sys::allocator::base_frozen() {
                pairs.iter().map(lookup).collect()
            } else {
                super::par::map(&pairs, lookup)
            };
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
            let p0 = leap_sys::allocator::pub_used_bytes();
            let install = {
                let _shared = leap_sys::allocator::enter_zygote_shared();
                crate::elab::lean_meta::rebox_for_epoch::<crate::meta::Meta>();
                self.stripe.install_checked(self.cx, self.layout, k, &row, self.held, self.needs_verify[k], cache_store)
            };
            if leap_sys::allocator::pub_trace() {
                let p1 = leap_sys::allocator::pub_used_bytes();
                if p1 > p0 + 64 * 1024 {
                    eprintln!("[pub-arena] install({}) +{:.2} MiB", self.layout.names[k], (p1 - p0) as f64 / (1024.0 * 1024.0));
                }
            }
            if install == Install::Stale {
                self.stripe.unpublish(k);
                self.lane.withdraw(k);
                continue;
            }
            if install == Install::Installed {
                let m = &self.layout.names[k];
                // Its parser entries, read once here for the processes forked next.
                {
                    let p0 = leap_sys::allocator::pub_used_bytes();
                    let _shared = leap_sys::allocator::enter_zygote_shared();
                    let _ow = leap_sys::allocator::enter_pub_owner(leap_sys::allocator::PUB_OWNER_COMPILE_MODULE);
                    self.cx.ps.ensure_epoch();
                    let boot = self.cx.parser_boot.as_deref().map(|(ex, env)| (ex, env));
                    let mut src = crate::parse::parsers::Src::new(&mut self.cx.e, boot);
                    self.ps_dirty |= self.cx.ps.compile_module(&mut src, &self.cx.export, m);
                    if leap_sys::allocator::pub_trace() {
                        let p1 = leap_sys::allocator::pub_used_bytes();
                        if p1 > p0 + 64 * 1024 {
                            eprintln!("[pub-arena] compile_module({m}) +{:.2} MiB", (p1 - p0) as f64 / (1024.0 * 1024.0));
                        }
                    }
                }
                if let Some(trace) = &mut self.trace {
                    let unit = serde_json::json!({"unit": format!("{m}/restore"), "module": m, "stage": "restore",
                        "instructions": crate::instr::count_with_workers() - start.0, "cycles": crate::instr::cycles_with_workers() - start.1,
                        "after": [format!("{m}/write")], "resource": "zygote"});
                    std::io::Write::write_all(trace, format!("{unit}\n").as_bytes()).expect("write the zygote's trace");
                }
                installed = true;
                self.installed_count += 1;
                self.info_dirty = true;
                self.fork_dirty = true;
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
        if installed {
            if !leap_sys::allocator::threads_mode() {
                self.cx.e.m.st.ex.release_file_pages();
            }
            self.restage_kernel(remaining);
            if remaining > 1 {
                if !leap_sys::allocator::threads_mode() {
                    restaged_heap |= self.restage_simp();
                    restaged_heap |= self.restage_inst();
                } else {
                    restaged_heap |= self.restage_simp_sync();
                    restaged_heap |= self.restage_inst_sync();
                }
            }
        }
        if self.info_dirty {
            let _shared = leap_sys::allocator::enter_zygote_shared();
            let _ow = leap_sys::allocator::enter_pub_owner(leap_sys::allocator::PUB_OWNER_INFO_PREPARE);
            self.cx.e.m.info.prepare_for_fork(&self.cx.e.m.st.names);
            self.info_dirty = false;
        }
        if installed && leap_sys::allocator::threads_mode() {
            if self.installed_count / 128 > installed_before / 128 {
                crate::elab::lean_meta::release_image_pages(&mut self.cx.e);
                let _ = crate::env::release_zygote_const_pack_pages();
                self.cx.e.m.st.ex.release_file_pages();
                self.cx.e.m.env.release_mapped_pages();
                leap_sys::mmap::release_shared_file_slice_pages();
                lean_rt::region::release_shared_region_pages();
                leap_sys::mmap::drain_retired_restage_mmaps();
                lean_rt::obj::release_unused_priv_small_objects();
                if !restaged_heap {
                    crate::elab::return_freed_memory();
                }
            } else if self.installed_count / 16 > installed_before / 16 {
                crate::elab::lean_meta::release_region_pack_pages();
                let _ = crate::env::release_zygote_const_pack_pages();
                self.cx.e.m.st.ex.release_file_pages();
                leap_sys::mmap::release_shared_file_slice_pages();
                leap_sys::mmap::drain_retired_restage_mmaps();
            }
        } else if installed {
            // Lanes: the zygote's file pages every 64 installs, freed heap memory every 200.
            if self.installed_count / 64 > installed_before / 64 {
                crate::elab::lean_meta::release_image_pages(&mut self.cx.e);
                self.cx.e.m.st.ex.release_file_pages();
                self.cx.e.m.env.release_mapped_pages();
            }
            if self.installed_count / 200 > installed_before / 200 && !restaged_heap {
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
                let tail: Vec<_> = self.cx.e.m.kernel_replayed[pending.snapshot_replayed_len..].to_vec();
                let restage_tail: Vec<_> = tail.iter().map(|(m, at, fc, _)| (m.clone(), at.clone(), *fc)).collect();
                let res = self.cx.e.m.kernel.as_mut()
                    .expect("live kernel worker during restage")
                    .restage(&pending.image, pending.snapshot_sections, &restage_tail);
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
            }
        }
        if let Some(pending) = &self.pending_simp_restage
            && let Ok(Some(status)) = leap_sys::process::try_wait(pending.pid)
        {
            let pending = self.pending_simp_restage.take().unwrap();
            if libc::WIFEXITED(status) && libc::WEXITSTATUS(status) == 0 && pending.path.exists() {
                {
                    let _shared = leap_sys::allocator::enter_zygote_shared();
                    let _ow = leap_sys::allocator::zygote_routing().then(|| leap_sys::allocator::enter_pub_owner(leap_sys::allocator::PUB_OWNER_INFO_PREPARE));
                    self.cx.e.m.info.finish_async_restage_simp(&pending.path);
                }
                self.fork_dirty = true;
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
                {
                    let _shared = leap_sys::allocator::enter_zygote_shared();
                    let _ow = leap_sys::allocator::zygote_routing().then(|| leap_sys::allocator::enter_pub_owner(leap_sys::allocator::PUB_OWNER_INFO_PREPARE));
                    self.cx.e.m.clear_zygote_inst_trie_refs();
                    self.cx.e.m.info.finish_async_restage_inst(&pending.path);
                    self.cx.e.m.initialize_instance_view();
                }
                {
                    let _priv = leap_sys::allocator::enter_zygote_private();
                    self.cx.e.reset();
                }
                self.fork_dirty = true;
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

    /// Synchronous `simp_sets` restage for threaded builds (no `fork()` helper).
    fn restage_simp_sync(&mut self) -> bool {
        let added = self.cx.e.m.info.added_simp_thms();
        if added < simp_restage_threshold() { return false; }
        self.simp_restages += 1;
        let number = self.simp_restages;
        let path = {
            let _shared = leap_sys::allocator::enter_zygote_shared();
            self.root.join(format!("simp-{number}.bin"))
        };
        let start = (crate::instr::count_with_workers(), crate::instr::cycles_with_workers());
        match self.cx.e.m.info.write_restage_simp(&path) {
            Ok(flushed) if flushed > 0 => {
                {
                    let _shared = leap_sys::allocator::enter_zygote_shared();
                    let _ow = leap_sys::allocator::zygote_routing().then(|| leap_sys::allocator::enter_pub_owner(leap_sys::allocator::PUB_OWNER_INFO_PREPARE));
                    self.cx.e.m.info.finish_async_restage_simp(&path);
                }
                self.fork_dirty = true;
                if let Some(old) = self.last_simp_file.replace(path) {
                    let _ = fs::remove_file(old);
                }
                if let Some(trace) = &mut self.trace {
                    let unit = serde_json::json!({"unit": format!("simp-restage-{number}"), "module": null, "stage": "restore",
                        "instructions": crate::instr::count_with_workers() - start.0, "cycles": crate::instr::cycles_with_workers() - start.1,
                        "after": [], "resource": "zygote"});
                    std::io::Write::write_all(trace, format!("{unit}\n").as_bytes()).expect("write the zygote's trace");
                }
                eprintln!("simp restage {number}: flushed {flushed} added simp theorems to flat file");
                true
            }
            Ok(_) => false,
            Err(e) => { eprintln!("simp restage {number} skipped: {e}"); false }
        }
    }

    /// Synchronous `inst_trie` restage (initial before first dispatch, or in threaded builds without `fork()`).
    fn restage_inst_sync(&mut self) -> bool {
        let added = self.cx.e.m.info.added_inst_trie_nodes();
        if added < inst_restage_threshold() { return false; }
        self.inst_restages += 1;
        let number = self.inst_restages;
        let path = {
            let _shared = leap_sys::allocator::enter_zygote_shared();
            self.root.join(format!("inst-{number}.bin"))
        };
        let start = (crate::instr::count_with_workers(), crate::instr::cycles_with_workers());
        match self.cx.e.m.info.write_restage_inst(&path) {
            Ok(flushed) if flushed > 0 => {
                {
                    let _shared = leap_sys::allocator::enter_zygote_shared();
                    let _ow = leap_sys::allocator::zygote_routing().then(|| leap_sys::allocator::enter_pub_owner(leap_sys::allocator::PUB_OWNER_INFO_PREPARE));
                    self.cx.e.m.clear_zygote_inst_trie_refs();
                    self.cx.e.m.info.finish_async_restage_inst(&path);
                    self.cx.e.m.initialize_instance_view();
                    self.cx.e.reset();
                }
                self.fork_dirty = true;
                if !leap_sys::allocator::threads_mode() {
                    crate::elab::return_freed_memory();
                }
                if let Some(old) = self.last_inst_file.replace(path) {
                    let _ = fs::remove_file(old);
                }
                if let Some(trace) = &mut self.trace {
                    let unit = serde_json::json!({"unit": format!("inst-restage-{number}"), "module": null, "stage": "restore",
                        "instructions": crate::instr::count_with_workers() - start.0, "cycles": crate::instr::cycles_with_workers() - start.1,
                        "after": [], "resource": "zygote"});
                    std::io::Write::write_all(trace, format!("{unit}\n").as_bytes()).expect("write the zygote's trace");
                }
                eprintln!("inst restage {number}: flushed {flushed} overlay instance-trie nodes to flat file");
                true
            }
            Ok(_) => false,
            Err(e) => { eprintln!("inst restage {number} skipped: {e}"); false }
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
        let path = {
            let _shared = leap_sys::allocator::enter_zygote_shared();
            self.root.join(format!("simp-{number}.bin"))
        };
        let start = (crate::instr::count_with_workers(), crate::instr::cycles_with_workers());
        {
            let _shared = leap_sys::allocator::enter_zygote_shared();
            self.cx.e.m.info.begin_async_restage_simp();
        }
        self.freeze_for_fork();
        let watch_on = leap_sys::write_watch::enabled();
        let attempt_id = if watch_on { leap_sys::write_watch::next_attempt_id() } else { 0 };
        let mut watch_log_buf = [0u8; 4096];
        let mut watch_log_len = 0usize;
        let mut label_buf = [0u8; 64];
        let mut label_len = 0usize;
        if watch_on {
            use std::os::unix::ffi::OsStrExt;
            let wlog = self.root.join("write-watch-zygote.jsonl");
            let lb = format!("helper:simp-restage-{number}");
            leap_sys::write_watch::log_dispatch(&wlog, attempt_id, 0, &lb);
            let wb = wlog.as_os_str().as_bytes();
            assert!(wb.len() <= watch_log_buf.len(), "watch log path exceeds stack buffer");
            watch_log_buf[..wb.len()].copy_from_slice(wb);
            watch_log_len = wb.len();
            assert!(lb.len() <= label_buf.len(), "helper label exceeds stack buffer");
            label_buf[..lb.len()].copy_from_slice(lb.as_bytes());
            label_len = lb.len();
        }
        leap_sys::allocator::before_fork();
        // The helper maps what the zygote made so far, as a lane does: the zygote seals it as for a lane's fork.
        super::recovery::seal_zygote_for_fork();
        match leap_sys::process::fork_child_pidfd("simp-restage") {
            Ok(None) => {
                leap_sys::write_watch::in_child_reset(attempt_id);
                leap_sys::write_watch::arm_lane();
                crate::kernel::worker::allocator_after_fork();
                crate::shared::set_zygote_mode(false);
                crate::build::recovery::yield_to_zygote();
                leap_sys::write_watch::set_phase(1);
                let code = match self.cx.e.m.info.write_restage_simp(&path) {
                    Ok(_) => 0,
                    Err(e) => { eprintln!("simp restage {number} helper failed: {e}"); 1 }
                };
                leap_sys::write_watch::set_phase(2);
                if watch_on && leap_sys::write_watch::mode().watch_lane() {
                    use std::os::unix::ffi::OsStrExt;
                    let wlog = std::path::Path::new(std::ffi::OsStr::from_bytes(&watch_log_buf[..watch_log_len]));
                    let lb = std::str::from_utf8(&label_buf[..label_len]).unwrap_or("helper:simp-restage");
                    leap_sys::write_watch::finish_and_append_jsonl(wlog, "helper", lb, if code == 0 { "normal" } else { "error" });
                }
                leap_sys::process::exit_now(code);
            }
            Ok(Some((pid, pidfd))) => {
                super::recovery::zygote_after_fork_parent();
                self.pending_simp_restage = Some(PendingFileRestage { number, path, flushed: added, pid, pidfd, start });
                false
            }
            Err(e) => {
                super::recovery::zygote_after_fork_parent();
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
        let path = {
            let _shared = leap_sys::allocator::enter_zygote_shared();
            self.root.join(format!("inst-{number}.bin"))
        };
        let start = (crate::instr::count_with_workers(), crate::instr::cycles_with_workers());
        {
            let _shared = leap_sys::allocator::enter_zygote_shared();
            self.cx.e.m.info.begin_async_restage_inst();
        }
        self.freeze_for_fork();
        let watch_on = leap_sys::write_watch::enabled();
        let attempt_id = if watch_on { leap_sys::write_watch::next_attempt_id() } else { 0 };
        let mut watch_log_buf = [0u8; 4096];
        let mut watch_log_len = 0usize;
        let mut label_buf = [0u8; 64];
        let mut label_len = 0usize;
        if watch_on {
            use std::os::unix::ffi::OsStrExt;
            let wlog = self.root.join("write-watch-zygote.jsonl");
            let lb = format!("helper:inst-restage-{number}");
            leap_sys::write_watch::log_dispatch(&wlog, attempt_id, 0, &lb);
            let wb = wlog.as_os_str().as_bytes();
            assert!(wb.len() <= watch_log_buf.len(), "watch log path exceeds stack buffer");
            watch_log_buf[..wb.len()].copy_from_slice(wb);
            watch_log_len = wb.len();
            assert!(lb.len() <= label_buf.len(), "helper label exceeds stack buffer");
            label_buf[..lb.len()].copy_from_slice(lb.as_bytes());
            label_len = lb.len();
        }
        leap_sys::allocator::before_fork();
        // The helper maps what the zygote made so far, as a lane does: the zygote seals it as for a lane's fork.
        super::recovery::seal_zygote_for_fork();
        match leap_sys::process::fork_child_pidfd("inst-restage") {
            Ok(None) => {
                leap_sys::write_watch::in_child_reset(attempt_id);
                leap_sys::write_watch::arm_lane();
                crate::kernel::worker::allocator_after_fork();
                crate::shared::set_zygote_mode(false);
                crate::build::recovery::yield_to_zygote();
                leap_sys::write_watch::set_phase(1);
                let code = match self.cx.e.m.info.write_restage_inst(&path) {
                    Ok(_) => 0,
                    Err(e) => { eprintln!("inst restage {number} helper failed: {e}"); 1 }
                };
                leap_sys::write_watch::set_phase(2);
                if watch_on && leap_sys::write_watch::mode().watch_lane() {
                    use std::os::unix::ffi::OsStrExt;
                    let wlog = std::path::Path::new(std::ffi::OsStr::from_bytes(&watch_log_buf[..watch_log_len]));
                    let lb = std::str::from_utf8(&label_buf[..label_len]).unwrap_or("helper:inst-restage");
                    leap_sys::write_watch::finish_and_append_jsonl(wlog, "helper", lb, if code == 0 { "normal" } else { "error" });
                }
                leap_sys::process::exit_now(code);
            }
            Ok(Some((pid, pidfd))) => {
                super::recovery::zygote_after_fork_parent();
                self.pending_inst_restage = Some(PendingFileRestage { number, path, flushed: added, pid, pidfd, start });
                false
            }
            Err(e) => {
                super::recovery::zygote_after_fork_parent();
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
            let _shared = leap_sys::allocator::enter_zygote_shared();
            crate::elab::lean_meta::rebox_for_epoch::<crate::meta::Meta>();
            self.cx.ps.ensure_epoch();
            let boot = self.cx.parser_boot.as_deref().map(|(ex, env)| (ex, env));
            let mut src = crate::parse::parsers::Src::new(&mut self.cx.e, boot);
            read += self.cx.ps.read_reported(&mut src, &report);
        }
        if read > 0 {
            self.ps_dirty = true;
            self.fork_dirty = true;
            eprintln!("[learned] {read} parser declarations read");
        }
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
        let p0 = leap_sys::allocator::pub_used_bytes();
        let (added, prepared, resolved) = {
            if leap_sys::allocator::zygote_routing() {
                let _shared = leap_sys::allocator::enter_zygote_shared();
                let _ow = leap_sys::allocator::enter_pub_owner(leap_sys::allocator::PUB_OWNER_FORK_SEAL);
                self.cx.e.m.info.freeze_for_share();
                if let Some(m) = self.cx.e.m.modules.as_mut() { m.freeze_incremental(); }
                self.cx.e.m.env.freeze_incremental();
                self.cx.e.m.xcands.freeze_incremental();
                self.cx.e.m.xcache.freeze_incremental();
            }
            let _priv = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_private);
            let _ow = leap_sys::allocator::zygote_routing().then(|| leap_sys::allocator::enter_pub_owner(leap_sys::allocator::PUB_OWNER_ABSORB_LEARNED));
            crate::elab::lean_meta::rebox_for_epoch::<crate::meta::Meta>();
            let res = crate::elab::lean_meta::absorb_learned(&mut self.cx.e, &fresh_learned, &slots);
            lean_rt::obj::release_unused_priv_small_objects();
            res
        };
        if leap_sys::allocator::pub_trace() {
            let p1 = leap_sys::allocator::pub_used_bytes();
            if p1 > p0 + 64 * 1024 {
                eprintln!("[pub-arena] absorb_learned(prep={prepared}, slots={resolved}) +{:.2} MiB", (p1 - p0) as f64 / (1024.0 * 1024.0));
            }
        }
        if added > 0 || prepared > 0 || resolved > 0 || !fresh_learned.is_empty() {
            self.fork_dirty = true;
        }
        self.prepared_since_ir_release += prepared;
        if self.prepared_since_ir_release >= 64 {
            self.prepared_since_ir_release = 0;
            if !leap_sys::allocator::threads_mode() {
                crate::elab::lean_meta::release_ir_pages(&mut self.cx.e);
            }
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

    /// When this build completed a contiguous canonical-order dependency set (`layout.deps..dep_end`),
    /// finish installing any remaining leaf modules into the zygote's already-checked kernel and publish
    /// its `kernel.image` + `sections.bin` under the resulting dependency set's cache key so the subsequent
    /// project phase maps it directly instead of replaying every dependency section from scratch.
    pub(super) fn save_dependency_kernel_image(&mut self, set: &super::deps::DependencySet, cache_source: &Path, dep_end: usize) {
        if dep_end <= self.layout.deps || self.cx.e.m.kernel.is_none() { return; }
        if !(self.layout.deps..dep_end).all(|k| self.lane.selected[k])
            || !(dep_end..self.layout.names.len()).all(|k| !self.lane.selected[k])
        {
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
        let mut lease = super::cache::Lease::acquire(cache_source, &key);
        let store = self.stripe.artifacts();
        let mut failed: Option<String> = None;
        let res = lease.prepare_snapshot(|staging| {
            let installed: rustc_hash::FxHashSet<u32> = self.cx.e.m.kernel.as_ref()
                .expect("zygote kernel").installed_sections().iter().map(|&(k, _)| k).collect();
            #[derive(serde::Deserialize)]
            struct PartialAxiomsOnly {
                #[serde(default)]
                partial_axioms: Vec<serde_json::Value>,
            }
            for k in self.layout.deps..dep_end {
                if installed.contains(&(k as u32)) { continue; }
                let m = &self.layout.names[k];
                let hash = &dep_hashes[k - self.layout.deps];
                let artifact = match Artifact::open(&store, hash) {
                    Ok(a) => a,
                    Err(e) => { failed = Some(format!("{m}: {e}")); return; }
                };
                if self.cx.artifacts.kernel_hash(k).is_none() {
                    let mod_sec = match artifact.section(Section::Module) {
                        Ok(b) => b,
                        Err(e) => { failed = Some(format!("{m}: {e}")); return; }
                    };
                    let pa: PartialAxiomsOnly = match crate::json::from_slice_deep(mod_sec) {
                        Ok(pa) => pa,
                        Err(e) => { failed = Some(format!("{m}: {e}")); return; }
                    };
                    self.cx.artifacts.record_partial_axioms_json(k, &mut self.cx.e.m.st.names, &pa.partial_axioms);
                }
                let (offset, len, kernel_hash) = match artifact.place(Section::Kernel) {
                    Ok(p) => p,
                    Err(e) => { failed = Some(format!("{m}: {e}")); return; }
                };
                let from_cache = self.cached_from_user[k] && self.cache.is_some();
                let sec_path = if from_cache {
                    crate::artifact::path(self.cache.as_ref().unwrap().cache.store(), hash)
                } else {
                    artifact.path.clone()
                };
                let at = crate::kernel::worker::SectionAt {
                    path: sec_path, offset: offset as u64, len: len as u64, hash: kernel_hash,
                };
                let modules = self.cx.e.m.modules.as_ref().expect("the build's modules");
                let native = self.cx.artifacts.native(k, modules);
                if let Err(e) = self.cx.e.m.with_live_kernel(|kernel| {
                    if from_cache {
                        kernel.import_cached_section(native.clone(), at.clone())
                    } else {
                        kernel.import_section(native.clone(), at.clone())
                    }
                })
                    .expect("zygote kernel")
                {
                    failed = Some(format!("{m}: {e}"));
                    return;
                }
                self.cx.artifacts.set_kernel(k, kernel_hash);
            }
            let kernel = self.cx.e.m.kernel.as_mut().expect("zygote kernel");
            if kernel.installed_sections().len() != dep_end {
                failed = Some(format!("expected {dep_end} installed kernel sections, found {}", kernel.installed_sections().len()));
                return;
            }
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
                leap_sys::allocator::read_dir_names(&dir).map_or_else(|_| Vec::new(), |names| names.into_iter().map(|n| dir.join(n)).collect())
            };
            if !files.is_empty() && self.remaining_unpublished() > 1 {
                self.absorb_learned(&files);
                self.absorb_parser_reports(&files);
            }
        }
        if self.info_dirty {
            let _shared = leap_sys::allocator::enter_zygote_shared();
            let _ow = leap_sys::allocator::enter_pub_owner(leap_sys::allocator::PUB_OWNER_INFO_PREPARE);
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

    /// The build context and the held modules, as the publisher seals them for a module thread.
    pub(super) fn sealed_state(&mut self) -> (&mut Cx, &Held) {
        (self.cx, self.held)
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
        loop {
            let settled = &self.settled;
            let Some(k) = self.lane.best(&self.stripe, |j| settled[j]).0 else { return false };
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
        std::mem::forget(std::mem::take(&mut self.cx.e.m.kernel_lane_extra));
        self.kernels += 1;
        let name = format!("leap-kernel-{}-{lane}-{}", std::process::id(), self.kernels);
        let (session, frozen_count) = self.cx.e.m.with_live_kernel(|kernel| kernel.fork_async(&name))?
            .unwrap_or_else(|e| panic!("open a kernel session for lane {lane}: {e}"));
        if frozen_count < self.cx.e.m.kernel_replayed.len()
            && let Some(module_k) = self.lane_module[lane]
        {
            // Because `kernel_replayed[..frozen_count]` is downward-closed under imports, every transitive import of
            // `module_k` in `kernel_replayed[frozen_count..]` is reachable from `module_k` within that tail alone.
            let tail = &mut self.cx.e.m.kernel_replayed[frozen_count..];
            let tail_set: rustc_hash::FxHashSet<usize> = tail.iter().map(|(n, _, _, _)| n.index as usize).collect();
            let mut needed = rustc_hash::FxHashSet::default();
            let mut stack: Vec<usize> = self.lane.imports[module_k].iter().copied().filter(|j| tail_set.contains(j)).collect();
            while let Some(j) = stack.pop() {
                if needed.insert(j as u32) {
                    for &dep in &self.lane.imports[j] {
                        if tail_set.contains(&dep) && !needed.contains(&(dep as u32)) {
                            stack.push(dep);
                        }
                    }
                }
            }
            if !needed.is_empty() {
                let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
                for (native, at, from_cache, published) in tail.iter_mut() {
                    if needed.contains(&native.index) {
                        let k = native.index as usize;
                        let entry = *published.get_or_insert_with(|| {
                            Box::leak(Box::new((k, at.clone(), *from_cache)))
                        });
                        self.cx.e.m.kernel_lane_extra.push(entry);
                    }
                }
            }
        }
        Some((name, session))
    }

    pub(super) fn clear_kernel_lane_extra(&mut self) {
        std::mem::forget(std::mem::take(&mut self.cx.e.m.kernel_lane_extra));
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
    let n = layout.names.len();
    let mut valid: Vec<Option<(crate::artifact::Hash, bool)>> = vec![None; n];
    let mut withdrawn = vec![false; n];
    // Why each withdrawn checkpoint is not this build's, by reason, and the first module of each reason.
    let mut reasons: std::collections::BTreeMap<&'static str, (usize, String)> = Default::default();
    for k in layout.deps..n {
        if !selected[k] || !stripe.published(k) { continue; }
        let row = stripe.load(k, false).expect("a published module's checkpoint");
        let Some(hex) = row["artifact"].as_str() else { continue };
        let hash = crate::artifact::of_hex(hex).expect("an artifact hash");
        let manifest = cx.artifacts.manifest_of(k, |j| valid[j]);
        let stale: Result<bool, &'static str> = match (&manifest, Artifact::open(&cx.artifacts.dir, &hash)) {
            (Err(j), _) if withdrawn[*j] => Err("imports a module withdrawn"),
            (_, Err(_)) => Err("no artifact in the store"),
            (manifest, Ok(artifact)) => {
                let expected = cx.artifacts.header(k, artifact.header.origin);
                if artifact.verify().is_err() { Err("artifact does not verify") }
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
            match self.best(stripe, |_| true) {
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
    /// `settled`; and whether any selected module this lane does not hold is unpublished.
    fn best(&mut self, stripe: &Stripe, settled: impl Fn(usize) -> bool) -> (Option<usize>, bool) {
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
            if best.is_none_or(|b| self.priority[k] > self.priority[b]) { best = Some(k); }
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
        for name in leap_sys::allocator::read_dir_names(&stripe.dir).expect("the checkpoint directory") {
            self.note(name.as_bytes());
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

#[cfg(test)]
mod tests {
    use super::*;

    /// In a frozen zygote, a change of one module's flags in a new epoch copies the chunk table and one chunk, however
    /// many chunks earlier epochs changed: the publish arena grows by about `2·√(24·n)` bytes an epoch.
    #[test]
    fn held_copies_one_chunk_and_the_table_an_epoch() {
        match leap_sys::process::fork_process().unwrap() {
            Some(pid) => assert_eq!(leap_sys::process::wait(pid), Ok(0), "the zygote model failed (its panic above)"),
            None => {
                let passed = std::panic::catch_unwind(held_epoch_model).is_ok();
                leap_sys::process::exit_now(if passed { 0 } else { 1 })
            }
        }
    }

    fn held_epoch_model() {
        let n = 9_031;
        leap_sys::allocator::freeze_base();
        crate::shared::set_zygote_mode(true);
        let _publish = leap_sys::allocator::enter_zygote_shared();
        let mut held = Held::new(n);
        held.freeze_for_fork();
        let chunks = n.div_ceil(held.chunk);
        // Every chunk changed, each in an epoch of its own.
        for c in 0..chunks {
            leap_sys::allocator::seal_publish_for_fork();
            held.set_installed(c * held.chunk, false, false);
        }
        let bound = chunks * std::mem::size_of::<crate::shared::Shared<Vec<u8>>>() + held.chunk + 256;
        for k in [1, n / 2 + 1, n - 1] {
            leap_sys::allocator::seal_publish_for_fork();
            let before = leap_sys::allocator::pub_used_bytes();
            held.set_installed(k, true, false);
            let copied = leap_sys::allocator::pub_used_bytes() - before;
            assert!(copied <= bound, "module {k}: {copied} bytes in an epoch, over {bound}");
            assert!(held.present(k) && held.on_stand_ins(k) && !held.stand_in(k));
        }
        for c in 0..chunks {
            assert!(held.present(c * held.chunk), "chunk {c} keeps its change");
        }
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
        assert_eq!(lane.best(&other, |_| true).0, Some(0));
        assert!(other.claim(0));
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
