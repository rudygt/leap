//! Native code compiled from IR ahead of time (`lean-native`), loaded next to the interpreter.
//!
//! A built library is a shared object holding the native code of modules, each described by a [`Desc`]. Native code
//! keeps the object model and calling conventions of `INTERFACE.md`: every value is a word, a function takes its
//! arguments as its IR declaration says. It reaches the runtime through a [`NativeCtx`] it is passed as its first
//! argument: the entry points of the runtime it needs out of line (calls of functions without native code, closure
//! application, allocation, release, external objects), and per module a table, made when the module's code first
//! runs:
//!
//! - for each callee (a slot), the native code to call (the callee's own, or the module's stub for slot `k`, which
//!   calls it through [`Rt::call`]), its function id, and a constant's cached value (or for a stub, whether it ran:
//!   the externs native code calls are those it reaches, `Rt::externs_reached`). A slot starts pointing at its stub,
//!   and is resolved on its first use from the callee name the code passes;
//! - the module's string and big-number literals, as persistent objects.
//!
//! A function gets native code only when it runs from its IR (not a primitive, not replaced by the host) and its
//! signature is the one compiled, and only from a module whose image is the one compiled. A trap in native code
//! (a failure of the runtime, never a Lean exception) sets `trapped`; native code returns at once after any call
//! that set it, and the interpreter's entry turns it back into the [`Trap`].
#![deny(unsafe_code)]
use crate::interp::{Host, Kind, Rt, Trap};
use crate::obj::*;
use std::hash::BuildHasher;

mod abi;
pub use abi::*;

/// The most modules native code is loaded for in one process.
const MAX_MODULES: usize = 1 << 14;


/// The hash of a module's IR image: its `.ir` and `.ir.sig`, or its `.olean` for a module outside the module system
/// (`path` without extension, as [`crate::images::Module::path`]).
pub fn image_hash(path: &std::path::Path) -> std::io::Result<[u8; 32]> {
    let mut h = blake3::Hasher::new();
    let parts: &[&str] = if path.with_extension("ir").exists() { &["ir", "ir.sig"] } else { &["olean"] };
    for ext in parts {
        h.update_reader(std::fs::File::open(path.with_extension(ext))?)?;
    }
    Ok(*h.finalize().as_bytes())
}

/// Image hashes by the identity of their files, kept in a file so that a process hashes only the images that changed.
pub struct HashCache {
    file: std::path::PathBuf,
    known: rustc_hash::FxHashMap<String, (String, [u8; 32])>,
    added: bool,
}

impl HashCache {
    pub fn open(file: std::path::PathBuf) -> HashCache {
        let mut known = rustc_hash::FxHashMap::default();
        for l in std::fs::read_to_string(&file).unwrap_or_default().lines() {
            let mut it = l.splitn(3, ' ');
            if let (Some(id), Some(h), Some(p)) = (it.next(), it.next(), it.next())
                && let Some(h) = unhex(h)
            {
                known.insert(p.to_string(), (id.to_string(), h));
            }
        }
        HashCache { file, known, added: false }
    }

    /// [`image_hash`] of the image at `path`.
    pub fn hash(&mut self, path: &std::path::Path) -> std::io::Result<[u8; 32]> {
        let parts: &[&str] = if path.with_extension("ir").exists() { &["ir", "ir.sig"] } else { &["olean"] };
        let mut id = String::new();
        for ext in parts {
            let m = std::fs::metadata(path.with_extension(ext))?;
            id += &hex(&crate::region::file_identity(&m));
        }
        let key = path.display().to_string();
        if let Some((known, h)) = self.known.get(&key)
            && *known == id
        {
            return Ok(*h);
        }
        let h = image_hash(path)?;
        self.known.insert(key, (id, h));
        self.added = true;
        Ok(h)
    }

    /// The hash of the content of the file at `path`, such as an executable's.
    pub fn file(&mut self, path: &std::path::Path) -> std::io::Result<[u8; 32]> {
        let id = hex(&crate::region::file_identity(&std::fs::metadata(path)?));
        let key = path.display().to_string();
        if let Some((known, h)) = self.known.get(&key)
            && *known == id
        {
            return Ok(*h);
        }
        let mut h = blake3::Hasher::new();
        h.update_reader(std::fs::File::open(path)?)?;
        let h = *h.finalize().as_bytes();
        self.known.insert(key, (id, h));
        self.added = true;
        Ok(h)
    }

    /// Write the hashes computed, replacing the file.
    pub fn save(&self) {
        if !self.added { return; }
        let mut out = String::new();
        for (p, (id, h)) in &self.known {
            out += &format!("{id} {} {p}\n", hex(h));
        }
        let tmp = self.file.with_extension(format!("tmp{}", std::process::id()));
        if std::fs::write(&tmp, out).is_ok() {
            let _ = std::fs::rename(&tmp, &self.file);
        }
    }
}

/// `b` in lowercase hexadecimal.
pub fn hex(b: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut s = Vec::with_capacity(2 * b.len());
    for &x in b {
        s.push(DIGITS[(x >> 4) as usize]);
        s.push(DIGITS[(x & 15) as usize]);
    }
    String::from_utf8(s).unwrap()
}

fn unhex(s: &str) -> Option<[u8; 32]> {
    let mut h = [0u8; 32];
    if s.len() != 64 { return None; }
    for (i, b) in h.iter_mut().enumerate() {
        *b = u8::from_str_radix(s.get(2 * i..2 * i + 2)?, 16).ok()?;
    }
    Some(h)
}

/// The process's dense module indices, by immutable library descriptor address.
static MODULES: std::sync::Mutex<rustc_hash::FxHashMap<usize, u64>> =
    std::sync::Mutex::new(rustc_hash::FxHashMap::with_hasher(rustc_hash::FxBuildHasher));

fn module_index(d: LoadedDesc) -> u64 {
    let _host = leap_sys::allocator::enter_process_heap();
    let mut modules = MODULES.lock().unwrap();
    let next = modules.len();
    *modules.entry(d.addr()).or_insert_with(|| {
        assert!(next < MAX_MODULES, "too many native modules");
        let index = next as u64;
        d.set_index(index);
        index
    })
}

/// A loaded module: its descriptor, where its IR image is mapped, its table (made when the module loads, so native code
/// reads it without a check), and its library and position in the library's index.
struct Module {
    desc: LoadedDesc,
    begin: usize,
    table: Box<[u64]>,
    library: usize,
    position: usize,
    index: u64,
}

/// A loaded library and the callees of its slots that earlier runs under the same function directory resolved to
/// imported functions (`Rt::directory_key`), by module position: each slot's function plus one, 0 for none. A module's
/// table starts with them resolved, so that a run looks up only the slots no earlier run used.
struct Library {
    path: std::path::PathBuf,
    /// The number of slots of each of its modules, by position.
    nslots: Vec<usize>,
    resolved: Vec<Box<[u32]>>,
}

/// Where the slots of library `lib` resolved under function directory `key` are kept.
fn resolved_path(lib: &std::path::Path, key: &blake3::Hash) -> std::path::PathBuf {
    let mut name = lib.file_name().expect("a library file").to_os_string();
    name.push(format!(".slots-{}", hex(&key.as_bytes()[..16])));
    lib.with_file_name(name)
}

/// The resolved slots kept at `path`, when they are intact and of a library with modules of `nslots` slots (none kept
/// for a module whose list is empty).
fn read_resolved(path: &std::path::Path, nslots: &[usize]) -> Option<Vec<Box<[u32]>>> {
    let bytes = std::fs::read(path).ok()?;
    let (checksum, payload) = bytes.split_at_checked(32)?;
    if checksum != blake3::hash(payload).as_bytes() { return None; }
    let resolved: Vec<Box<[u32]>> = bincode::deserialize(payload).ok()?;
    (resolved.len() == nslots.len() && resolved.iter().zip(nslots).all(|(r, &n)| r.is_empty() || r.len() == n)).then_some(resolved)
}

/// A per-module native slot table in a layered `State`: `Open` while writable in the current epoch,
/// sealed to `Frozen` before `fork()` so subsequent epochs share the slice without re-cloning.
enum SlotBuf {
    Frozen(&'static [u64]),
    Open(Box<[u64]>),
}

impl SlotBuf {
    #[inline]
    fn as_slice(&self) -> &[u64] {
        match self {
            SlotBuf::Frozen(r) => r,
            SlotBuf::Open(b) => b,
        }
    }

    fn clone_frozen(&self) -> Self {
        match self {
            SlotBuf::Frozen(r) => SlotBuf::Frozen(r),
            SlotBuf::Open(b) => SlotBuf::Open(b.clone()),
        }
    }
}

/// A runtime's native code: the context, the modules' tables and the trap native code raised.
pub struct State {
    pub ctx: std::rc::Rc<NativeCtx>,
    tables: std::rc::Rc<[std::cell::Cell<*mut u64>]>,
    /// The loaded libraries and modules, and the modules' position by module index.
    libraries: Vec<Library>,
    modules: Vec<Module>,
    by_index: rustc_hash::FxHashMap<u64, usize>,
    /// The modules by the address of their table, for the module of a slot.
    by_table: std::collections::BTreeMap<usize, usize>,
    pub trap: Option<Trap>,
    /// Native code of declarations the runtime has not added yet (a build module's, added on their first call), by
    /// the declaration's address: installed when `Rt::add_decl` adds it.
    pending: rustc_hash::FxHashMap<usize, (NativeFn, bool)>,
    /// The native code of a module compiled from its declarations whose function has no declaration yet, by function.
    pending_named: rustc_hash::FxHashMap<u32, (NativeFn, bool)>,
    /// The functions that run from IR, by the address of their declaration: a library's function is found from the
    /// declaration compiled, without reading the image. Seeded from the runtime's functions when the first library
    /// loads, then kept by `Rt::add_decl`; a function leaves it when it gets native code.
    by_decl: rustc_hash::FxHashMap<usize, u32>,
    /// Slots resolved during this process (`(slot_address, fn_id + 1)`), so `save_resolved_slots`
    /// only inspects newly resolved slots instead of scanning every loaded module's table.
    newly_resolved: Vec<(usize, u32)>,
    lane_mode: bool,
    inherited: Option<&'static State>,
    lane_tables: rustc_hash::FxHashMap<usize, SlotBuf>,
    lane_by_table: std::collections::BTreeMap<usize, usize>,
    /// Epoch when `Box<State>` and `ctx` were last copied into `PubBump`.
    ctx_epoch: u64,
    /// Epoch when `tables`/`ctx`/`lane_tables`/`lane_by_table` were last copied into `PubBump`.
    maps_epoch: u64,
    /// Per-module epoch when `lane_tables[m_idx]` was last copied into `PubBump` (allocated in `zygote_private`).
    table_epochs: rustc_hash::FxHashMap<usize, u64>,
    /// Module indices with an `Open` `SlotBuf` in the current publish epoch (allocated in `zygote_private`).
    open_tables: Vec<usize>,
    /// Zygote-private (`priv_arena`) buffer of learned call-slot resolutions per module, flushed
    /// into a fresh `pub_arena` copy of that module's table once a small batch collects or periodically.
    pending_slots: rustc_hash::FxHashMap<usize, Vec<(usize, u32)>>,
}

impl State {
    /// Native state over `inherited`, the state of the runtime this one's tables come from (a forked lane's parent's,
    /// or the publisher's as sealed): its slot tables are copied, its modules and libraries read through `inherited`.
    pub(crate) fn view(inherited: &'static State) -> State {
    let new_tables: std::rc::Rc<[std::cell::Cell<*mut u64>]> =
        inherited.tables.iter().map(|c| std::cell::Cell::new(c.get())).collect();
    let old_ctx = &*inherited.ctx;
    let new_ctx = std::rc::Rc::new(NativeCtx {
        trapped: std::cell::Cell::new(0),
        rt: std::cell::Cell::new(std::ptr::null_mut()),
        tables: new_tables.as_ptr() as *mut *mut u64,
        call: old_ctx.call,
        apply: old_ctx.apply,
        constant: old_ctx.constant,
        pap: old_ctx.pap,
        alloc_ctor: old_ctx.alloc_ctor,
        free: old_ctx.free,
        free_cell: old_ctx.free_cell,
        ext_tag: old_ctx.ext_tag,
        ext_proj: old_ctx.ext_proj,
        ext_sproj: old_ctx.ext_sproj,
        trap: old_ctx.trap,
        first: old_ctx.first,
        name_node: old_ctx.name_node,
        name_cmp: old_ctx.name_cmp,
        app_data: old_ctx.app_data,
        heads: small_lists().0,
        beats: small_lists().1,
        expr_app: old_ctx.expr_app,
        live: old_ctx.live,
        name_eq: old_ctx.name_eq,
        pop_check: old_ctx.pop_check,
        cell_context: std::cell::Cell::new(old_ctx.cell_context.get()),
        addr_uses: crate::obj::addr_uses_cell(),
        impure: crate::obj::impure_epoch_cell(),
    });
    State {
        ctx: new_ctx,
        tables: new_tables,
        libraries: Vec::new(),
        modules: Vec::new(),
        by_index: rustc_hash::FxHashMap::default(),
        by_table: std::collections::BTreeMap::new(),
        trap: None,
        pending: rustc_hash::FxHashMap::default(),
        pending_named: rustc_hash::FxHashMap::default(),
        by_decl: rustc_hash::FxHashMap::default(),
        newly_resolved: Vec::new(),
        lane_mode: true,
        inherited: Some(inherited),
        lane_tables: rustc_hash::FxHashMap::default(),
        lane_by_table: std::collections::BTreeMap::new(),
        ctx_epoch: leap_sys::allocator::publish_epoch(),
        maps_epoch: 0,
        table_epochs: rustc_hash::FxHashMap::default(),
        open_tables: Vec::new(),
        pending_slots: rustc_hash::FxHashMap::default(),
        }
    }
}

impl State {
    fn total_modules(&self) -> usize {
        self.inherited.map_or(0, State::total_modules) + self.modules.len()
    }

    fn total_libraries(&self) -> usize {
        self.inherited.map_or(0, State::total_libraries) + self.libraries.len()
    }

    #[inline]
    fn module(&self, idx: usize) -> &Module {
        let base_n = self.inherited.map_or(0, State::total_modules);
        if idx < base_n {
            self.inherited.unwrap().module(idx)
        } else {
            &self.modules[idx - base_n]
        }
    }

    #[inline]
    fn library(&self, idx: usize) -> &Library {
        let base_n = self.inherited.map_or(0, State::total_libraries);
        if idx < base_n {
            self.inherited.unwrap().library(idx)
        } else {
            &self.libraries[idx - base_n]
        }
    }

    fn current_table(&self, m_idx: usize) -> &[u64] {
        let mut cur = Some(self);
        while let Some(layer) = cur {
            if let Some(t) = layer.lane_tables.get(&m_idx) {
                return t.as_slice();
            }
            cur = layer.inherited;
        }
        &self.module(m_idx).table
    }

    fn has_index(&self, mi: u64) -> bool {
        let mut cur = Some(self);
        while let Some(layer) = cur {
            if layer.by_index.contains_key(&mi) { return true; }
            cur = layer.inherited;
        }
        false
    }

    fn get_inherited_pending_named(&self, f: u32) -> Option<(NativeFn, bool)> {
        let mut cur = self.inherited;
        while let Some(layer) = cur {
            if let Some(&v) = layer.pending_named.get(&f) { return Some(v); }
            cur = layer.inherited;
        }
        None
    }

    fn get_inherited_pending(&self, d_addr: usize) -> Option<(NativeFn, bool)> {
        let mut cur = self.inherited;
        while let Some(layer) = cur {
            if let Some(&v) = layer.pending.get(&d_addr) { return Some(v); }
            cur = layer.inherited;
        }
        None
    }

    fn get_inherited_by_decl(&self, d_addr: usize) -> Option<u32> {
        let mut cur = self.inherited;
        while let Some(layer) = cur {
            if let Some(&v) = layer.by_decl.get(&d_addr) { return Some(v); }
            cur = layer.inherited;
        }
        None
    }

    fn new<H: Host>() -> Box<State> {
        let tables: std::rc::Rc<[std::cell::Cell<*mut u64>]> =
            (0..MAX_MODULES).map(|_| std::cell::Cell::new(std::ptr::null_mut())).collect();
        let ctx = std::rc::Rc::new(NativeCtx {
            trapped: std::cell::Cell::new(0),
            rt: std::cell::Cell::new(std::ptr::null_mut()),
            tables: tables.as_ptr() as *mut *mut u64,
            call: n_call::<H>,
            apply: n_apply::<H>,
            constant: n_constant::<H>,
            pap: n_pap::<H>,
            alloc_ctor: n_alloc_ctor,
            free: n_free,
            free_cell: n_free_cell,
            ext_tag: n_ext_tag::<H>,
            ext_proj: n_ext_proj::<H>,
            ext_sproj: n_ext_sproj::<H>,
            trap: n_trap::<H>,
            first: n_first::<H>,
            name_node: n_name_node,
            name_cmp: n_name_cmp,
            app_data: n_app_data,
            heads: small_lists().0,
            beats: small_lists().1,
            expr_app: n_expr_app::<H>,
            live: n_live,
            name_eq: n_name_eq,
            pop_check: n_pop_check,
            cell_context: std::cell::Cell::new(&ESCAPED_CONTEXT),
            addr_uses: crate::obj::addr_uses_cell(),
            impure: crate::obj::impure_epoch_cell(),
        });
        Box::new(State { ctx, tables, libraries: Vec::new(), modules: Vec::new(), by_index: Default::default(), by_table: Default::default(), trap: None, pending: Default::default(), pending_named: Default::default(), by_decl: Default::default(), newly_resolved: Vec::new(), lane_mode: false, inherited: None, lane_tables: Default::default(), lane_by_table: Default::default(), ctx_epoch: 0, maps_epoch: 0, table_epochs: Default::default(), open_tables: Vec::new(), pending_slots: Default::default() })
    }
}

/// A module's IR image as the runtime loaded it: the hash of its files ([`image_hash`]) and where it is mapped.
pub struct Image {
    pub hash: [u8; 32],
    pub begin: usize,
}

/// Where a library's module comes from, as the host knows it: an IR image (its native code matched by the image's
/// hash and its declarations' offsets), or the declarations of a module the host built, which the library was
/// chosen for (its native code matched by function name).
pub enum ModuleSource {
    Image(Image),
    Declarations,
}

/// The process's resident bytes.
pub fn resident() -> usize {
    std::fs::read_to_string("/proc/self/statm").ok().and_then(|s| s.split(' ').nth(1)?.parse::<usize>().ok()).unwrap_or(0) * 4096
}

/// The resident bytes of the mappings of the file `lib` (native code and data the run touched).
pub fn mapped_resident(lib: &std::path::Path) -> usize {
    let name = lib.canonicalize().unwrap_or(lib.to_path_buf()).display().to_string();
    let smaps = std::fs::read_to_string("/proc/self/smaps").unwrap_or_default();
    let mut ours = false;
    let mut kb = 0;
    for l in smaps.lines() {
        if let Some(first) = l.split_whitespace().next() && first.contains('-') && !first.ends_with(':') {
            ours = l.ends_with(&name);
        } else if ours && let Some(v) = l.strip_prefix("Rss:") {
            kb += v.trim().trim_end_matches(" kB").trim().parse::<usize>().unwrap_or(0);
        }
    }
    kb * 1024
}

/// What [`Rt::load_native`] did.
#[derive(Debug, Default)]
pub struct Loaded {
    pub modules: usize,
    pub functions: usize,
    /// Resident bytes the process gained mapping the library, before installing its code.
    pub resident_open: usize,
    /// Modules whose image is not the one compiled, or not loaded.
    pub stale: Vec<String>,
}

/// The table of a module of descriptor `d` mapped at `begin`, its slots starting at their stubs or at the callees an
/// earlier run under the same function directory resolved them to (`resolved`).
fn make_table<H: Host>(rt: &Rt<H>, d: LoadedDesc, begin: usize, resolved: Option<&[u32]>) -> Box<[u64]> {
    let ns = d.nslots();
    let mut table = vec![0u64; SLOT_WORDS * ns + d.lits().len()].into_boxed_slice();
    for k in 0..ns {
        let stub = d.slot_stub(k);
        table[SLOT_WORDS * k] = stub;
        // Resolved as on its first use, which still marks a primitive's slot (`n_first`) when it reaches the stub.
        if let Some(&w) = resolved.and_then(|r| r.get(k)) && w != 0 {
            table[SLOT_WORDS * k] = rt.fns.get_native(w as usize - 1).map_or(stub, NativeFn::direct);
            table[SLOT_WORDS * k + 1] = w as u64;
        }
    }
    for (j, l) in d.lits().iter().enumerate() {
        table[SLOT_WORDS * ns + j] = if l.kind == 2 {
            (begin + l.len as usize) as u64
        } else {
            let s = std::str::from_utf8(l.bytes()).expect("UTF-8 literal");
            if l.kind == 0 {
                cached_string(s).addr() as u64
            } else {
                let o = Obj::big_int(s.parse().expect("a numeral"));
                o.mark_persistent();
                o.into_raw() as u64
            }
        };
    }
    table
}

impl<H: Host> Rt<H> {
    /// Load the native code of the library at `lib` for the functions of modules whose IR image `image` gives as the
    /// one compiled. Call after the IR is added and the host's replacements are registered.
    pub fn load_native(&mut self, lib: &std::path::Path, source: &mut dyn FnMut(Ref<'_, crate::views::Name>) -> Option<ModuleSource>) -> Result<Loaded, String> {
        assert!(!leap_sys::allocator::zygote_routing(), "load_native called in publisher zygote_routing mode for {}", lib.display());
        if self.native.is_none() {
            let mut st = State::new::<H>();
            st.by_decl.reserve(self.fns.len());
            st.by_decl.extend(self.fns.iter().enumerate()
                .filter(|(f, fun)| self.fns.get_native(*f).is_none() && !self.fallback_native.contains_key(&(*f as u32))
                    && (matches!(fun.kind, Kind::Ir) || fun.host || matches!(fun.kind, Kind::Expand(_))))
                .filter_map(|(f, fun)| Some((fun.head.as_ref()?.source_addr(), f as u32))));
            self.native = Some(st);
        }
        let before = resident();
        let modules = Index::load(lib)?;
        let mut loaded = Loaded { resident_open: resident().saturating_sub(before), ..Loaded::default() };
        let mut found = Vec::new();
        for (i, &d) in modules.iter().enumerate() {
            let name = decode_name(d.name());
            match source(name) {
                Some(ModuleSource::Image(im)) if Some(&im.hash) == d.image_hash() => found.push((d, Some(im), i)),
                Some(ModuleSource::Declarations) => found.push((d, None, i)),
                _ => loaded.stale.push(crate::name::to_string(name)),
            }
        }
        let library = self.native.as_ref().unwrap().total_libraries();
        let nslots: Vec<usize> = modules.iter().map(LoadedDesc::nslots).collect();
        let resolved = self.directory_key.as_ref().and_then(|key| read_resolved(&resolved_path(lib, key), &nslots));
        self.native.as_mut().unwrap().libraries.push(Library { path: lib.to_path_buf(), nslots, resolved: resolved.unwrap_or_default() });
        let mut checked_prims = rustc_hash::FxHashSet::default();
        for (d, im, position) in found {
            self.check_prims(d, &mut checked_prims)?;
            let mi = module_index(d);
            for fd in d.funs() {
                let n = fd.native();
                let Some(im) = &im else {
                    // A module compiled from its declarations: its functions by name, now or when they are added.
                    let f = self.fun_id_encoded(fd.name().expect("a function's name"));
                    let fun = &self.fns[f as usize];
                    if fun.head.is_some() && matches!(fun.kind, Kind::Ir) && !fun.host {
                        self.set_native(f, n, fd.nparams > 0);
                        loaded.functions += 1;
                    } else if fun.head.is_some() && (fun.host || matches!(fun.kind, Kind::Expand(_))) {
                        self.set_fallback_native(f, n);
                    } else {
                        self.native.as_mut().unwrap().pending_named.insert(f, (n, fd.nparams > 0));
                    }
                    continue;
                };
                let decl = im.begin + fd.decl as usize;
                let found_decl = {
                    let st = self.native.as_mut().unwrap();
                    st.by_decl.remove(&decl).or_else(|| st.get_inherited_by_decl(decl))
                };
                match found_decl {
                    // A declaration replaced since (`Rt::replace_decl`) runs other code.
                    Some(f) if self.fns[f as usize].head.as_ref().is_some_and(|h| h.source_addr() == decl) => {
                        let fun = &self.fns[f as usize];
                        if matches!(fun.kind, Kind::Ir) && !fun.host {
                            self.set_native(f, n, fd.nparams > 0);
                            loaded.functions += 1;
                        } else if fun.host || matches!(fun.kind, Kind::Expand(_)) {
                            self.set_fallback_native(f, n);
                        }
                    }
                    _ => { self.native.as_mut().unwrap().pending.insert(decl, (n, fd.nparams > 0)); }
                }
            }
            let known = self.native.as_ref().unwrap().has_index(mi);
            if !known {
                let begin = im.as_ref().map_or(0, |im| im.begin);
                let st = self.native.as_ref().unwrap();
                let resolved = st.library(library).resolved.get(position).filter(|r| !r.is_empty()).map(|r| &r[..]);
                let mut table = make_table(self, d, begin, resolved);
                let st = self.native.as_mut().unwrap();
                let idx = st.total_modules();
                st.tables[mi as usize].set(table.as_mut_ptr());
                st.by_table.insert(table.as_ptr() as usize, idx);
                st.by_index.insert(mi, idx);
                st.modules.push(Module { desc: d, begin, table, library, position, index: mi });
            }
            loaded.modules += 1;
        }
        let by_decl = &mut self.native.as_mut().unwrap().by_decl;
        if by_decl.len() < by_decl.capacity() / 4 {
            by_decl.shrink_to_fit();
        }
        // Slots resolved before point at stubs, which reach the new native code too; linking them skips the stub.
        if loaded.functions > 0 {
            self.link_native();
        }
        Ok(loaded)
    }

    /// Ensure `Box<State>` and `Rc<NativeCtx>` live on writable current-epoch `pub_arena` pages
    /// before mutating `State` fields or `NativeCtx` cells (`rt`, `trapped`, `cell_context`) in the zygote.
    pub fn ensure_native_epoch(&mut self) {
        if !leap_sys::allocator::zygote_routing() {
            return;
        }
        let epoch = leap_sys::allocator::publish_epoch();
        let need = self.native.as_ref().is_some_and(|st| st.lane_mode && st.ctx_epoch < epoch);
        if !need {
            return;
        }
        let _shared = leap_sys::allocator::enter_zygote_shared();
        let mut st = *self.native.take().unwrap();
        let old_ctx = &*st.ctx;
        let new_ctx = std::rc::Rc::new(NativeCtx {
            trapped: std::cell::Cell::new(old_ctx.trapped.get()),
            rt: std::cell::Cell::new(old_ctx.rt.get()),
            tables: st.tables.as_ptr() as *mut *mut u64,
            call: old_ctx.call,
            apply: old_ctx.apply,
            constant: old_ctx.constant,
            pap: old_ctx.pap,
            alloc_ctor: old_ctx.alloc_ctor,
            free: old_ctx.free,
            free_cell: old_ctx.free_cell,
            ext_tag: old_ctx.ext_tag,
            ext_proj: old_ctx.ext_proj,
            ext_sproj: old_ctx.ext_sproj,
            trap: old_ctx.trap,
            first: old_ctx.first,
            name_node: old_ctx.name_node,
            name_cmp: old_ctx.name_cmp,
            app_data: old_ctx.app_data,
            heads: old_ctx.heads,
            beats: old_ctx.beats,
            expr_app: old_ctx.expr_app,
            live: old_ctx.live,
            name_eq: old_ctx.name_eq,
            pop_check: old_ctx.pop_check,
            cell_context: std::cell::Cell::new(old_ctx.cell_context.get()),
            addr_uses: old_ctx.addr_uses,
            impure: old_ctx.impure,
        });
        let old_ctx_rc = std::mem::replace(&mut st.ctx, new_ctx);
        std::mem::forget(old_ctx_rc);
        st.ctx_epoch = epoch;
        self.native = Some(Box::new(st));
    }

    /// Install the native code of `f`, whose declaration `d` was just added, if a library has some for it.
    pub(crate) fn native_for_added(&mut self, f: u32, d_addr: usize) {
        self.ensure_native_epoch();
        let Some(st) = self.native.as_mut() else { return };
        let fun = &self.fns[f as usize];
        let take_pending_named = |st: &mut State| {
            st.pending_named.remove(&f).or_else(|| st.get_inherited_pending_named(f))
        };
        let take_pending = |st: &mut State| {
            st.pending.remove(&d_addr).or_else(|| st.get_inherited_pending(d_addr))
        };
        let insert_by_decl = |st: &mut State| {
            if leap_sys::allocator::zygote_routing() {
                let _priv = leap_sys::allocator::enter_zygote_private();
                st.by_decl.insert(d_addr, f);
            } else {
                st.by_decl.insert(d_addr, f);
            }
        };
        if fun.host || matches!(fun.kind, Kind::Expand(_)) {
            if let Some((n, _)) = take_pending_named(st).or_else(|| take_pending(st)) {
                self.set_fallback_native(f, n);
            } else {
                insert_by_decl(st);
            }
            return;
        }
        if !matches!(fun.kind, Kind::Ir) {
            return;
        }
        if let Some((n, params)) = take_pending_named(st) {
            self.set_native(f, n, params);
            return;
        }
        let Some((n, params)) = take_pending(st) else {
            insert_by_decl(st);
            return;
        };
        // Slots resolved to `f` before keep calling it through their stubs, which reach its native code too.
        self.set_native(f, n, params);
    }

    /// The functions with an IR declaration that the runtime does not run from it (primitives, host replacements,
    /// expansions of replaced functions), by name, sorted: native code calls them through its module's table.
    pub fn not_from_ir(&self) -> Vec<String> {
        let mut v: Vec<String> = self.fns.iter().filter(|f| f.head.is_some() && (f.host || !matches!(f.kind, Kind::Ir)))
            .map(|f| f.name.to_string()).collect();
        v.sort_unstable();
        v
    }

    /// Whether the runtime runs the function named `name` from its IR declaration (see [`Rt::not_from_ir`]).
    pub fn runs_from_ir(&mut self, name: Ref<'_, crate::views::Name>) -> bool {
        match self.find_name(name) {
            Some(f) => {
                let f = &self.fns[f as usize];
                !f.host && matches!(f.kind, Kind::Ir)
            }
            // Not registered yet: as it would be once its declaration is added.
            None => {
                let (kind, host) = self.registered_kind(name);
                !host && !matches!(kind, Kind::Prim(..))
            }
        }
    }

    /// The functions that ran from their IR in this run (the interpreter prepared their code), by name, with the address
    /// of their declaration and whether they have native code now (installed after they ran).
    pub fn ran_from_ir(&self) -> Vec<(String, usize, bool)> {
        self.fns.iter().filter(|f| f.code.is_some() && matches!(f.kind, Kind::Ir) && !f.host)
            .map(|f| (f.name.to_string(), f.head.as_ref().map_or(0, |h| h.source_addr()), f.native.is_some())).collect()
    }


    /// Freeze inherited native state in a forked lane so slot/constant writes and `NativeCtx` updates
    /// never dirty inherited zygote pages.
    /// Freeze every cached native constant Lean object in mutable module tables before `fork()`.
    pub(crate) fn freeze_native_for_fork(&self, visited: &mut rustc_hash::FxHashSet<usize>, roots: &mut Vec<crate::obj::Root>) {
        let Some(st) = self.native.as_ref() else { return };
        let mut freeze_table = |table: &[u64], ns: usize| {
            for k in 0..ns {
                let base = SLOT_WORDS * k;
                if table[base + 3] == 1 {
                    let w = (table[base + 1] & 0xffff_ffff) as usize;
                    if w > 0 {
                        let id = w - 1;
                        let is_obj = id < self.fns.len()
                            && self.fns[id].head.as_ref().map_or(true, |h| h.ret.is_obj());
                        if is_obj {
                            let v = table[base + 2];
                            if v != 0 && v & 1 == 0 {
                                crate::obj::freeze_persistent_collect(std::ptr::with_exposed_provenance_mut(v as usize), visited, roots);
                            }
                        }
                    }
                }
            }
        };
        for m in &st.modules {
            freeze_table(&m.table, m.desc.nslots());
        }
        for (&m_idx, table) in &st.lane_tables {
            freeze_table(table.as_slice(), st.module(m_idx).desc.nslots());
        }
    }

    pub(crate) fn freeze_native_incremental(&mut self, visited: &mut rustc_hash::FxHashSet<usize>, roots: &mut Vec<crate::obj::Root>) {
        if self.native.as_ref().is_none_or(|st| st.open_tables.is_empty()) { return; }
        self.ensure_native_epoch();
        let Some(st) = self.native.as_mut() else { return };
        let open = {
            let _priv = leap_sys::allocator::enter_zygote_private();
            std::mem::take(&mut st.open_tables)
        };
        for m_idx in open {
            let ns = st.module(m_idx).desc.nslots();
            if let Some(slot_buf) = st.lane_tables.get(&m_idx) {
                let table = slot_buf.as_slice();
                for k in 0..ns {
                    let base = SLOT_WORDS * k;
                    if table[base + 3] == 1 {
                        let w = (table[base + 1] & 0xffff_ffff) as usize;
                        if w > 0 {
                            let id = w - 1;
                            let is_obj = id < self.fns.len()
                                && self.fns[id].head.as_ref().map_or(true, |h| h.ret.is_obj());
                            if is_obj {
                                let v = table[base + 2];
                                if v != 0 && v & 1 == 0 {
                                    crate::obj::freeze_persistent_collect(std::ptr::with_exposed_provenance_mut(v as usize), visited, roots);
                                }
                            }
                        }
                    }
                }
            }
            if let Some(entry) = st.lane_tables.get_mut(&m_idx)
                && matches!(entry, SlotBuf::Open(_))
                && (!leap_sys::allocator::zygote_routing() || st.maps_epoch == leap_sys::allocator::publish_epoch())
            {
                let placeholder = SlotBuf::Frozen(&[]);
                let SlotBuf::Open(b) = std::mem::replace(entry, placeholder) else { unreachable!() };
                *entry = SlotBuf::Frozen(Box::leak(b));
            }
        }
    }

    pub(crate) fn layer_native_for_lane(&mut self) {
        let Some(old_st) = self.native.take() else { return };
        self.native = Some(Box::new(State::view(Box::leak(old_st))));
    }

    #[inline]
    fn state_module(st: &State, idx: usize) -> &Module {
        st.module(idx)
    }

    fn find_slot_module_opt(st: &State, slot: usize) -> Option<(usize, usize)> {
        let mut cur = Some(st);
        while let Some(layer) = cur {
            if layer.lane_mode
                && let Some((&at, &m)) = layer.lane_by_table.range(..=slot).next_back()
                && slot < at + 8 * st.module(m).table.len()
            {
                return Some((at, m));
            }
            if let Some((&at, &m)) = layer.by_table.range(..=slot).next_back()
                && slot < at + 8 * st.module(m).table.len()
            {
                return Some((at, m));
            }
            cur = layer.inherited;
        }
        None
    }

    fn find_slot_module(st: &State, slot: usize) -> (usize, usize) {
        Self::find_slot_module_opt(st, slot).expect("a slot of a module's table")
    }

    /// The mutable table slice, word index, and canonical base slot address of the slot at `slot`.
    /// `release_old` may only be true when called at top level (outside any active JIT frame that
    /// could still hold the previous `NativeCtx` or slot table pointer).
    fn slot_table_mut(&mut self, slot: usize, release_old: bool) -> (&mut [u64], usize, usize) {
        self.ensure_native_epoch();
        let st = self.native.as_mut().expect("native state");
        let (at, m_idx) = Self::find_slot_module(st, slot);
        let offset = slot - at;
        let mod_ref = st.module(m_idx);
        debug_assert!(offset % (8 * SLOT_WORDS) == 0 && offset < 8 * mod_ref.table.len());
        let zygote_slot = mod_ref.table.as_ptr() as usize + offset;
        if st.lane_mode {
            let base_n = st.inherited.map_or(0, State::total_modules);
            if m_idx >= base_n {
                return (&mut st.modules[m_idx - base_n].table, offset / 8, zygote_slot);
            }
            let in_pub = leap_sys::allocator::zygote_routing();
            let epoch = if in_pub { leap_sys::allocator::publish_epoch() } else { 0 };
            let mod_index = mod_ref.index as usize;
            let need_clone = match st.lane_tables.get(&m_idx) {
                None | Some(SlotBuf::Frozen(_)) => true,
                Some(SlotBuf::Open(_)) if in_pub => {
                    let _priv = leap_sys::allocator::enter_zygote_private();
                    st.table_epochs.get(&m_idx).copied().unwrap_or(0) < epoch
                }
                Some(SlotBuf::Open(_)) => false,
            };
            if need_clone {
                let _shared = in_pub.then(leap_sys::allocator::enter_zygote_shared);
                if in_pub && st.maps_epoch < epoch {
                    // Copy `tables`, `ctx`, `lane_tables`, and `lane_by_table` into fresh publish-arena pages
                    // once per epoch so live lanes' inherited tables and maps are never mutated.
                    let new_tables: std::rc::Rc<[std::cell::Cell<*mut u64>]> = {
                        let _ded = leap_sys::allocator::enter_zygote_dedicated_pages();
                        st.tables.iter().map(|c| std::cell::Cell::new(c.get())).collect()
                    };
                    let old_ctx = &*st.ctx;
                    let new_ctx = std::rc::Rc::new(NativeCtx {
                        trapped: std::cell::Cell::new(old_ctx.trapped.get()),
                        rt: std::cell::Cell::new(old_ctx.rt.get()),
                        tables: new_tables.as_ptr() as *mut *mut u64,
                        call: old_ctx.call,
                        apply: old_ctx.apply,
                        constant: old_ctx.constant,
                        pap: old_ctx.pap,
                        alloc_ctor: old_ctx.alloc_ctor,
                        free: old_ctx.free,
                        free_cell: old_ctx.free_cell,
                        ext_tag: old_ctx.ext_tag,
                        ext_proj: old_ctx.ext_proj,
                        ext_sproj: old_ctx.ext_sproj,
                        trap: old_ctx.trap,
                        first: old_ctx.first,
                        name_node: old_ctx.name_node,
                        name_cmp: old_ctx.name_cmp,
                        app_data: old_ctx.app_data,
                        heads: old_ctx.heads,
                        beats: old_ctx.beats,
                        expr_app: old_ctx.expr_app,
                        live: old_ctx.live,
                        name_eq: old_ctx.name_eq,
                        pop_check: old_ctx.pop_check,
                        cell_context: std::cell::Cell::new(old_ctx.cell_context.get()),
                        addr_uses: old_ctx.addr_uses,
                        impure: old_ctx.impure,
                    });
                    let old_tables = std::mem::replace(&mut st.tables, new_tables);
                    let old_ctx_rc = std::mem::replace(&mut st.ctx, new_ctx);
                    let fresh_lt: rustc_hash::FxHashMap<usize, SlotBuf> = {
                        let _ded = leap_sys::allocator::enter_zygote_dedicated_pages();
                        st.lane_tables.iter().map(|(&k, v)| (k, v.clone_frozen())).collect()
                    };
                    let old_lt = std::mem::replace(&mut st.lane_tables, fresh_lt);
                    let fresh_lbt = st.lane_by_table.clone();
                    let old_lbt = std::mem::replace(&mut st.lane_by_table, fresh_lbt);
                    let old_lt_ptr = old_lt.iter().next().map_or(0, |(k, _)| k as *const usize as usize);
                    let old_lt_bytes = old_lt.capacity() * std::mem::size_of::<(usize, SlotBuf)>();
                    leap_sys::allocator::retire_published_slice(&old_tables, release_old);
                    leap_sys::allocator::retire_published(&*old_ctx_rc as *const NativeCtx, false);
                    if old_lt_ptr != 0 {
                        leap_sys::allocator::retire_published_generation(old_lt_ptr, old_lt_bytes, release_old);
                    }
                    std::mem::forget((old_tables, old_ctx_rc, old_lt, old_lbt));
                    st.maps_epoch = epoch;
                }
                let mut cloned: Box<[u64]> = {
                    let _ded = in_pub.then(leap_sys::allocator::enter_zygote_dedicated_pages);
                    st.current_table(m_idx).into()
                };
                let ptr = cloned.as_mut_ptr();
                st.tables[mod_index].set(ptr);
                st.lane_by_table.insert(ptr as usize, m_idx);
                if let Some(old_t) = st.lane_tables.insert(m_idx, SlotBuf::Open(cloned)) && in_pub {
                    match &old_t {
                        SlotBuf::Open(b) => leap_sys::allocator::retire_published_slice(b, release_old),
                        SlotBuf::Frozen(s) => leap_sys::allocator::retire_published_slice(s, release_old),
                    }
                    std::mem::forget(old_t);
                }
                if in_pub {
                    let _priv = leap_sys::allocator::enter_zygote_private();
                    st.table_epochs.insert(m_idx, epoch);
                    st.open_tables.push(m_idx);
                }
            }
            let SlotBuf::Open(b) = st.lane_tables.get_mut(&m_idx).unwrap() else { unreachable!() };
            return (b.as_mut(), offset / 8, zygote_slot);
        }
        (&mut st.modules[m_idx].table, offset / 8, zygote_slot)
    }

    /// Resolve the slot at `slot` on its first use from its callee's `name`: the callee is registered if new, and the
    /// slot points at the callee's native code if it has any. The slot's function.
    pub(crate) fn resolve_slot(&mut self, slot: usize, name: SlotName) -> u32 {
        let f = match name {
            SlotName::Image(offset) => {
                let st = self.native.as_ref().expect("native state");
                let (_, m) = Self::find_slot_module(st, slot);
                let name = Self::state_module(st, m).image_object(offset).downcast::<crate::views::Name>().expect("a slot's callee name");
                match self.find_name(name) {
                    Some(f) => f,
                    None => {
                        let encoded = encode_name(name);
                        self.fun_id_of(decode_name(&encoded))
                    }
                }
            }
            SlotName::Named(lean_hash, encoded) => {
                let hash = rustc_hash::FxBuildHasher.hash_one(lean_hash);
                self.find_hashed(hash, |candidate| encoded_is(encoded, candidate))
                    .unwrap_or_else(|| self.fun_id_of(decode_name(encoded)))
            }
        };
        // In the post-freeze zygote, avoid cloning 128+ KiB slot tables per epoch for one-off
        // zygote-side native calls; `absorb_slots` batches slot table updates across modules.
        if leap_sys::allocator::zygote_routing() {
            return f;
        }
        let native = self.fns.get_native(f as usize);
        let (table, i, zygote_slot) = self.slot_table_mut(slot, false);
        table[i + 1] = f as u64 + 1;
        if let Some(n) = native {
            table[i] = n.direct();
        }
        if !leap_sys::allocator::zygote_routing() {
            self.native.as_mut().expect("native state").newly_resolved.push((zygote_slot, f + 1));
        }
        f
    }

    /// The function named `name` (borrowed, in memory that may be unmapped later), registered under a lasting copy of
    /// the name if it is new.
    pub(crate) fn fun_of_name_in_region(&mut self, name: Ref<'_, crate::views::Name>) -> u32 {
        match self.find_name(name) {
            Some(f) => f,
            None => self.fun_id_of(decode_name(&encode_name(name))),
        }
    }

    /// Look up a function by [`encode_name`]'s bytes without allocating a temporary `Name`.
    pub(crate) fn find_encoded(&self, bytes: &[u8]) -> Option<u32> {
        let mut lean_hash = 1723u64;
        for c in encoded_components(bytes).0 {
            let k = match c {
                crate::name::Comp::Str(s) => crate::name::string_hash(s.as_bytes()),
                crate::name::Comp::Num(n) => n,
            };
            lean_hash = crate::name::mix_hash(lean_hash, k);
        }
        let hash = rustc_hash::FxBuildHasher.hash_one(lean_hash);
        self.find_hashed(hash, |candidate| encoded_is(bytes, candidate))
    }

    /// Look up or register a function by [`encode_name`]'s bytes without allocating counted objects.
    pub(crate) fn fun_id_encoded(&mut self, bytes: &[u8]) -> u32 {
        self.find_encoded(bytes).unwrap_or_else(|| self.fun_id_of(decode_name(bytes)))
    }

    /// Cache the constant value `v` of the slot at `slot`'s function.
    pub(crate) fn cache_constant(&mut self, slot: usize, v: u64) {
        if leap_sys::allocator::zygote_routing() { return; }
        let (table, i, _) = self.slot_table_mut(slot, false);
        table[i + 2] = v;
        table[i + 3] = 1;
    }

    /// Cache the callee's arity in bits 32..47 of `slot[1]` for inline `Pap`.
    pub(crate) fn cache_pap_arity(&mut self, slot: usize, arity: usize) {
        if leap_sys::allocator::zygote_routing() { return; }
        if arity > 0 && arity <= 0xffff {
            let (table, i, _) = self.slot_table_mut(slot, false);
            if ((table[i + 1] >> 32) & 0xffff) == 0 {
                table[i + 1] |= (arity as u64) << 32;
            }
        }
    }

    /// Mark the slot at `slot` as having run its stub once, and optionally as calling a primitive ([`PRIM_BIT`]).
    pub(crate) fn mark_slot_ran(&mut self, slot: usize, is_prim: bool) {
        if leap_sys::allocator::zygote_routing() { return; }
        let (table, i, _) = self.slot_table_mut(slot, false);
        table[i + 3] = 1;
        if is_prim {
            table[i + 1] |= PRIM_BIT;
        }
    }

    /// Check each distinct name and inline rule once per library load. Installing native code
    /// leaves the linked function's kind and signature unchanged.
    fn check_prims(&self, d: LoadedDesc, checked: &mut rustc_hash::FxHashSet<(&'static [u8], &'static [u8])>) -> Result<(), String> {
        for p in d.prims() {
            let (name, rule) = p.name_and_rule();
            if !checked.insert((name, rule)) {
                continue;
            }
            let Some(f) = self.find_encoded(name) else { continue };
            // A host form: the function must be one the interpreter runs the same form for.
            if let Some(form) = rule.strip_prefix(b"H:") {
                if self.builtin(f).map(|b| format!("{b:?}")).as_deref().map(str::as_bytes) != Some(form) {
                    return Err(format!("native code runs {} as {}, which this runtime does not", self.name_of(f), String::from_utf8_lossy(form)));
                }
                continue;
            }
            // How the primitive takes its arguments: its typed signature, or, for one not typed yet, its declaration's.
            use crate::typed::Pass;
            let passes: Vec<Pass> = match self.signature(f) {
                Some(sig) => sig.params.to_vec(),
                None => {
                    let Some(h) = &self.fns[f as usize].head else { continue };
                    h.params.iter().map(Pass::of).collect()
                }
            };
            let ok = if rule == b"B" {
                passes.iter().all(|p| *p != Pass::Owned)
            } else {
                rule.len() <= passes.len() && rule.iter().zip(&passes).all(|(r, p)| match r {
                    b'b' => *p != Pass::Owned,
                    b'o' => *p == Pass::Owned,
                    _ => true,
                })
            };
            if !ok {
                return Err(format!("native code runs {} inline, which here does not take its arguments as {}", self.name_of(f), String::from_utf8_lossy(rule)));
            }
        }
        Ok(())
    }

    /// The functions of a profiling build's library that ran, by name.
    pub fn native_ran(&self) -> Vec<String> {
        let Some(st) = self.native.as_ref() else { return Vec::new() };
        let mut out = Vec::new();
        for m in &st.modules {
            for (k, fd) in m.desc.funs().iter().enumerate() {
                if m.desc.ran(k) == Some(true) {
                    let name = m.image_object(fd.decl as usize).field(0).downcast::<crate::views::Name>().expect("a declaration's name");
                    out.push(crate::name::to_string(name));
                }
            }
        }
        out
    }

    /// Keep the slots this run resolved to imported functions for the next runs under the same function directory, with
    /// those kept before (see [`Library`]): for each library with a slot resolved anew, merged into what the file holds
    /// now (the build's other processes keep theirs too), written only when that gains a slot.
    pub fn save_resolved_slots(&self) {
        let (Some(st), Some(key)) = (self.native.as_ref(), self.directory_key.as_ref()) else { return };
        if st.newly_resolved.is_empty() { return; }
        let imported = self.fns.imported_len() as u64;
        let total_libs = st.total_libraries();
        // By library: each slot resolved anew, as its module's position, the slot and its function plus one.
        let mut anew: Vec<Vec<(usize, usize, u32)>> = vec![Vec::new(); total_libs];
        for &(slot_addr, w) in &st.newly_resolved {
            if w == 0 || (w as u64) > imported { continue; }
            let Some((at, m_idx)) = Self::find_slot_module_opt(st, slot_addr) else { continue };
            let m = st.module(m_idx);
            let k = (slot_addr - at) / (8 * SLOT_WORDS);
            let lib = st.library(m.library);
            if k >= lib.nslots[m.position] { continue; }
            let kept = lib.resolved.get(m.position).and_then(|r| r.get(k)).copied().unwrap_or(0);
            if kept != w { anew[m.library].push((m.position, k, w)); }
        }
        for (lib_idx, anew) in anew.into_iter().enumerate() {
            if anew.is_empty() { continue; }
            let lib = st.library(lib_idx);
            let path = resolved_path(&lib.path, key);
            let mut resolved = read_resolved(&path, &lib.nslots).unwrap_or_else(|| vec![Box::default(); lib.nslots.len()]);
            let mut gained = false;
            for (position, k, w) in anew {
                let r = &mut resolved[position];
                if r.is_empty() { *r = vec![0; lib.nslots[position]].into_boxed_slice(); }
                if r[k] != w { r[k] = w; gained = true; }
            }
            if !gained { continue; }
            let payload = bincode::serialize(&resolved).expect("encode resolved slots");
            let tmp = path.with_extension(format!("tmp{}", std::process::id()));
            let mut bytes = blake3::hash(&payload).as_bytes().to_vec();
            bytes.extend(payload);
            if std::fs::write(&tmp, bytes).is_ok() { let _ = std::fs::rename(&tmp, &path); }
        }
    }

    /// The slots resolved so far in this process, of [`Rt::learned_slots`]'s count.
    pub(crate) fn resolved_count(&self) -> usize {
        self.native.as_ref().map_or(0, |st| st.newly_resolved.len())
    }

    /// The slots this process resolved to imported functions since [`Rt::begin_learning`], for the process it was
    /// forked from ([`Rt::absorb_slots`]): an imported function has the same id in both.
    pub fn learned_slots(&self) -> Vec<(usize, u32)> {
        let (Some(st), Some(l)) = (self.native.as_ref(), self.learning.as_ref()) else { return Vec::new() };
        let imported = self.fns.imported_len() as u64;
        st.newly_resolved[l.slots_at_fork..].iter().copied().filter(|&(_, w)| w != 0 && (w as u64) <= imported).collect()
    }

    /// Resolve in this process's tables the slots that processes forked from it resolved ([`Rt::learned_slots`]), so
    /// that the processes forked next inherit them, and keep them for [`Rt::save_resolved_slots`]. A slot outside the
    /// tables this process loaded, or resolved here already, is left. Returns the slots resolved.
    pub fn absorb_slots(&mut self, slots: &[(usize, u32)]) -> usize {
        if self.native.is_none() || slots.is_empty() { return 0; }
        let imported = self.fns.imported_len() as u64;
        if leap_sys::allocator::zygote_routing() {
            // Buffer learned slot updates per module in `priv_arena` and clone a module's table
            // into `pub_arena` only once it collects a batch (`>= max(32, nslots/8)`), avoiding
            // copying a 100-400 KiB table on every single-slot update across thousands of epochs.
            let mut to_flush: Vec<(usize, Vec<(usize, u32)>)> = {
                let _priv = leap_sys::allocator::enter_zygote_private();
                Vec::new()
            };
            {
                let _priv = leap_sys::allocator::enter_zygote_private();
                let st = self.native.as_mut().unwrap();
                let mut cached: Option<(usize, usize, usize, usize)> = None;
                let mut touched: Vec<(usize, usize)> = Vec::new();
                for &(slot_addr, w) in slots {
                    if w == 0 || (w as u64) > imported { continue; }
                    let (at, m_idx, nslots) = match cached {
                        Some((c_at, c_end, c_idx, c_nslots)) if slot_addr >= c_at && slot_addr < c_end => (c_at, c_idx, c_nslots),
                        _ => {
                            let Some((at, m_idx)) = Self::find_slot_module_opt(st, slot_addr) else { continue };
                            let m = st.module(m_idx);
                            let nslots = st.library(m.library).nslots[m.position];
                            let end = at + nslots * (8 * SLOT_WORDS);
                            cached = Some((at, end, m_idx, nslots));
                            (at, m_idx, nslots)
                        }
                    };
                    let offset = slot_addr - at;
                    let k = offset / (8 * SLOT_WORDS);
                    if offset % (8 * SLOT_WORDS) != 0 || k >= nslots { continue; }
                    if st.current_table(m_idx)[SLOT_WORDS * k + 1] != 0 { continue; }
                    let list = st.pending_slots.entry(m_idx).or_default();
                    if list.iter().any(|&(a, _)| a == slot_addr) { continue; }
                    list.push((slot_addr, w));
                    if list.len() >= 4 && !touched.iter().any(|&(m, _)| m == m_idx) {
                        touched.push((m_idx, 4));
                    }
                }
                thread_local! {
                    static ZYGOTE_ABSORB_CALLS: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
                }
                let calls = ZYGOTE_ABSORB_CALLS.with(|c| {
                    let next = c.get().wrapping_add(1);
                    c.set(next);
                    next
                });
                if calls & 7 == 0 {
                    for (m_idx, batch) in st.pending_slots.drain() {
                        if !batch.is_empty() {
                            to_flush.push((m_idx, batch));
                        }
                    }
                } else {
                    for (m_idx, _) in touched {
                        if let Some(batch) = st.pending_slots.remove(&m_idx) {
                            to_flush.push((m_idx, batch));
                        }
                    }
                }
            }
            if to_flush.is_empty() {
                return 0;
            }
            self.ensure_native_epoch();
            let mut resolved = 0;
            for (_, batch) in to_flush {
                for (slot_addr, w) in batch {
                    let native = self.fns.get_native(w as usize - 1);
                    let (table, i, _) = self.slot_table_mut(slot_addr, true);
                    if table[i + 1] != 0 { continue; }
                    table[i + 1] = w as u64;
                    if let Some(n) = native {
                        table[i] = n.direct();
                    }
                    resolved += 1;
                }
            }
            return resolved;
        }
        self.ensure_native_epoch();
        let mut resolved = 0;
        let mut cached: Option<(usize, usize, usize, usize)> = None;
        for &(slot_addr, w) in slots {
            if w == 0 || (w as u64) > imported { continue; }
            let (at, m_idx, nslots) = match cached {
                Some((c_at, c_end, c_idx, c_nslots)) if slot_addr >= c_at && slot_addr < c_end => (c_at, c_idx, c_nslots),
                _ => {
                    let st = self.native.as_ref().unwrap();
                    let Some((at, m_idx)) = Self::find_slot_module_opt(st, slot_addr) else { continue };
                    let m = st.module(m_idx);
                    let nslots = st.library(m.library).nslots[m.position];
                    let end = at + nslots * (8 * SLOT_WORDS);
                    cached = Some((at, end, m_idx, nslots));
                    (at, m_idx, nslots)
                }
            };
            let offset = slot_addr - at;
            let k = offset / (8 * SLOT_WORDS);
            if offset % (8 * SLOT_WORDS) != 0 || k >= nslots { continue; }
            if self.native.as_ref().unwrap().current_table(m_idx)[SLOT_WORDS * k + 1] != 0 { continue; }
            let native = self.fns.get_native(w as usize - 1);
            let (table, i, _) = self.slot_table_mut(slot_addr, true);
            table[i + 1] = w as u64;
            if let Some(n) = native {
                table[i] = n.direct();
            }
            self.native.as_mut().unwrap().newly_resolved.push((slot_addr, w));
            resolved += 1;
        }
        resolved
    }

    /// Point every resolved slot at its callee's native code, or at the slot's stub.
    pub(crate) fn link_native(&mut self) {
        let Some(st) = self.native.as_mut() else { return };
        if st.lane_mode {
            let inherited = st.inherited;
            let modules = &mut st.modules;
            for (&m_idx, slot_buf) in &mut st.lane_tables {
                let SlotBuf::Open(table) = slot_buf else { continue };
                let d = inherited.expect("lane_tables require inherited state").module(m_idx).desc;
                for k in 0..d.nslots() {
                    let w = table[SLOT_WORDS * k + 1] & 0xffff_ffff;
                    if w == 0 { continue; }
                    table[SLOT_WORDS * k] = self.fns.get_native(w as usize - 1).map_or(d.slot_stub(k), NativeFn::direct);
                }
            }
            for m in modules {
                let (d, table) = (m.desc, &mut m.table);
                for k in 0..d.nslots() {
                    let w = table[SLOT_WORDS * k + 1] & 0xffff_ffff;
                    if w == 0 { continue; }
                    table[SLOT_WORDS * k] = self.fns.get_native(w as usize - 1).map_or(d.slot_stub(k), NativeFn::direct);
                }
            }
            return;
        }
        for m in &mut st.modules {
            let (d, table) = (m.desc, &mut m.table);
            for k in 0..d.nslots() {
                let w = table[SLOT_WORDS * k + 1] & 0xffff_ffff;
                if w == 0 { continue; }
                table[SLOT_WORDS * k] = self.fns.get_native(w as usize - 1).map_or(d.slot_stub(k), NativeFn::direct);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::name::{eq, hash, mk_num, mk_str};
    use crate::views::Name;

    #[test]
    fn encoded_lookup_matches_decoded_name() {
        let anonymous = Obj::<Name>::anonymous_impl();
        let mut name = Obj::<Name>::anonymous_impl();
        for i in 0..10 {
            name = mk_num(mk_str(name, "α.name"), i);
        }
        let other = mk_num(mk_str(Obj::<Name>::anonymous_impl(), "α.name"), 9);
        // One component, the number u64::MAX: its LEB128 bytes.
        let mut encoded_number = vec![1, 0];
        encoded_number.extend([0xff; 9]);
        encoded_number.push(1);
        for bytes in [encode_name(anonymous.borrow()), encode_name(name.borrow()), encode_name(other.borrow()), encoded_number] {
            let decoded = decode_name_obj(&bytes);
            assert!(eq(decode_name(&bytes), decoded.borrow()));
            let slot = encode_slot_name_of(decoded.borrow());
            assert_eq!(u64::from_le_bytes(slot[1..9].try_into().unwrap()), hash(decoded.borrow()));
            for candidate in [anonymous.borrow(), name.borrow(), other.borrow(), decoded.borrow()] {
                assert_eq!(encoded_is(&bytes, candidate), eq(decoded.borrow(), candidate));
            }
        }
    }
}
