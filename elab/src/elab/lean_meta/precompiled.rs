//! Native code for the build's modules that Lake precompiles (`precompileModules` on their library or package), as
//! stock compiles them to shared libraries and loads them into their importers. A module's library is compiled from its
//! IR declarations (`lean_native::module_code`) and kept by the content of the module's entries and the toolchain's
//! library (which the binary, its compiler and the functions it replaces key): the first process that imports the
//! module builds it, its compile charged to that process's work as stock's build pays it, and every importer loads it. A dependency's module that Lake precompiled (stock's shared library for it beside its olean) gets its native code
//! the same way in the processes that import it. No other module gets native code beyond the toolchain's library.
#![forbid(unsafe_code)]
use super::{MetaHost, NativeMode, cache_dir, native_mode};
use crate::core::Core;
use lean_rt::interp::Rt;
use lean_rt::native::ModuleSource;
use lean_rt::obj::{Any, Ref};
use lean_rt::view::Array;
use lean_rt::views::Name;
use rustc_hash::FxHashSet;
use std::cell::RefCell;

thread_local! {
    /// The build's modules that Lake precompiles, by name.
    static PRECOMPILED: RefCell<FxHashSet<String>> = RefCell::new(FxHashSet::default());
    /// The precompiled modules whose library this process has loaded.
    static LOADED: RefCell<FxHashSet<String>> = RefCell::new(FxHashSet::default());
    /// The shared library of each precompiled module's library's link inputs (`set_natives`), and those loaded.
    static NATIVES: RefCell<rustc_hash::FxHashMap<String, std::path::PathBuf>> = RefCell::new(Default::default());
}

/// Process-wide loaded native link-input libraries: held across `dlopen` so concurrent module threads wait for
/// completion rather than seeing an incomplete load, and allocated on the process heap.
static NATIVES_LOADED: std::sync::OnceLock<std::sync::Mutex<FxHashSet<std::path::PathBuf>>> = std::sync::OnceLock::new();

/// Build-constant precompiled module and link-input tables published once for module threads.
static SEALED_CONFIG: std::sync::OnceLock<(FxHashSet<String>, rustc_hash::FxHashMap<String, std::path::PathBuf>)> =
    std::sync::OnceLock::new();

/// Publish the build's precompiled module and link-input tables once into the process-shared heap.
pub(crate) fn seal_config_once() {
    SEALED_CONFIG.get_or_init(|| {
        let _host = leap_sys::allocator::enter_process_heap();
        (PRECOMPILED.with(|p| p.borrow().clone()), NATIVES.with(|n| n.borrow().clone()))
    });
}

pub fn set_natives(files: impl IntoIterator<Item = (String, std::path::PathBuf)>) {
    NATIVES.with(|n| *n.borrow_mut() = files.into_iter().collect());
}

/// Load the shared library of `module`'s library's link inputs, once per process, its symbols global so that the
/// module's code resolves its library's. Its own calls bind at their first call: the C code of a library calls back the
/// `@[export]` functions of the library's modules (lean-cvc5's `except_ok_u16`), which each module's exports library
/// defines, and the library loads with its first precompiled module, possibly before the module that declares one.
fn load_natives(module: &str) {
    let file = if leap_sys::allocator::in_module_thread()
        && let Some((_, natives)) = SEALED_CONFIG.get()
    {
        natives.get(module).cloned()
    } else {
        NATIVES.with(|n| n.borrow().get(module).cloned())
    };
    let Some(file) = file else { return };
    let _host = leap_sys::allocator::enter_process_heap();
    let mu = NATIVES_LOADED.get_or_init(|| std::sync::Mutex::new(FxHashSet::default()));
    let mut loaded = mu.lock().expect("loaded native libraries");
    if loaded.contains(&file) { return; }
    if let Err(error) = lean_rt::capi::load_global_lazy(&file) {
        panic!("loading the link inputs of {module}'s library ({}): {error}", file.display());
    }
    loaded.insert(file.clone());
    if std::env::var_os("LEAP_NATIVE_REPORT").is_some() {
        eprintln!("[native] {module}'s library's link inputs: {} loaded", file.display());
    }
}

/// The build's modules that Lake precompiles.
pub fn set_precompiled(modules: impl IntoIterator<Item = String>) {
    PRECOMPILED.with(|p| *p.borrow_mut() = modules.into_iter().collect());
}

/// Whether Lake precompiles build module `module`.
pub(super) fn is_precompiled(module: &str) -> bool {
    if leap_sys::allocator::in_module_thread()
        && let Some((pre, _)) = SEALED_CONFIG.get()
    {
        return pre.contains(module);
    }
    PRECOMPILED.with(|p| p.borrow().contains(module))
}

/// Give the runtime the native code of build module `module`, of IR declarations `decls` (an array, borrowed), when
/// Lake precompiles it.
pub(super) fn load<C: Core>(rt: &mut Rt<MetaHost<C>>, module: &str, name: Ref<'_, Name>, decls: Ref<'_, Array<Any>>, exports: &[(Ref<'_, Name>, String)], content: [u8; 32]) {
    if is_precompiled(module) { install(rt, module, name, decls, exports, content); }
}

/// The `@[export]` declarations of a module's IR entries `entries` (`Lean.exportAttr`'s, borrowed), with their symbols.
pub(super) fn exports<'a>(entries: Option<Ref<'a>>) -> Vec<(Ref<'a, Name>, String)> {
    let Some(es) = entries else { return Vec::new() };
    (0..es.array_size()).map(|k| {
        let p = es.array_get(k);
        let decl = p.field(0).downcast::<Name>().expect("export declaration name");
        let sym = p.field(1).downcast::<Name>().expect("export symbol name");
        (decl, lean_rt::name::to_string(sym))
    }).collect()
}

/// Whether Lake precompiled the module `module` whose olean is at `olean` (with or without its extension): stock's
/// shared library for it, `PACKAGE_MODULE.so` with the name's components joined by `_`, lies in the library directory.
pub(super) fn stock_precompiled(olean: &std::path::Path, module: &str) -> bool {
    let Some(dir) = (0..module.split('.').count()).try_fold(olean, |p, _| p.parent()) else { return false };
    let suffix = format!("_{}.so", module.replace('.', "_"));
    std::fs::read_dir(dir).is_ok_and(|entries| entries.flatten().any(|e| e.file_name().to_str().is_some_and(|n| n.ends_with(&suffix))))
}

/// Build library `lib` with `build` unless a process has: under an exclusive lock on its lock file, so that the lanes
/// that import a module at once build its library once, the others waiting for it, not each its own copy.
static PRECOMPILED_BUILD_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

fn build_once(lib: &std::path::Path, build: impl FnOnce()) {
    if lean_native::used(lib) { return; }
    let _in_proc = PRECOMPILED_BUILD_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    if lean_native::used(lib) { return; }
    std::fs::create_dir_all(lib.parent().expect("the precompiled libraries' directory")).unwrap_or_else(|e| panic!("{}: {e}", lib.display()));
    let path = lib.with_extension("lock");
    let lock = std::fs::File::options().create(true).append(true).open(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    lock.lock().unwrap_or_else(|e| panic!("lock {}: {e}", path.display()));
    if !lean_native::used(lib) {
        build();
        // The library is there for whoever comes next: the lock is not taken again for it.
        let _ = std::fs::remove_file(&path);
    }
}

/// Give the runtime the native code of module `module`, of IR declarations `decls` (an array, borrowed) in entries of
/// content hash `content`: once per process, building its library first when no process has.
pub(super) fn install<C: Core>(rt: &mut Rt<MetaHost<C>>, module: &str, name: Ref<'_, Name>, decls: Ref<'_, Array<Any>>, exports: &[(Ref<'_, Name>, String)], content: [u8; 32]) {
    let Some(toolchain) = rt.host.native_lib.clone() else { return };
    if native_mode() == NativeMode::Off || LOADED.with(|l| l.borrow().contains(module)) { return; }
    LOADED.with(|l| l.borrow_mut().insert(module.to_string()));
    let mut key = blake3::Hasher::new();
    key.update(toolchain.file_name().expect("the toolchain library's file").as_encoded_bytes());
    key.update(module.as_bytes());
    key.update(&content);
    let dir = cache_dir().join("native");
    let lib = dir.join("precompiled").join(format!("{}.so", lean_rt::native::hex(&key.finalize().as_bytes()[..16])));
    build_once(&lib, || {
        // The compile's own instructions are this thread's; its tools' (opt, llc, the linker) are charged with them.
        let own = crate::instr::raw();
        let ((), tools) = crate::instr::charged_tools(|| {
            let decls: Vec<_> = decls.iter().map(|d| d.downcast::<lean_rt::views::IrDecl>().expect("an IR declaration")).collect();
            let code = lean_native::module_code(name, &decls, rt.not_from_ir().into_iter().collect());
            lean_native::build_module(&code, &dir, &lib).unwrap_or_else(|e| panic!("native code for {module}: {e}"));
        });
        if std::env::var_os("LEAP_NATIVE_REPORT").is_some() {
            eprintln!("[native] {module} (precompiled): compiled in {:.3} G instructions here and {:.3} G in its tools",
                (crate::instr::raw() - own) as f64 / 1e9, tools as f64 / 1e9);
        }
    });
    if !exports.is_empty() {
        let decls: Vec<_> = decls.iter().map(|d| d.downcast::<lean_rt::views::IrDecl>().expect("an IR declaration")).collect();
        let code = lean_native::export_code(&decls, exports).unwrap_or_else(|e| panic!("{module}'s @[export] declarations: {e}"));
        let lib = dir.join("precompiled").join(format!("{}.exports.so", code.key));
        build_once(&lib, || {
            crate::instr::charged_tools(|| lean_native::build_exports(&code, &dir, &lib))
                .0.unwrap_or_else(|e| panic!("{module}'s @[export] declarations: {e}"));
        });
        lean_rt::capi::load_exports(&lib).unwrap_or_else(|e| panic!("{module}'s @[export] declarations: {e}"));
    }
    load_natives(module);
    let loaded = rt.load_native(&lib, &mut |n| (n.to_string() == module).then_some(ModuleSource::Declarations))
        .unwrap_or_else(|e| panic!("native code for {module}: {e}"));
    if std::env::var_os("LEAP_NATIVE_REPORT").is_some() {
        eprintln!("[native] {module} (precompiled): {} functions installed at load", loaded.functions);
    }
}
