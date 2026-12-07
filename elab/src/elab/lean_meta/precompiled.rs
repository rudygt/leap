//! Native code for the build's modules that Lake precompiles (`precompileModules` on their library or package), as
//! stock compiles them to shared libraries and loads them into their importers. A module's library is compiled from its
//! IR declarations (`lean_native::module_code`) and kept by the content of the module's entries and the toolchain's
//! library (which the binary, its compiler and the functions it replaces key): the first process that imports the
//! module builds it, its compile charged to that process's work as stock's build pays it, and every importer loads it. A dependency's module that Lake precompiled (stock's shared library for it beside its olean) gets its native code
//! the same way in the processes that import it. No other module gets native code beyond the toolchain's library.
use super::{MetaHost, NativeMode, cache_dir, native_mode};
use crate::core::Core;
use lean_rt::interp::Rt;
use lean_rt::native::ModuleSource;
use lean_rt::obj::{Any, O, Ref};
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
    static NATIVES_LOADED: RefCell<FxHashSet<std::path::PathBuf>> = RefCell::new(FxHashSet::default());
}

/// The shared library of the link inputs of each module's library (`moreLinkObjs`, `moreLinkLibs`, `extern_lib`s), which
/// its native code links as Lake links them into the library's shared library: loaded, its symbols global, before the
/// module's code.
pub fn set_natives(files: impl IntoIterator<Item = (String, std::path::PathBuf)>) {
    NATIVES.with(|n| *n.borrow_mut() = files.into_iter().collect());
}

/// Load the shared library of `module`'s library's link inputs, once per process, its symbols global so that the
/// module's code resolves its library's. Its own calls bind at their first call: the C code of a library calls back the
/// `@[export]` functions of the library's modules (lean-cvc5's `except_ok_u16`), which each module's exports library
/// defines, and the library loads with its first precompiled module, possibly before the module that declares one.
fn load_natives(module: &str) {
    let Some(file) = NATIVES.with(|n| n.borrow().get(module).cloned()) else { return };
    if !NATIVES_LOADED.with(|l| l.borrow_mut().insert(file.clone())) { return; }
    let path = std::ffi::CString::new(file.as_os_str().as_encoded_bytes()).expect("a library path");
    // SAFETY: dlopen of a library the build linked; its initializers are the link inputs' own.
    let handle = unsafe { libc::dlopen(path.as_ptr(), libc::RTLD_LAZY | libc::RTLD_GLOBAL) };
    if handle.is_null() {
        // SAFETY: dlerror's message is valid until the next dl call on this thread.
        let error = unsafe { std::ffi::CStr::from_ptr(libc::dlerror()) }.to_string_lossy().into_owned();
        panic!("loading the link inputs of {module}'s library ({}): {error}", file.display());
    }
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
    PRECOMPILED.with(|p| p.borrow().contains(module))
}

/// Give the runtime the native code of build module `module`, of IR declarations `decls` (an array, borrowed), when
/// Lake precompiles it.
pub(super) fn load<C: Core>(rt: &mut Rt<MetaHost<C>>, module: &str, name: Ref<'_, Name>, decls: Ref<'_, Array<Any>>, exports: &[(O, String)], content: [u8; 32]) {
    if PRECOMPILED.with(|p| p.borrow().contains(module)) { install(rt, module, name, decls, exports, content); }
}

/// The `@[export]` declarations of a module's IR entries `entries` (`Lean.exportAttr`'s, borrowed), with their symbols.
pub(super) fn exports(entries: Option<O>) -> Vec<(O, String)> {
    let Some(es) = entries else { return Vec::new() };
    (0..unsafe { lean_rt::obj::array_size(es) }).map(|k| unsafe {
        let p = lean_rt::obj::array_get(es, k);
        (lean_rt::obj::ctor_get(p, 0), lean_rt::name::name_string(lean_rt::obj::ctor_get(p, 1)))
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
fn build_once(lib: &std::path::Path, build: impl FnOnce()) {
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

/// Whether `module` already has native code loaded in this process.
pub(super) fn is_loaded(module: &str) -> bool {
    LOADED.with(|l| l.borrow().contains(module))
}

fn lib_path(toolchain: &std::path::Path, module: &str, content: [u8; 32]) -> (std::path::PathBuf, std::path::PathBuf) {
    let mut key = blake3::Hasher::new();
    key.update(toolchain.file_name().expect("the toolchain library's file").as_encoded_bytes());
    key.update(module.as_bytes());
    key.update(&content);
    let dir = cache_dir().join("native");
    let lib = dir.join("precompiled").join(format!("{}.so", lean_rt::native::hex(&key.finalize().as_bytes()[..16])));
    (dir, lib)
}

fn emit_code(name: Ref<'_, Name>, decls: &[Ref<'_, lean_rt::views::IrDecl>], indirect: FxHashSet<String>) -> lean_native::ModuleCode {
    lean_native::module_code(name.raw(), decls, indirect)
}

/// Outcome of starting background native compilation for a hot interpreted module.
pub enum HotNative {
    /// Already cached on disk and loaded immediately into the runtime.
    Ready(usize),
    /// Compiling out of process into the given `.so` path.
    #[cfg_attr(test, allow(dead_code))]
    Compiling(std::path::PathBuf, std::process::Child),
    /// Not eligible or disabled.
    Skip,
}

/// Load an already-built shared library `lib` for `module` into `rt` (once per process).
pub(super) fn load_existing<C: Core>(rt: &mut Rt<MetaHost<C>>, module: &str, lib: &std::path::Path) -> usize {
    if is_loaded(module) || native_mode() == NativeMode::Off { return 0; }
    LOADED.with(|l| l.borrow_mut().insert(module.to_string()));
    let loaded = rt.load_native(lib, &mut |n| (n.to_string() == module).then_some(ModuleSource::Declarations))
        .unwrap_or_else(|e| panic!("native code for {module}: {e}"));
    if std::env::var_os("LEAP_NATIVE_REPORT").is_some() {
        eprintln!("[native] {module} (hot): {} functions installed at load", loaded.functions);
    }
    loaded.functions
}

/// Compile `module` from `decls` in a background child process (or load it immediately if cached),
/// keeping the calling zygote single-threaded for `fork()`.
pub(super) fn start_hot<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    module: &str,
    name: Ref<'_, Name>,
    decls: &[Ref<'_, lean_rt::views::IrDecl>],
    content: [u8; 32],
) -> HotNative {
    let Some(toolchain) = rt.host.native_lib.clone() else { return HotNative::Skip };
    if native_mode() == NativeMode::Off
        || std::env::var_os("LEAP_HOT_NATIVE").is_some_and(|v| v == "0")
        || decls.is_empty()
        || is_loaded(module)
    {
        return HotNative::Skip;
    }
    let (dir, lib) = lib_path(&toolchain, module, content);
    if lean_native::used(&lib) {
        return HotNative::Ready(load_existing(rt, module, &lib));
    }
    let indirect: FxHashSet<String> = rt.not_from_ir().into_iter().collect();
    let code = emit_code(name, decls, indirect);
    let Ok(ll) = lean_native::write_module_ll(&code, &dir) else { return HotNative::Skip };
    #[cfg(test)]
    {
        if lean_native::build_module_from_ll(&ll, &code.key, code.symbol(), &dir, &lib).is_ok() {
            return HotNative::Ready(load_existing(rt, module, &lib));
        }
        return HotNative::Skip;
    }
    #[cfg(not(test))]
    {
        let Ok(exe) = std::env::current_exe() else {
            let _ = std::fs::remove_file(&ll);
            return HotNative::Skip;
        };
        let child = std::process::Command::new(exe)
            .arg("compile-native")
            .arg(&ll)
            .arg(&code.key)
            .arg(code.symbol())
            .arg(&dir)
            .arg(&lib)
            .stdin(std::process::Stdio::null())
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .spawn();
        match child {
            Ok(child) => HotNative::Compiling(lib, child),
            Err(_) => {
                let _ = std::fs::remove_file(&ll);
                HotNative::Skip
            }
        }
    }
}

/// Same as [`start_hot`] for a non-core dependency image already loaded in `rt.host.im`.
pub(super) fn start_hot_image<C: Core>(rt: &mut Rt<MetaHost<C>>, module: &str) -> HotNative {
    let Some(toolchain) = rt.host.native_lib.clone() else { return HotNative::Skip };
    if native_mode() == NativeMode::Off
        || std::env::var_os("LEAP_HOT_NATIVE").is_some_and(|v| v == "0")
        || is_loaded(module)
    {
        return HotNative::Skip;
    }
    let Some(idx) = rt.host.im.modules().iter().enumerate().find_map(|(i, m)| {
        (!rt.host.core_modules.contains(&i) && lean_rt::name::name_string(m.name) == module).then_some(i)
    }) else {
        return HotNative::Skip;
    };
    let path = rt.host.im.modules()[idx].path.clone();
    let content = match lean_rt::native::image_hash(&path) {
        Ok(h) => h,
        Err(_) => {
            let Ok(mut f) = std::fs::File::open(&path) else { return HotNative::Skip };
            let mut h = blake3::Hasher::new();
            if h.update_reader(&mut f).is_err() { return HotNative::Skip; }
            *h.finalize().as_bytes()
        }
    };
    let (dir, lib) = lib_path(&toolchain, module, content);
    if lean_native::used(&lib) {
        return HotNative::Ready(load_existing(rt, module, &lib));
    }
    // Skip images with @[export] declarations (precompiled::install handles stock-precompiled modules with C shims).
    if let Ok(parts) = rt.host.im.olean(idx)
        && parts.iter().any(|p| !exports(lean_rt::images::Images::entries(p.root, "Lean.exportAttr")).is_empty())
    {
        return HotNative::Skip;
    }
    let indirect: FxHashSet<String> = rt.not_from_ir().into_iter().collect();
    let name = lean_rt::obj::Obj::<Name>::of_str(module);
    let code = {
        let Some(arr) = lean_rt::images::Images::ir_decls(&rt.host.im.modules()[idx]) else { return HotNative::Skip };
        let decls: Vec<_> = arr.iter().collect();
        if decls.is_empty() { return HotNative::Skip; }
        emit_code(name.borrow(), &decls, indirect)
    };
    let Ok(ll) = lean_native::write_module_ll(&code, &dir) else { return HotNative::Skip };
    #[cfg(test)]
    {
        if lean_native::build_module_from_ll(&ll, &code.key, code.symbol(), &dir, &lib).is_ok() {
            return HotNative::Ready(load_existing(rt, module, &lib));
        }
        return HotNative::Skip;
    }
    #[cfg(not(test))]
    {
        let Ok(exe) = std::env::current_exe() else {
            let _ = std::fs::remove_file(&ll);
            return HotNative::Skip;
        };
        let child = std::process::Command::new(exe)
            .arg("compile-native")
            .arg(&ll)
            .arg(&code.key)
            .arg(code.symbol())
            .arg(&dir)
            .arg(&lib)
            .stdin(std::process::Stdio::null())
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .spawn();
        match child {
            Ok(child) => HotNative::Compiling(lib, child),
            Err(_) => {
                let _ = std::fs::remove_file(&ll);
                HotNative::Skip
            }
        }
    }
}

/// `leap-elab compile-native LL KEY SYMBOL DIR LIB`: compile a hot module's LLVM IR into `LIB`.
pub fn compile_native(args: &[String]) {
    let [ll, key, symbol, dir, lib] = args else {
        panic!("leap-elab compile-native LL KEY SYMBOL DIR LIB");
    };
    if let Err(e) = lean_native::build_module_from_ll(
        std::path::Path::new(ll),
        key,
        symbol,
        std::path::Path::new(dir),
        std::path::Path::new(lib),
    ) {
        eprintln!("[native] compile-native {lib}: {e}");
        std::process::exit(1);
    }
}

/// Give the runtime the native code of module `module`, of IR declarations `decls` (an array, borrowed) in entries of
/// content hash `content`: once per process, building its library first when no process has.
pub(super) fn install<C: Core>(rt: &mut Rt<MetaHost<C>>, module: &str, name: Ref<'_, Name>, decls: Ref<'_, Array<Any>>, exports: &[(O, String)], content: [u8; 32]) {
    let Some(toolchain) = rt.host.native_lib.clone() else { return };
    if native_mode() == NativeMode::Off || LOADED.with(|l| l.borrow().contains(module)) { return; }
    LOADED.with(|l| l.borrow_mut().insert(module.to_string()));
    let (dir, lib) = lib_path(&toolchain, module, content);
    build_once(&lib, || {
        // The compile's own instructions are this thread's; its tools' (opt, llc, the linker) are charged with them.
        let own = crate::instr::raw();
        let ((), tools) = crate::instr::charged_tools(|| {
            let decls: Vec<_> = decls.iter().map(|d| d.downcast::<lean_rt::views::IrDecl>().expect("an IR declaration")).collect();
            let code = emit_code(name, &decls, rt.not_from_ir().into_iter().collect());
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
