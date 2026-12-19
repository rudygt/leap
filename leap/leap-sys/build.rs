fn main() {
    println!("cargo:rerun-if-changed=src/allocator.c");
    println!("cargo:rerun-if-changed=src/profile.c");
    let mimalloc = std::env::var_os("DEP_MIMALLOC_INCLUDE_DIR").expect("mimalloc headers");
    cc::Build::new()
        .include(mimalloc)
        .file("src/allocator.c")
        .file("src/profile.c")
        .compile("leap_build_allocator");
    link_libuv();
}

/// Link libuv 1.48 as stock Lean links it: the static library of the toolchain `../lean-meta/lean-toolchain` pins
/// (`leanprover/lean4:vX.Y.Z`, installed by elan), copied alone into the build's output directory so that the
/// toolchain's other libraries stay off the search path. This crate declares libuv's functions (`uv.rs`), so it links
/// the library: a linker that reads archives once, in order (GNU ld, the default on aarch64), needs it after this crate.
fn link_libuv() {
    let pin = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../lean-meta/lean-toolchain");
    println!("cargo:rerun-if-changed={}", pin.display());
    let toolchain = std::fs::read_to_string(&pin).unwrap_or_else(|e| panic!("{}: {e}", pin.display()));
    let version = toolchain.trim().strip_prefix("leanprover/lean4:v")
        .unwrap_or_else(|| panic!("{}: not leanprover/lean4:vX.Y.Z", pin.display()));
    let uv = std::path::PathBuf::from(std::env::var("HOME").unwrap())
        .join(".elan/toolchains").join(format!("leanprover--lean4---v{version}")).join("lib/libuv.a");
    let out = std::path::PathBuf::from(std::env::var("OUT_DIR").unwrap()).join("uv");
    std::fs::create_dir_all(&out).unwrap_or_else(|e| panic!("{}: {e}", out.display()));
    std::fs::copy(&uv, out.join("libuv.a")).unwrap_or_else(|e| panic!("{}: {e}", uv.display()));
    println!("cargo:rerun-if-changed={}", uv.display());
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static=uv");
}
