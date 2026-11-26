//! Links the pinned Lean toolchain's libuv as stock Lean links it: the static library of the pinned toolchain, copied alone into the build's
//! output directory so that the toolchain's other libraries stay off the search path.
use std::path::PathBuf;

fn main() {
    let home = std::env::var("HOME").unwrap();
    let toolchain = include_str!("../lean-meta/lean-toolchain").trim();
    let elan_home = std::env::var_os("ELAN_HOME").map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(home).join(".elan"));
    let name = toolchain.replace('/', "--").replace(':', "---");
    let root = elan_home.join("toolchains").join(name);
    let header = root.join("include/lean/version.h");
    let version_h = std::fs::read_to_string(&header).expect("the pinned toolchain's version.h");
    let prefix = "#define LEAN_PLATFORM_TARGET \"";
    let target = version_h.lines().find_map(|l| l.strip_prefix(prefix)?.strip_suffix('"'))
        .expect("LEAN_PLATFORM_TARGET in version.h");
    println!("cargo:rustc-env=LEAP_PLATFORM_TARGET={target}");
    println!("cargo:rerun-if-changed={}", header.display());
    let lib = root.join("lib/libuv.a");
    println!("cargo:rerun-if-env-changed=ELAN_HOME");
    println!("cargo:rerun-if-changed=../lean-meta/lean-toolchain");
    let out = PathBuf::from(std::env::var("OUT_DIR").unwrap());
    std::fs::copy(&lib, out.join("libuv.a")).unwrap_or_else(|e| panic!("{}: {e}", lib.display()));
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static=uv");
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-changed={}", lib.display());
}
