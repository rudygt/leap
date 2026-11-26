use std::{fs, path::Path, process::Command};

fn bytes(hash: &mut blake3::Hasher, value: &[u8]) {
    hash.update(&(value.len() as u64).to_le_bytes());
    hash.update(value);
}

fn input(hash: &mut blake3::Hasher, path: &Path) {
    println!("cargo:rerun-if-changed={}", path.display());
    bytes(hash, path.as_os_str().as_encoded_bytes());
    if path.is_dir() {
        let mut entries: Vec<_> = fs::read_dir(path).unwrap().map(|e| e.unwrap().path()).collect();
        entries.sort();
        for entry in entries { input(hash, &entry); }
    } else {
        bytes(hash, &fs::read(path).unwrap());
    }
}

fn main() {
    let mimalloc = std::env::var_os("DEP_MIMALLOC_INCLUDE_DIR").expect("mimalloc headers");
    cc::Build::new().include(mimalloc).file("src/build/allocator.c").compile("leap_build_allocator");
    let mut hash = blake3::Hasher::new();
    for path in ["build.rs", "Cargo.toml", "Cargo.lock", "src", "lean-meta/LeapMeta.lean", "lean-meta/lean-toolchain",
        "lean-rt/build.rs", "lean-rt/Cargo.toml", "lean-rt/Cargo.lock", "lean-rt/src",
        "../kernel/build.rs", "../kernel/Cargo.toml", "../kernel/Cargo.lock", "../kernel/src"]
    {
        input(&mut hash, Path::new(path));
    }
    let rustc = std::env::var_os("RUSTC").unwrap();
    let version = Command::new(rustc).arg("-vV").output().unwrap();
    assert!(version.status.success());
    bytes(&mut hash, &version.stdout);
    for name in ["TARGET", "PROFILE", "OPT_LEVEL", "DEBUG", "CARGO_ENCODED_RUSTFLAGS", "RUSTFLAGS",
        "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER", "CARGO_INCREMENTAL"]
    {
        println!("cargo:rerun-if-env-changed={name}");
        bytes(&mut hash, name.as_bytes());
        bytes(&mut hash, std::env::var(name).unwrap_or_default().as_bytes());
    }
    let mut config: Vec<_> = std::env::vars().filter(|(key, _)| key.starts_with("CARGO_CFG_")
        || key.starts_with("CARGO_FEATURE_") || key.starts_with("CARGO_PROFILE_")).collect();
    config.sort();
    for (key, value) in config {
        println!("cargo:rerun-if-env-changed={key}");
        bytes(&mut hash, key.as_bytes());
        bytes(&mut hash, value.as_bytes());
    }
    println!("cargo:rustc-env=LEAP_BUILD_ID={}", hash.finalize());
    // The sources that define what a module artifact's sections hold and how they are read: a reader of another
    // fingerprint refuses the artifact's dependency set.
    let mut format = blake3::Hasher::new();
    for path in ["src/artifact.rs", "src/build/module_data.rs", "src/build/write.rs", "src/ingest.rs", "src/record.rs",
        "src/parse/state.rs", "lean-rt/src/region.rs", "../kernel/src/artifact"]
    {
        input(&mut format, Path::new(path));
    }
    println!("cargo:rustc-env=LEAP_ARTIFACT_FORMAT={}", format.finalize());
}
