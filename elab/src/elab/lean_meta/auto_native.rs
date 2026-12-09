//! Demand-driven batched native compilation of hot interpreted Lean IR functions.
//!
//! Functions from non-toolchain modules that are prepared for interpreted execution (`Entry::Ir`) are
//! collected into bounded batches, emitted as LLVM IR chunks (`lean_native::emit_batch`), compiled in
//! a background `leap-elab native-batch` child process (keeping the build zygote single-threaded for
//! `fork()`), and loaded once into the runtime via `Rt::load_native`. Forked lanes inherit the
//! shared read-only `.so` code pages and updated dispatch tables with no extra anonymous memory.
#![forbid(unsafe_code)]

use super::{Meta, NativeMode, native_mode};
use crate::core::Core;
use crate::elab::Elab;
use lean_rt::native::ModuleSource;
use rustc_hash::FxHashSet;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::time::Instant;

/// Minimum remaining unpublished modules to justify starting a new native batch.
const MIN_REMAINING: usize = 32;
/// Minimum interpreted executions before a function seeds demand-driven native compilation.
const HOT_CALLS: u32 = 4;
/// Queue size that triggers an immediate batch compile.
const BATCH_IMMEDIATE: usize = 32;
/// Smaller queue size that triggers a batch compile once several steps have passed without one.
const BATCH_DELAYED: usize = 8;
/// Steps since last batch before `BATCH_DELAYED` fires.
const DELAYED_STEPS: usize = 4;
/// Maximum functions per batch, keeping each LLVM compilation unit small so `opt`/`llc` stays fast
/// and bounded in memory.
const MAX_BATCH_FUNS: usize = 256;
/// Maximum transitive `IrDecl` callees pulled in per hot seed so one large call graph cannot starve others.
const PER_SEED_CALLEES: usize = 48;
/// Target functions per LLVM IR chunk inside a batch.
const CHUNK_FUNS: usize = 64;

struct InFlight {
    child: Child,
    lib: PathBuf,
    dir: PathBuf,
    manifest: PathBuf,
    batch_id: usize,
    nfuns: usize,
    started: Instant,
}

pub struct AutoNative {
    work_root: PathBuf,
    workers: usize,
    /// Functions already queued into `pending` or compiled into a batch.
    queued: FxHashSet<u32>,
    /// Functions already dispatched for compilation in a batch.
    compiled: FxHashSet<u32>,
    pending: Vec<u32>,
    in_flight: Option<InFlight>,
    next_batch: usize,
    steps_since_spawn: usize,
}

impl AutoNative {
    pub fn new(work_root: PathBuf, workers: usize) -> Self {
        Self {
            work_root,
            workers: workers.clamp(1, 3),
            queued: FxHashSet::default(),
            compiled: FxHashSet::default(),
            pending: Vec::new(),
            in_flight: None,
            next_batch: 0,
            steps_since_spawn: 0,
        }
    }

    /// Non-blocking check for a completed background compilation batch; loads its `.so` into the runtime
    /// and immediately starts the next queued batch if enough functions and remaining modules exist.
    pub fn poll<C: Core>(&mut self, e: &mut Elab<C>, remaining: usize) -> bool {
        let Some(job) = self.in_flight.as_mut() else { return false };
        match job.child.try_wait() {
            Ok(Some(status)) => {
                let job = self.in_flight.take().unwrap();
                let _ = std::fs::remove_file(&job.manifest);
                if status.success() && job.lib.is_file() {
                    if let Some(mut meta) = Meta::enter(e) {
                        match meta.rt.load_native(&job.lib, &mut |_| Some(ModuleSource::Declarations)) {
                            Ok(loaded) => {
                                if std::env::var_os("LEAP_NATIVE_REPORT").is_some() {
                                    eprintln!(
                                        "[auto-native] batch #{}: {} functions loaded in {:.2}s",
                                        job.batch_id,
                                        loaded.functions,
                                        job.started.elapsed().as_secs_f64()
                                    );
                                }
                            }
                            Err(err) => {
                                eprintln!("[auto-native] batch #{} load failed ({} functions): {err}", job.batch_id, job.nfuns);
                            }
                        }
                    }
                } else {
                    eprintln!("[auto-native] batch #{} exited with {status}", job.batch_id);
                    let _ = std::fs::remove_dir_all(&job.dir);
                }
                if remaining >= MIN_REMAINING && self.pending.len() >= BATCH_IMMEDIATE && lean_native::tools_opt().is_some() {
                    self.spawn_batch(e);
                }
                true
            }
            Ok(None) => false,
            Err(_) => {
                let job = self.in_flight.take().unwrap();
                let _ = std::fs::remove_dir_all(&job.dir);
                false
            }
        }
    }

    /// Poll any completed batch, collect newly-prepared interpreted functions, and start a background
    /// batch compile when enough hot functions have accumulated and enough work remains.
    pub fn step<C: Core>(&mut self, e: &mut Elab<C>, remaining: usize) {
        if native_mode() != NativeMode::On {
            return;
        }
        self.poll(e, remaining);
        if remaining < MIN_REMAINING {
            return;
        }
        self.steps_since_spawn += 1;
        {
            let Some(meta) = Meta::enter(e) else { return };
            let newly = meta.rt.auto_native_candidates(&mut self.queued, HOT_CALLS);
            self.pending.extend(newly);
        }
        if self.in_flight.is_some() {
            return;
        }
        let ready = self.pending.len() >= BATCH_IMMEDIATE
            || (self.pending.len() >= BATCH_DELAYED && self.steps_since_spawn >= DELAYED_STEPS);
        if !ready || lean_native::tools_opt().is_none() {
            return;
        }
        self.spawn_batch(e);
    }

    fn spawn_batch<C: Core>(&mut self, e: &mut Elab<C>) {
        let emit_start = Instant::now();
        let (ids, chunks) = {
            let Some(meta) = Meta::enter(e) else { return };
            self.pending.retain(|&f| !self.compiled.contains(&f) && meta.rt.auto_native_eligible(f));
            if self.pending.is_empty() {
                return;
            }
            // Always compile the hottest functions first, regardless of when they first became candidates.
            self.pending.sort_unstable_by(|&a, &b| {
                meta.rt.ir_call_count(b).cmp(&meta.rt.ir_call_count(a)).then_with(|| a.cmp(&b))
            });
            let ids = meta.rt.expand_batch_callees(&self.pending, &mut self.compiled, MAX_BATCH_FUNS, PER_SEED_CALLEES);
            if ids.is_empty() {
                return;
            }
            for &f in &ids {
                self.queued.insert(f);
            }
            self.pending.retain(|f| !self.compiled.contains(f));
            let decls: Vec<_> = ids.iter().filter_map(|&f| meta.rt.ir_decl_of(f)).collect();
            if decls.is_empty() {
                return;
            }
            let batch_id = self.next_batch;
            let indirect = meta.rt.all_not_from_ir();
            let nchunks = decls.len().div_ceil(CHUNK_FUNS).clamp(1, self.workers);
            (ids, lean_native::emit_batch(batch_id, &decls, indirect, nchunks))
        };
        let batch_id = self.next_batch;
        self.next_batch += 1;
        self.steps_since_spawn = 0;
        // Release clean file-backed IR pages faulted in while emitting this batch.
        super::release_ir_pages(e);
        if chunks.is_empty() {
            return;
        }
        let dir = self.work_root.join("auto-native").join(format!("batch-{batch_id}"));
        if std::fs::create_dir_all(&dir).is_err() {
            return;
        }
        let lib = dir.join(format!("batch-{batch_id}.so"));
        let manifest = dir.join("manifest.tsv");
        let mut text = format!("{}\t{}\t{}\n", self.workers, lib.display(), dir.display());
        for (i, chunk) in chunks.iter().enumerate() {
            let ll = dir.join(format!("c{i}.ll"));
            let obj = dir.join(format!("c{i}.o"));
            if std::fs::write(&ll, &chunk.ll).is_err() {
                let _ = std::fs::remove_dir_all(&dir);
                return;
            }
            text.push_str(&format!("{}\t{}\t{}\n", chunk.symbol, ll.display(), obj.display()));
        }
        if std::fs::write(&manifest, text).is_err() {
            let _ = std::fs::remove_dir_all(&dir);
            return;
        }
        let Ok(exe) = std::env::current_exe() else {
            let _ = std::fs::remove_dir_all(&dir);
            return;
        };
        match Command::new(exe)
            .arg("native-batch")
            .arg(&manifest)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::inherit())
            .spawn()
        {
            Ok(child) => {
                if std::env::var_os("LEAP_NATIVE_REPORT").is_some() {
                    eprintln!(
                        "[auto-native] batch #{batch_id}: spawned {} functions in {} chunks (emit={:.2}s)",
                        ids.len(),
                        chunks.len(),
                        emit_start.elapsed().as_secs_f64()
                    );
                }
                self.in_flight = Some(InFlight {
                    child,
                    lib,
                    dir,
                    manifest,
                    batch_id,
                    nfuns: ids.len(),
                    started: Instant::now(),
                });
            }
            Err(_) => {
                let _ = std::fs::remove_dir_all(&dir);
            }
        }
    }

    /// Stop any in-flight batch compilation and remove temporary batch artifacts.
    pub fn shutdown(&mut self) {
        if let Some(mut job) = self.in_flight.take() {
            let _ = job.child.kill();
            let _ = job.child.wait();
        }
        let _ = std::fs::remove_dir_all(self.work_root.join("auto-native"));
    }
}

impl Drop for AutoNative {
    fn drop(&mut self) {
        self.shutdown();
    }
}

/// Entry point for `leap-elab native-batch MANIFEST`.
pub fn run_batch_cmd(args: &[String]) {
    let manifest = args.first().expect("leap-elab native-batch MANIFEST");
    if let Err(err) = lean_native::run_batch(Path::new(manifest)) {
        eprintln!("[auto-native] compile failed: {err}");
        std::process::exit(1);
    }
}
