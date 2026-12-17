//! Production parallel proof worker pool for intra-module async theorem proofs and stateless frontend linters.
#![forbid(unsafe_code)]
use super::Elab;
use super::branch_result::{BranchAuxDecl, BranchElaborated, BranchTransientHeader};
use super::branch_scope::BranchNativeScope;
use super::decl::{AsyncProofCommit, DeclBodyInputs, DeclKind, Elaborated, PreDefGroup, PreDefRealization};
use super::info_tree::{Context, Info, Tree};
use super::lean_meta::{self, BranchInfoTrees, BranchScopeOptions, ProofRuntime, PureNodeCache};
use super::proof_signature::{BranchProofSignature, ProofStepCapture, ProofStepLog};
use super::proof_worker::ProofPool;
use crate::branch_terms::{BranchSyntax, BranchTerms, TermRoots};

/// Fixed deterministic sliding window of pending proofs between barriers.
/// Keeping commits deterministic (never polling `try_recv()` for proof commits) ensures
/// identical `.oleap` artifacts across runs and across worker counts.
pub(crate) const COMMIT_WINDOW: usize = 32;

struct RealizationEffects {
    names: BranchTerms,
    inline_marks: Vec<(u32, u8, bool)>,
    implemented_by: Vec<(u32, u32)>,
    compile_groups: Vec<(Vec<u32>, super::CompileErrors, Option<u32>)>,
    records_bytes: Vec<u8>,
}
use crate::core::Core as _;
use crate::env::{Const, Store};
use crate::expr::Expr;
use crate::meta::{Ex, Meta as NativeMeta, ProofModuleBase, R};
use crate::modules::Exported;
use crate::name::Name;
use crate::syntax::Syntax;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::VecDeque;
use std::sync::mpsc::{Receiver, Sender, TryRecvError, channel};
use std::sync::{Arc, Mutex};
use std::time::Instant;

struct ProofCommitPacket {
    result: Result<BranchElaborated, String>,
    aux_decls: Vec<BranchAuxDecl>,
    realized_consts: Option<(Vec<u8>, Vec<Exported>)>,
    realization_effects: Option<RealizationEffects>,
    rendered_errors: Vec<String>,
    messages: Vec<String>,
    worker_elab_us: u64,
}

enum InlineLintAttach {
    /// Run stateless frontend linters right on the proof worker that already holds the proof's `InfoTree`s.
    Run {
        stx: BranchSyntax,
        header_info: Option<BranchInfoTrees>,
        native_scope: BranchNativeScope,
        options: BranchScopeOptions,
    },
    /// Synchronous fallback on the command thread needs the proof's converted `BranchInfoTrees` back.
    ReturnInfo(Sender<Result<(Option<BranchInfoTrees>, u64, u64), String>>),
}

struct PendingProof {
    decl_name: Name,
    ty: Expr,
    private_proof: bool,
    cmd_id: usize,
    receiver: Receiver<Result<ProofCommitPacket, String>>,
    fallback_info_rx: Option<Receiver<Result<(Option<BranchInfoTrees>, u64, u64), String>>>,
}

struct LintJobPacket {
    target_step: usize,
    step_log: ProofStepLog,
    transient: BranchTransientHeader,
    native_scope: BranchNativeScope,
    options: BranchScopeOptions,
    stx: BranchSyntax,
    header_info: Option<BranchInfoTrees>,
    proof_infos: Vec<BranchInfoTrees>,
}

struct LintResultPacket {
    entries: Vec<lean_rt::obj::PublishedObj>,
    errors: Vec<String>,
    messages: Vec<String>,
    worker_iconv_us: u64,
    worker_lint_us: u64,
}

struct WaitingLint {
    cmd_id: usize,
    remaining_proofs: usize,
    packet: LintJobPacket,
}

struct PendingLint {
    cmd_id: usize,
    cmd_index: usize,
    cmd_line: usize,
    cmd_kind: Option<String>,
    receiver: Receiver<Result<LintResultPacket, String>>,
}

struct InlineLintHandle {
    cmd_id: usize,
    attach_tx: Sender<InlineLintAttach>,
    lint_rx: Receiver<Result<LintResultPacket, String>>,
}

/// Ordered per-command message and error buckets so async proofs and async linters emit diagnostics
/// in exact source order at end of file.
#[derive(Default)]
struct CommandBucket {
    main_messages: Vec<String>,
    proof_messages: Vec<String>,
    lint_messages: Vec<String>,
    lint_index: usize,
    errors: Vec<String>,
    cmd_index: usize,
    cmd_line: usize,
    cmd_kind: Option<String>,
}

#[derive(Default)]
struct PoolStats {
    dispatched: usize,
    refused: usize,
    committed: usize,
    lints_dispatched: usize,
    lints_inline: usize,
    lints_completed: usize,
    capture_us: u64,
    cap_mod_us: u64,
    cap_trans_us: u64,
    cap_scope_us: u64,
    cap_realize_us: u64,
    cap_ext_us: u64,
    cap_body_us: u64,
    cap_other_us: u64,
    lint_capture_us: u64,
    drain_wait_us: u64,
    lint_wait_us: u64,
    worker_elab_us: u64,
    worker_iconv_us: u64,
    worker_icap_us: u64,
    worker_lint_us: u64,
}

/// Error returned when a deferred async proof or async linter produced diagnostics.
pub(crate) struct DeferredCommandError {
    pub command: usize,
    pub line: usize,
    pub kind: Option<String>,
    pub reason: String,
}

/// Per-module production parallel proof and stateless frontend linter worker session.
pub(crate) struct ProofPoolSession {
    base: ProofModuleBase,
    rec_eqn_infos: FxHashMap<Name, Arc<super::predef::fun_ind::RecEqnInfo>>,
    project_options: Vec<(String, String)>,
    module_name: String,
    is_module: bool,
    file_name: String,
    file_text: std::sync::Arc<str>,
    settings: Option<String>,
    max_workers: usize,
    step_log: ProofStepLog,
    capture: ProofStepCapture,
    main_info_verifier: Option<lean_rt::containers::SendVerifier>,
    main_info_pure_cache: PureNodeCache,
    captured_runtime: Option<ProofRuntime>,
    step_log_pruned: usize,
    pending_proofs: VecDeque<PendingProof>,
    waiting_lints: VecDeque<WaitingLint>,
    pending_lints: VecDeque<PendingLint>,
    // Drop the sender before the pool joins its threads, including on early errors.
    inline_lint: Option<InlineLintHandle>,
    pool: Option<ProofPool>,
    buckets: Vec<CommandBucket>,
    deferred_driver_patches: Vec<(Name, Const, Vec<Name>, Vec<Const>, Vec<Const>)>,
    current_cmd_id: usize,
    current_cmd_proofs: usize,
    next_worker_epoch: usize,
    inline_theorems: usize,
    inline_body_us: u64,
    activated: bool,
    stats: PoolStats,
}

impl ProofPoolSession {
    pub(crate) fn configured_workers() -> usize {
        let cpus = std::thread::available_parallelism().map_or(4, |n| n.get());
        cpus.saturating_sub(2).clamp(1, 3)
    }

    pub(crate) fn prepare(
        e: &mut Elab<NativeMeta>,
        module_name: &str,
        is_module: bool,
        file: &std::path::Path,
        text: &str,
        settings: Option<&str>,
    ) -> Option<Self> {
        let max_workers = Self::configured_workers();
        if max_workers == 0 || text.len() < 4096 {
            return None;
        }
        e.m.st.ex.rewind();
        e.m.st.lv.rewind();
        let base = e.m.snapshot_for_proof_worker();
        Some(Self {
            base,
            rec_eqn_infos: e.rec_eqn_infos.clone(),
            project_options: e.project_options.clone(),
            module_name: module_name.to_owned(),
            is_module,
            file_name: file.to_string_lossy().into_owned(),
            file_text: std::sync::Arc::from(text),
            settings: settings.map(str::to_owned),
            max_workers,
            step_log: Arc::new(Mutex::new(Vec::new())),
            capture: ProofStepCapture::default(),
            main_info_verifier: None,
            main_info_pure_cache: PureNodeCache::default(),
            captured_runtime: None,
            step_log_pruned: 0,
            pool: None,
            pending_proofs: VecDeque::new(),
            waiting_lints: VecDeque::new(),
            pending_lints: VecDeque::new(),
            inline_lint: None,
            buckets: Vec::new(),
            deferred_driver_patches: Vec::new(),
            current_cmd_id: 0,
            current_cmd_proofs: 0,
            next_worker_epoch: 1 << 26,
            inline_theorems: 0,
            inline_body_us: 0,
            activated: false,
            stats: PoolStats::default(),
        })
    }

    pub(super) fn record_inline_theorem(&mut self, elapsed_us: u64) {
        self.inline_theorems += 1;
        self.inline_body_us += elapsed_us;
        if self.inline_theorems >= 8 || (self.inline_theorems >= 4 && self.inline_body_us >= 250_000) {
            self.activated = true;
        }
    }

    pub(crate) fn begin_command(&mut self, cmd_index: usize, cmd_line: usize, cmd_kind: Option<String>) {
        // Drop any unattached inline lint handle from a previous command so its worker never blocks.
        self.inline_lint = None;
        self.current_cmd_id = self.buckets.len();
        self.current_cmd_proofs = 0;
        self.buckets.push(CommandBucket {
            cmd_index,
            cmd_line,
            cmd_kind,
            ..Default::default()
        });
    }

    pub(crate) fn record_sync_command_messages(&mut self, messages: Vec<String>) {
        if let Some(b) = self.buckets.get_mut(self.current_cmd_id) {
            b.main_messages.extend(messages);
        }
    }

    pub(crate) fn has_pending(&self) -> bool {
        !self.pending_proofs.is_empty() || !self.waiting_lints.is_empty() || !self.pending_lints.is_empty()
    }

    pub(crate) fn oldest_pending_name(&self) -> Option<Name> {
        self.pending_proofs.front().map(|p| p.decl_name)
    }

    fn in_flight(&self) -> usize {
        self.pending_proofs.len() + self.pending_lints.len()
    }

    fn ensure_worker_capacity(&mut self, e: &mut Elab<NativeMeta>, extra: usize) -> Result<&mut ProofPool, String> {
        let in_flight = self.in_flight() + extra;
        let pool = self.pool.get_or_insert_with(|| ProofPool::new(self.max_workers));
        if let Some(min_step) = pool.min_worker_step() && min_step > self.step_log_pruned {
            let mut log = self.step_log.lock().expect("proof step log lock");
            let end = min_step.min(log.len());
            for slot in &mut log[self.step_log_pruned..end] {
                *slot = None;
            }
            self.step_log_pruned = end;
        }
        if pool.needs_worker(in_flight) {
            if self.captured_runtime.is_none() {
                self.captured_runtime = Some(ProofRuntime::capture(e)?);
            }
            let mut runtime = self.captured_runtime.as_ref().expect("captured proof runtime").clone();
            let import_built = runtime.take_import_built();
            let base = self.base.clone();
            let rec_eqn_infos = self.rec_eqn_infos.clone();
            let project_options = self.project_options.clone();
            let module_name = self.module_name.clone();
            let is_module = self.is_module;
            let file_name = self.file_name.clone();
            let file_text = self.file_text.clone();
            let settings = self.settings.clone();
            pool.spawn_worker(move || {
                let lifetime = runtime.install()?;
                let m = base.install();
                let mut elab = Elab::new(m);
                elab.rec_eqn_infos = rec_eqn_infos;
                elab.project_options = project_options;
                let (view, order) = (elab.m.module_view(), elab.m.module_import_order());
                lean_meta::enter_module(&elab, &view, &order);
                let mod_n = elab.m.st.names.of(&module_name);
                elab.new_file(mod_n, is_module);
                elab.file_text = file_text.clone();
                elab.file_lines = crate::parse::engine::line_starts(&file_text);
                lean_meta::begin_proof_module(&mut elab, &file_name, &file_text, settings.as_deref())?;
                lean_meta::install_worker_import_built(&mut elab, import_built)?;
                elab.m.project_opts = crate::meta::Opts::default();
                for (k, v) in &elab.project_options { elab.m.project_opts.set(k, v); }
                elab.m.opts = elab.m.project_opts;
                Ok((elab, lifetime))
            })?;
        }
        Ok(self.pool.as_mut().expect("initialized proof pool"))
    }

}

/// Dispatch an eligible theorem body onto the production `ProofPool`, returning a stub `Elaborated`
/// so the command thread immediately registers the theorem's signature and continues.
pub(super) fn try_dispatch_eligible_body(
    e: &mut Elab<NativeMeta>,
    inputs: &DeclBodyInputs,
    commit: &AsyncProofCommit,
) -> R<Option<Elaborated>> {
    // A Lean caller can inspect its nested command's snapshot tasks and info
    // trees immediately on return, before the frontend commits this command.
    if e.info_readers != 0 || e.in_example || e.m.opts().proof_as_sorry || e.m.opts().in_server {
        return Ok(None);
    }
    let Some(mut session) = e.proof_pool.take() else {
        return Ok(None);
    };
    if !session.activated {
        e.proof_pool = Some(session);
        return Ok(None);
    }
    let t0 = Instant::now();
    let captured = BranchProofSignature::capture_incremental(
        e,
        inputs,
        commit,
        &mut session.capture,
        &session.step_log,
    );
    let (sig, timing) = match captured {
        Ok(ok) => ok,
        Err(_) => {
            session.stats.refused += 1;
            e.proof_pool = Some(session);
            return Ok(None);
        }
    };
    session.stats.capture_us += t0.elapsed().as_micros() as u64;
    session.stats.cap_mod_us += timing.mod_delta_us;
    session.stats.cap_trans_us += timing.trans_us;
    session.stats.cap_scope_us += timing.scope_us;
    session.stats.cap_realize_us += timing.realize_us;
    session.stats.cap_ext_us += timing.ext_states_us;
    session.stats.cap_body_us += timing.body_us;
    session.stats.cap_other_us += timing.other_us;

    let cmd_info_epoch = if commit.info_enabled {
        e.lean_meta_next_info_epoch()
    } else {
        0
    };
    let header_fvar_limit = e.m.fvars.len() as u32;
    let worker_epoch = session.next_worker_epoch;
    session.next_worker_epoch = session.next_worker_epoch.wrapping_add(1);
    let info_enabled = commit.info_enabled;

    let cmd_id = session.current_cmd_id;
    let (proof_tx, proof_rx) = channel::<Result<ProofCommitPacket, String>>();
    let (attach_tx, attach_rx) = channel::<InlineLintAttach>();
    let (lint_tx, lint_rx) = channel::<Result<LintResultPacket, String>>();

    // If a command has >1 async theorems, drop inline attach on the first and request ReturnInfo on fallback.
    let mut fallback_info_rx = None;
    if session.current_cmd_proofs == 0 {
        session.inline_lint = Some(InlineLintHandle { cmd_id, attach_tx, lint_rx });
    } else {
        // Multi-theorem command: convert first theorem's handle to ReturnInfo and this theorem too.
        if let Some(prev) = session.inline_lint.take() {
            let (itx, irx) = channel();
            let _ = prev.attach_tx.send(InlineLintAttach::ReturnInfo(itx));
            if let Some(p) = session.pending_proofs.iter_mut().rev().find(|p| p.cmd_id == prev.cmd_id) {
                p.fallback_info_rx = Some(irx);
            }
        }
        let (itx, irx) = channel();
        let _ = attach_tx.send(InlineLintAttach::ReturnInfo(itx));
        fallback_info_rx = Some(irx);
    }

    let submit_res = session.ensure_worker_capacity(e, 1).and_then(|pool| {
        pool.submit_stateful(move |worker, cursor| {
            run_pool_job(
                sig,
                worker,
                cursor,
                info_enabled,
                header_fvar_limit,
                cmd_info_epoch,
                worker_epoch,
                proof_tx,
                attach_rx,
                lint_tx,
            );
        })
    });
    if submit_res.is_err() {
        session.inline_lint = None;
        session.stats.refused += 1;
        e.proof_pool = Some(session);
        return Ok(None);
    }

    let decl_name = commit.decl_name;
    let check_res = e.ensure_eqn_reserved_names_available(decl_name);
    if let Err(ex) = check_res {
        session.inline_lint = None;
        e.proof_pool = Some(session);
        return Err(ex);
    }

    let exported = e.aux_export(decl_name, super::decl::AuxKind::Thm);
    let effective_export = match e.private_decl_export(decl_name) {
        Some(Exported::AsIs) => Exported::Axiom,
        Some(exp) => exp,
        None => exported,
    };
    let private_proof = effective_export == Exported::Absent;

    let mut group = PreDefGroup {
        members: vec![(decl_name, inputs.modifiers.attrs.clone())],
        docs: inputs.modifiers.doc.clone().map(|d| vec![(decl_name, d, Syntax::missing())]).unwrap_or_default(),
        ..Default::default()
    };
    group.realizations.extend([
        PreDefRealization::SaveOptions(decl_name),
        PreDefRealization::Enable(decl_name),
    ]);

    e.proof_branch_starts.insert(decl_name, e.effects.consts.len());
    e.branch_decls.insert(decl_name);
    e.pending_proof_names.insert(decl_name);

    let placeholder_name = e.m.st.names.of("_leap_pending_proof");
    let placeholder = e.m.st.cnst(placeholder_name, &[]);
    let stub = Elaborated {
        all: crate::env::Block::Alone,
        lparams: commit.lparams.clone(),
        ty: commit.ty,
        value: placeholder,
        kind: DeclKind::Theorem,
        aux_before: e.aux_decls.len(),
        hints: None,
        exported,
        groups: vec![group],
    };

    session.current_cmd_proofs += 1;
    session.pending_proofs.push_back(PendingProof {
        decl_name,
        ty: commit.ty,
        private_proof,
        cmd_id,
        receiver: proof_rx,
        fallback_info_rx,
    });
    session.stats.dispatched += 1;
    e.proof_pool = Some(session);
    Ok(Some(stub))
}

fn syntax_contains_kind(stx: &Syntax, kind: Name) -> bool {
    if stx.kind() == kind {
        return true;
    }
    stx.args().iter().any(|a| syntax_contains_kind(a, kind))
}

fn trace_elab_info_enabled(e: &Elab<NativeMeta>) -> bool {
    let check = |k: &str| e.scope_option(k).as_deref() == Some("true");
    check("trace.Elab.info") || check("trace.Elab") || check("trace.all")
}

/// Request proof `BranchInfoTrees` back for synchronous fallback linting on the command thread.
pub(crate) fn request_sync_fallback_info(e: &mut Elab<NativeMeta>) {
    let Some(session) = e.proof_pool.as_mut() else { return };
    if let Some(handle) = session.inline_lint.take() {
        let (itx, irx) = channel();
        let _ = handle.attach_tx.send(InlineLintAttach::ReturnInfo(itx));
        if let Some(p) = session.pending_proofs.iter_mut().rev().find(|p| p.cmd_id == handle.cmd_id) {
            p.fallback_info_rx = Some(irx);
        }
    }
}

/// Try to offload stateless frontend linters for the just-finished command onto `ProofPool`.
/// For single-theorem commands (420/420 in DagSim), attaches the tiny header info directly to the
/// proof worker so it lints in-place with zero `BranchInfoTrees` transport of the proof tree and
/// zero `capture_lint_env` overhead!
pub(crate) fn try_offload_command_linters(
    e: &mut Elab<NativeMeta>,
    top_ref: &Syntax,
    cmd_index: usize,
    cmd_line: usize,
    cmd_kind: Option<String>,
) -> Result<bool, String> {
    if !e.proof_pool.as_ref().is_some_and(|p| p.activated && p.stats.dispatched > 0) || trace_elab_info_enabled(e) {
        request_sync_fallback_info(e);
        return Ok(false);
    }
    let guard_kind = e.m.st.names.of("Lean.guardMsgsCmd");
    if syntax_contains_kind(top_ref, guard_kind) {
        request_sync_fallback_info(e);
        return Ok(false);
    }
    if !e.lean_meta_can_async_lint() {
        request_sync_fallback_info(e);
        return Ok(false);
    }
    let Some(mut session) = e.proof_pool.take() else {
        return Ok(false);
    };

    let t0 = Instant::now();
    let header_info = match e.lean_meta_capture_command_info(
        &mut session.main_info_verifier,
        &mut session.main_info_pure_cache,
    ) {
        Ok(h) => h,
        Err(_) => {
            e.proof_pool = Some(session);
            request_sync_fallback_info(e);
            return Ok(false);
        }
    };
    let cmd_id = session.current_cmd_id;

    // Fast path: single-theorem command — attach directly to the proof worker already running this theorem!
    if session.current_cmd_proofs == 1
        && session.inline_lint.as_ref().is_some_and(|h| h.cmd_id == cmd_id)
    {
        let native_scope = match BranchNativeScope::capture(&e.scope, &e.m, &e.file_text) {
            Ok(ns) => ns,
            Err(_) => {
                e.proof_pool = Some(session);
                request_sync_fallback_info(e);
                return Ok(false);
            }
        };
        let options = match lean_meta::with_proof_runtime(e, |rt| {
            BranchScopeOptions::capture(rt).map_err(|lean_rt::interp::Trap(m)| m)
        }) {
            Some(Ok(opts)) => opts,
            _ => {
                e.proof_pool = Some(session);
                request_sync_fallback_info(e);
                return Ok(false);
            }
        };
        let stx = BranchSyntax::capture(top_ref, &e.m.st, &e.file_text);
        session.stats.lint_capture_us += t0.elapsed().as_micros() as u64;
        session.buckets[cmd_id].lint_index = e.lean_meta_record_frontend_lint_cmd(top_ref)?;

        let handle = session.inline_lint.take().expect("checked inline_lint");
        let _ = handle.attach_tx.send(InlineLintAttach::Run {
            stx,
            header_info,
            native_scope,
            options,
        });
        session.pending_lints.push_back(PendingLint {
            cmd_id,
            cmd_index,
            cmd_line,
            cmd_kind,
            receiver: handle.lint_rx,
        });
        session.stats.lints_dispatched += 1;
        session.stats.lints_inline += 1;
        e.proof_pool = Some(session);
        return Ok(true);
    }

    // General path: 0-theorem commands (`def`, `structure`, `open`, ...) or multi-theorem commands.
    let env_cap = BranchProofSignature::capture_lint_env(e, &mut session.capture, &session.step_log);
    let (target_step, transient, native_scope, options) = match env_cap {
        Ok(v) => v,
        Err(_) => {
            e.proof_pool = Some(session);
            request_sync_fallback_info(e);
            return Ok(false);
        }
    };
    let stx = BranchSyntax::capture(top_ref, &e.m.st, &e.file_text);
    session.stats.lint_capture_us += t0.elapsed().as_micros() as u64;
    session.buckets[cmd_id].lint_index = e.lean_meta_record_frontend_lint_cmd(top_ref)?;

    let remaining_proofs = session.pending_proofs.iter().filter(|p| p.cmd_id == cmd_id).count();
    let packet = LintJobPacket {
        target_step,
        step_log: Arc::clone(&session.step_log),
        transient,
        native_scope,
        options,
        stx,
        header_info,
        proof_infos: Vec::new(),
    };
    if remaining_proofs == 0 {
        let rx = session.ensure_worker_capacity(e, 1)?.submit_stateful(move |worker, cursor| {
            run_lint_job(packet, worker, cursor)
        })?;
        session.pending_lints.push_back(PendingLint {
            cmd_id,
            cmd_index,
            cmd_line,
            cmd_kind,
            receiver: rx,
        });
        session.stats.lints_dispatched += 1;
    } else {
        session.waiting_lints.push_back(WaitingLint {
            cmd_id,
            remaining_proofs,
            packet,
        });
    }
    e.proof_pool = Some(session);
    Ok(true)
}

#[allow(clippy::too_many_arguments)]
fn run_pool_job(
    sig: BranchProofSignature,
    e: &mut Elab<NativeMeta>,
    cursor: &mut super::proof_worker::WorkerCursor,
    info_enabled: bool,
    header_fvar_limit: u32,
    cmd_info_epoch: u64,
    worker_epoch: usize,
    proof_tx: Sender<Result<ProofCommitPacket, String>>,
    attach_rx: Receiver<InlineLintAttach>,
    lint_tx: Sender<Result<LintResultPacket, String>>,
) {
    lean_meta::sync_worker_local_registry(e);
    if let Err(err) = BranchProofSignature::advance_worker(&sig.step_log, sig.target_step, e, cursor) {
        let _ = proof_tx.send(Err(err.clone()));
        let _ = lint_tx.send(Err(err));
        return;
    }
    let perm_records_len = e.module_records.len();
    let saved_eqn_owner = e.eqn_thm_owner.clone();
    let _ = e.with_discarded_environment(|e| {
        let (body, commit, inherited) = match sig.install_transient(e) {
            Ok(v) => v,
            Err(err) => {
                let _ = proof_tx.send(Err(err.clone()));
                let _ = lint_tx.send(Err(err));
                return Ok(());
            }
        };
        e.m.clear_proof_caches();
        let decl_name = commit.decl_name;
        let val_stx = body.val.clone();
        e.info.enabled = info_enabled;
        e.info.trees.clear();
        e.info.assignment.clear();
        let info_start = e.info.trees.len();
        let env_len_before = e.m.env.len();
        let adopted_before: FxHashSet<usize> = e.m.modules.as_ref()
            .and_then(|mods| mods.current.map(|cur| mods.adopted_by(cur).into_iter().map(|(i, _)| i).collect()))
            .unwrap_or_default();
        let aux_before_names: FxHashSet<Name> = e.m.aux.entries().map(|(c, _)| c.name).collect();
        let inline_before = e.inline_marks.len();
        let impl_before = e.implemented_by.len();
        let compile_before = e.compile_queue.len();
        let entries_before = e.effects.entries.len();
        let new_entries_before = e.new_entries.len();
        let aux_restore_before = e.aux_restore.len();

        let te0 = Instant::now();
        let out = inherited.with(|| {
            e.in_task_log(|me| {
                me.elaborate_decl_body(body).and_then(|proof| {
                    me.commit_async_decl_body(proof, commit)
                }).or_else(|ex| {
                    me.log_exception(ex)?;
                    Err(Ex::abort())
                })
            })
        });
        let worker_elab_us = te0.elapsed().as_micros() as u64;

        // Realizations can append an environment entry, adopt an import or create an auxiliary.
        let realized_consts = {
            let env_len_after = e.m.env.len();
            let mut cs: Vec<Const> = Vec::new();
            let mut by_name: FxHashMap<Name, Exported> = Default::default();
            let modules = e.m.modules.as_ref().expect("proof worker in module");
            let current = modules.current.expect("proof worker current module");
            if env_len_after > env_len_before {
                for i in env_len_before..env_len_after {
                    let c = e.m.env.at(&e.m.st, i);
                    let exp = modules.exported_form(current, i).unwrap_or(Exported::Absent);
                    by_name.insert(c.name, exp);
                    cs.push(c.clone());
                }
            }
            for (i, exp) in modules.adopted_by(current) {
                if !adopted_before.contains(&i) {
                    let c = e.m.env.at(&e.m.st, i);
                    if !by_name.contains_key(&c.name) {
                        by_name.insert(c.name, exp);
                        cs.push(c.clone());
                    }
                }
            }
            let mut aux_new: Vec<(String, Const, Exported)> = Vec::new();
            for (c, exp) in e.m.aux.entries() {
                if !aux_before_names.contains(&c.name) && !by_name.contains_key(&c.name) {
                    by_name.insert(c.name, exp);
                    aux_new.push((e.m.st.names.display(c.name).to_string(), c.clone(), exp));
                }
            }
            aux_new.sort_by(|a, b| a.0.cmp(&b.0));
            for (_, c, _) in aux_new {
                cs.push(c);
            }
            if cs.is_empty() {
                None
            } else {
                let refs: Vec<&Const> = cs.iter().collect();
                let (bytes, ordered) = crate::build::write::Writer::transport_ordered(&e.m.st, &refs);
                let ordered_exps: Vec<Exported> = ordered.iter().map(|c| by_name[&c.name]).collect();
                Some((bytes, ordered_exps))
            }
        };

        let realization_effects = {
            let new_inlines = &e.inline_marks[inline_before..];
            let new_impls = &e.implemented_by[impl_before..];
            let new_compiles = &e.compile_queue[compile_before..];
            let mut new_recs: Vec<crate::record::Record> = e.module_records[perm_records_len..].to_vec();
            new_recs.extend(e.effects.entries.visible_since(entries_before).cloned());
            new_recs.extend(e.new_entries.visible_since(new_entries_before).cloned());
            for reg in &e.aux_restore[aux_restore_before..] {
                if reg.suspended.is_none()
                    && let Some(rec) = e.aux_record(&reg.restore)
                    && !new_recs.contains(&rec)
                {
                    new_recs.push(rec);
                }
            }
            if new_inlines.is_empty() && new_impls.is_empty() && new_compiles.is_empty() && new_recs.is_empty() {
                None
            } else {
                let mut names_vec: Vec<Name> = Vec::new();
                let mut name_idx = |n: Name| -> u32 {
                    let i = names_vec.len() as u32;
                    names_vec.push(n);
                    i
                };
                let inline_marks: Vec<(u32, u8, bool)> = new_inlines.iter().map(|&(n, k, a)| (name_idx(n), k, a)).collect();
                let implemented_by: Vec<(u32, u32)> = new_impls.iter().map(|&(n, imp)| (name_idx(n), name_idx(imp))).collect();
                let compile_groups: Vec<(Vec<u32>, super::CompileErrors, Option<u32>)> = new_compiles.iter().map(|g| {
                    let ns = g.names.iter().map(|&n| name_idx(n)).collect();
                    let rf = g.realized_for.map(&mut name_idx);
                    (ns, g.errors, rf)
                }).collect();
                let names = BranchTerms::capture(&e.m.st, &TermRoots { names: names_vec, levels: Vec::new(), exprs: Vec::new() });
                let records_bytes = if new_recs.is_empty() {
                    Vec::new()
                } else {
                    crate::record_bin::encode(&e.m.st.names, &new_recs)
                };
                Some(RealizationEffects {
                    names,
                    inline_marks,
                    implemented_by,
                    compile_groups,
                    records_bytes,
                })
            }
        };
        e.inline_marks.truncate(inline_before);
        e.implemented_by.truncate(impl_before);
        e.compile_queue.truncate(compile_before);

        let aux_decls: Vec<BranchAuxDecl> = e.aux_decls.iter().map(|a| {
            BranchAuxDecl::capture(
                a,
                &e.m.st,
                e.branch_decls.contains(&a.name),
                e.branch_realized.contains(&a.name),
            )
        }).collect();
        let rendered_errors = e.command_logged_errors();
        let messages = e.take_module_messages();

        // Save theorem Const for optional in-place linting before moving `out` into `BranchElaborated`.
        let thm_const_for_lint = out.as_ref().ok().map(|el| {
            let ty = crate::env::strip_unexported_mdata(&mut e.m.st, el.ty);
            let val = crate::env::strip_unexported_mdata(&mut e.m.st, el.value);
            (
                Const {
                    name: decl_name,
                    lparams: el.lparams.clone(),
                    ty,
                    kind: crate::env::Kind::Thm { value: val.into(), all: el.all.clone() },
                    unsafe_: false,
                },
                el.exported,
            )
        });
        let result = match out {
            Ok(el) => Ok(BranchElaborated::capture(el, &e.m.st, &e.file_text)),
            Err(ex) => Err(format!("{ex:?}")),
        };

        // A task reachable from a shared reference must finish before this
        // worker parks waiting for the command thread's lint decision.
        if let Err(error) = lean_meta::finish_worker_tasks(e) {
            let _ = proof_tx.send(Err(error.clone()));
            let _ = lint_tx.send(Err(error));
            return Ok(());
        }
        let _ = proof_tx.send(Ok(ProofCommitPacket {
            result,
            aux_decls,
            realized_consts,
            realization_effects,
            rendered_errors,
            messages,
            worker_elab_us,
        }));

        // Wrap proof InfoTrees in `AsyncBody` while still on this worker.
        if info_enabled {
            let children = e.info.trees.split_off(info_start);
            let body_tree = Tree::Node(Info::AsyncBody { stx: val_stx }, children);
            let context = match e.lean_meta_command_info_context() {
                Some(Ok(context)) => Context::SavedCommand(context),
                Some(Err(_)) | None => Context::Command,
            };
            e.info.trees.push(Tree::Context(context, Box::new(body_tree)));
        }

        match attach_rx.recv() {
            Ok(InlineLintAttach::Run { stx, header_info, native_scope, options }) => {
                let res = (|| -> Result<LintResultPacket, String> {
                    let (proof_trees, worker_iconv_us) = if info_enabled {
                        e.lean_meta_convert_proof_info_local(header_fvar_limit, cmd_info_epoch, worker_epoch)?
                    } else {
                        (Vec::new(), 0)
                    };
                    e.info.enabled = false;
                    e.info.trees.clear();
                    e.info.assignment.clear();

                    // Install theorem & scope for the command's linters inside this discarded env.
                    if let Some((c, exp)) = thm_const_for_lint && !e.m.contains_kernel(decl_name) {
                        e.m.add_const(c, exp);
                    }
                    e.reset();
                    let (opts, lint_inherited) = options.install();
                    e.scope = native_scope.replay_for_lint(&mut e.m, opts);
                    e.scope.sync(&mut e.m);
                    e.m.clear_branch_arena();
                    let stx = stx.replay(&mut e.m.st);

                    let mut trees = Vec::new();
                    if let Some(hdr) = &header_info {
                        trees.extend(e.lean_meta_replay_branch_info(hdr)?);
                    }
                    trees.extend(proof_trees);

                    let tl0 = Instant::now();
                    let mut errors = Vec::new();
                    let linted = lint_inherited.with(|| e.lean_meta_run_preconverted_linters(&stx, trees));
                    lean_meta::finish_worker_tasks(e)?;
                    match linted {
                        Ok(()) => errors = e.command_logged_errors(),
                        Err(ex) => errors.push(format!("{ex:?}")),
                    }
                    let messages = e.take_module_messages();
                    let worker_lint_us = tl0.elapsed().as_micros() as u64;
                    Ok(LintResultPacket {
                        entries: e.take_lint_entries()?,
                        errors,
                        messages,
                        worker_iconv_us,
                        worker_lint_us,
                    })
                })();
                let _ = lint_tx.send(res);
            }
            Ok(InlineLintAttach::ReturnInfo(info_tx)) => {
                let res = if info_enabled {
                    e.lean_meta_capture_proof_info(
                        header_fvar_limit,
                        cmd_info_epoch,
                        worker_epoch,
                        &mut cursor.info_verifier,
                        &mut cursor.info_pure_cache,
                    )
                } else {
                    Ok((None, 0, 0))
                };
                let _ = info_tx.send(res);
            }
            Err(_) => {}
        }

        e.info.enabled = false;
        e.info.trees.clear();
        e.info.assignment.clear();
        Ok(())
    });
    e.module_records.truncate(perm_records_len);
    e.eqn_thm_owner = saved_eqn_owner;
    e.realized_by.clear();
    e.realized_consts.clear();
    e.realizations_enabled.clear();
    e.held_realizations.clear();
    e.realized_for.clear();
    e.realizations_of.clear();
    e.realizations_off.clear();
    e.realization_barriers.clear();
    e.dropped_realized.clear();
    e.replayed.clear();
    e.branch_decls.clear();
    e.branch_realized.clear();
    e.async_realized.clear();
    e.branch_only_realized.clear();
    e.private_realizations.clear();
    e.unsafe_cliques.clear();
    e.superseded.clear();
    e.proof_branches.clear();
    e.proof_branch_starts.clear();
    e.aux_name_base = Name::ANON;
    e.aux_name_idx = 1;
    e.aux_name_parents.clear();
}

fn run_lint_job(
    packet: LintJobPacket,
    e: &mut Elab<NativeMeta>,
    cursor: &mut super::proof_worker::WorkerCursor,
) -> Result<LintResultPacket, String> {
    lean_meta::sync_worker_local_registry(e);
    BranchProofSignature::advance_worker_at_least(&packet.step_log, packet.target_step, e, cursor)?;
    let perm_records_len = e.module_records.len();
    let saved_eqn_owner = e.eqn_thm_owner.clone();
    let t0 = Instant::now();
    let res = e.with_discarded_environment(|e| {
        packet.transient.install_transient(e).map_err(Ex::error)?;
        let (options, inherited) = packet.options.install();
        e.scope = packet.native_scope.replay_for_lint(&mut e.m, options);
        e.scope.sync(&mut e.m);
        e.m.clear_branch_arena();
        let stx = packet.stx.replay(&mut e.m.st);
        let mut trees = Vec::new();
        if let Some(hdr) = &packet.header_info {
            trees.extend(e.lean_meta_replay_branch_info(hdr).map_err(Ex::error)?);
        }
        for pf in &packet.proof_infos {
            trees.extend(e.lean_meta_replay_branch_info(pf).map_err(Ex::error)?);
        }
        let mut errors = Vec::new();
        let linted = inherited.with(|| e.lean_meta_run_preconverted_linters(&stx, trees));
        lean_meta::finish_worker_tasks(e).map_err(Ex::error)?;
        match linted {
            Ok(()) => {
                errors = e.command_logged_errors();
            }
            Err(ex) => {
                errors.push(format!("{ex:?}"));
            }
        }
        let messages = e.take_module_messages();
        let worker_lint_us = t0.elapsed().as_micros() as u64;
        Ok(LintResultPacket {
            entries: e.take_lint_entries().map_err(Ex::error)?,
            errors,
            messages,
            worker_iconv_us: 0,
            worker_lint_us,
        })
    });
    e.module_records.truncate(perm_records_len);
    e.eqn_thm_owner = saved_eqn_owner;
    e.realized_by.clear();
    e.realized_consts.clear();
    e.realizations_enabled.clear();
    e.held_realizations.clear();
    e.realized_for.clear();
    e.realizations_of.clear();
    e.realizations_off.clear();
    e.realization_barriers.clear();
    e.dropped_realized.clear();
    e.replayed.clear();
    e.branch_decls.clear();
    e.branch_realized.clear();
    e.async_realized.clear();
    e.branch_only_realized.clear();
    e.private_realizations.clear();
    e.unsafe_cliques.clear();
    e.superseded.clear();
    e.proof_branches.clear();
    e.proof_branch_starts.clear();
    e.aux_name_base = Name::ANON;
    e.aux_name_idx = 1;
    e.aux_name_parents.clear();
    res.map_err(|ex| format!("{ex:?}"))
}

/// Drain completed pending proofs in exact source order.
pub(crate) fn drain_pending_proofs(
    e: &mut Elab<NativeMeta>,
    mut driver_consts: Option<&mut Vec<Const>>,
    keep_at_most: usize,
) -> Result<Vec<String>, String> {
    let Some(mut session) = e.proof_pool.take() else {
        return Ok(Vec::new());
    };
    if keep_at_most == 0
        && let Some(handle) = session.inline_lint.take()
    {
        let (itx, irx) = channel();
        let _ = handle.attach_tx.send(InlineLintAttach::ReturnInfo(itx));
        if let Some(p) = session.pending_proofs.iter_mut().rev().find(|p| p.cmd_id == handle.cmd_id) {
            p.fallback_info_rx = Some(irx);
        }
    }
    let mut errors = Vec::new();
    let res = (|| -> Result<(), String> {
        if let Some(cs) = driver_consts.as_deref_mut() {
            for (decl_name, updated_thm, pulled_names, before_consts, after_consts) in session.deferred_driver_patches.drain(..) {
                let _ = patch_consts_vec(cs, decl_name, &updated_thm, &pulled_names, &before_consts, &after_consts);
            }
        }
        while session.pending_proofs.len() > keep_at_most {
            let Some(front) = session.pending_proofs.front() else { break };
            let t0 = Instant::now();
            let r = front.receiver.recv().map_err(|_| "proof worker exited unexpectedly".to_string())?;
            session.stats.drain_wait_us += t0.elapsed().as_micros() as u64;
            let packet = r?;
            let mut pending = session.pending_proofs.pop_front().expect("checked front");
            e.pending_proof_names.remove(&pending.decl_name);
            session.stats.worker_elab_us += packet.worker_elab_us;

            let fallback_info = if let Some(irx) = pending.fallback_info_rx.take() {
                let (info, iconv, icap) = irx.recv().map_err(|_| "proof worker info exited".to_string())??;
                session.stats.worker_iconv_us += iconv;
                session.stats.worker_icap_us += icap;
                info
            } else {
                None
            };

            let cmd_id = pending.cmd_id;
            let waiting_pos = session.waiting_lints.iter().position(|w| w.cmd_id == cmd_id);
            let proof_info = commit_one_proof(
                e,
                pending,
                packet,
                fallback_info,
                driver_consts.as_deref_mut(),
                &mut session.deferred_driver_patches,
                waiting_pos.is_some(),
                &mut session.buckets,
                &mut errors,
            )?;
            session.stats.committed += 1;

            if let Some(wpos) = waiting_pos {
                let ready = {
                    let w = &mut session.waiting_lints[wpos];
                    if let Some(info) = proof_info {
                        w.packet.proof_infos.push(info);
                    }
                    w.remaining_proofs -= 1;
                    w.remaining_proofs == 0
                };
                if ready {
                    let w = session.waiting_lints.remove(wpos).expect("waiting lint");
                    let (cmd_index, cmd_line, cmd_kind) = session.buckets.get(w.cmd_id)
                        .map(|b| (b.cmd_index, b.cmd_line, b.cmd_kind.clone()))
                        .unwrap_or((0, 0, None));
                    let packet = w.packet;
                    let rx = session.ensure_worker_capacity(e, 1)?.submit_stateful(move |worker, cursor| {
                        run_lint_job(packet, worker, cursor)
                    })?;
                    session.pending_lints.push_back(PendingLint {
                        cmd_id: w.cmd_id,
                        cmd_index,
                        cmd_line,
                        cmd_kind,
                        receiver: rx,
                    });
                    session.stats.lints_dispatched += 1;
                }
            }
        }
        // Opportunistically harvest any already-finished lint jobs without blocking.
        while let Some(front) = session.pending_lints.front() {
            match front.receiver.try_recv() {
                Ok(res) => {
                    let lint = session.pending_lints.pop_front().expect("checked front");
                    let pkt = res?;
                    session.stats.worker_iconv_us += pkt.worker_iconv_us;
                    session.stats.worker_lint_us += pkt.worker_lint_us;
                    session.stats.lints_completed += 1;
                    if let Some(b) = session.buckets.get_mut(lint.cmd_id) {
                        e.commit_lint_entries(b.lint_index, pkt.entries)?;
                        b.lint_messages.extend(pkt.messages);
                        b.errors.extend(pkt.errors);
                    }
                }
                Err(TryRecvError::Empty) => break,
                Err(TryRecvError::Disconnected) => return Err("linter worker exited unexpectedly".into()),
            }
        }
        Ok(())
    })();
    e.proof_pool = Some(session);
    res?;
    if !e.compile_queue.is_empty() || !e.inline_marks.is_empty() || !e.implemented_by.is_empty() {
        e.lean_meta_compile().map_err(|ex| format!("{ex:?}"))?;
    }
    Ok(errors)
}

/// Blocking drain of ALL pending proofs AND pending async frontend linters (called before EOI / end_file).
pub(crate) fn drain_all_and_flush_messages(
    e: &mut Elab<NativeMeta>,
    driver_consts: &mut Vec<Const>,
) -> Result<Option<DeferredCommandError>, String> {
    if let Some(session) = e.proof_pool.as_mut() {
        session.inline_lint = None;
    }
    let _ = drain_pending_proofs(e, Some(driver_consts), 0)?;
    let Some(mut session) = e.proof_pool.take() else {
        return Ok(None);
    };
    let res = (|| -> Result<Option<DeferredCommandError>, String> {
        while let Some(lint) = session.pending_lints.pop_front() {
            let t0 = Instant::now();
            let pkt = lint.receiver.recv().map_err(|_| "linter worker exited unexpectedly".to_string())??;
            session.stats.lint_wait_us += t0.elapsed().as_micros() as u64;
            session.stats.worker_iconv_us += pkt.worker_iconv_us;
            session.stats.worker_lint_us += pkt.worker_lint_us;
            session.stats.lints_completed += 1;
            if let Some(b) = session.buckets.get_mut(lint.cmd_id) {
                e.commit_lint_entries(b.lint_index, pkt.entries)?;
                b.lint_messages.extend(pkt.messages);
                b.errors.extend(pkt.errors);
            }
        }
        if let Some(pool) = session.pool.take() {
            pool.finish(e)?;
        }
        let mut first_err: Option<DeferredCommandError> = None;
        for b in session.buckets.drain(..) {
            for m in b.main_messages { e.module_messages.push(m); }
            for m in b.proof_messages { e.module_messages.push(m); }
            for m in b.lint_messages { e.module_messages.push(m); }
            if first_err.is_none() && !b.errors.is_empty() {
                first_err = Some(DeferredCommandError {
                    command: b.cmd_index,
                    line: b.cmd_line,
                    kind: b.cmd_kind,
                    reason: b.errors.join("\n"),
                });
            }
        }
        Ok(first_err)
    })();
    e.proof_pool = Some(session);
    res
}

#[allow(clippy::too_many_arguments)]
fn commit_one_proof(
    e: &mut Elab<NativeMeta>,
    pending: PendingProof,
    packet: ProofCommitPacket,
    fallback_info: Option<BranchInfoTrees>,
    mut driver_consts: Option<&mut Vec<Const>>,
    deferred_driver_patches: &mut Vec<(Name, Const, Vec<Name>, Vec<Const>, Vec<Const>)>,
    defer_info_to_lint: bool,
    buckets: &mut [CommandBucket],
    errors: &mut Vec<String>,
) -> Result<Option<BranchInfoTrees>, String> {
    let decl_name = pending.decl_name;
    let cmd_id = pending.cmd_id;
    if let Some(b) = buckets.get_mut(cmd_id) {
        b.proof_messages.extend(packet.messages);
        b.errors.extend(packet.rendered_errors.iter().cloned());
    } else {
        for msg in packet.messages {
            e.module_messages.push(msg);
        }
    }
    errors.extend(packet.rendered_errors);

    let returned_info = if defer_info_to_lint {
        fallback_info
    } else {
        if let Some(branch_info) = fallback_info && e.info.enabled {
            let lean_trees = e.lean_meta_replay_branch_info(&branch_info)?;
            for t in lean_trees {
                e.info.trees.push(Tree::Lean(t));
            }
        }
        None
    };

    match packet.result {
        Ok(branch_el) => {
            let (raw_value, worker_aux_before) = branch_el.replay_thm_value(&mut e.m.st);
            let real_value = crate::env::strip_unexported_mdata(&mut e.m.st, raw_value);
            let real_value = e.m.st.persist(real_value).expect("the persistent segment is full");

            let default_limit = crate::kernel::worker::Limits::from_options(e.m.opts()).check_limit();

            // Collect ALL before-theorem dependencies (realized constants + aux_decls[..worker_aux_before])
            // and sort them topologically via `Writer::transport_ordered` so dependencies such as
            // `_sparseCasesOn_1.else_eq` always precede realized eq lemmas like `match_1.eq_2`!
            struct StagedConst {
                c: Const,
                export: Exported,
                limit: crate::kernel::worker::CheckLimit,
                replacement: Option<Box<Const>>,
                in_branch_decls: bool,
            }
            let mut before_map: FxHashMap<Name, StagedConst> = Default::default();
            let mut before_order_input: Vec<Name> = Vec::new();
            let mut after_staged: Vec<StagedConst> = Vec::new();

            if let Some((bytes, exports)) = packet.realized_consts {
                let current = std::mem::replace(&mut e.m.st, Store::empty());
                let (next, cs) = crate::ingest::read_module(current, &bytes);
                e.m.st = next;
                for (c, export) in cs.into_iter().zip(exports) {
                    if e.m.contains_kernel(c.name) || before_map.contains_key(&c.name) {
                        continue;
                    }
                    let cname = c.name;
                    before_order_input.push(cname);
                    before_map.insert(cname, StagedConst {
                        c,
                        export,
                        limit: default_limit,
                        replacement: None,
                        in_branch_decls: false,
                    });
                }
            }

            for (idx, baux) in packet.aux_decls.into_iter().enumerate() {
                let (aux, in_branch_decls, in_branch_realized) = baux.replay(&mut e.m.st);
                if e.m.contains_kernel(aux.name) {
                    continue;
                }
                let ty = crate::env::strip_unexported_mdata(&mut e.m.st, aux.ty);
                let value = crate::env::strip_unexported_mdata(&mut e.m.st, aux.value);
                let kind = aux.const_kind(value);
                let export = if pending.private_proof && in_branch_decls && !in_branch_realized {
                    Exported::Absent
                } else {
                    aux.exported
                };
                let c = Const {
                    name: aux.name,
                    lparams: aux.lparams,
                    ty,
                    kind,
                    unsafe_: aux.unsafe_,
                };
                let staged = StagedConst {
                    c,
                    export,
                    limit: aux.check_limit.unwrap_or(default_limit),
                    replacement: aux.kernel_replacement,
                    in_branch_decls,
                };
                if idx < worker_aux_before {
                    if !before_map.contains_key(&aux.name) {
                        before_order_input.push(aux.name);
                        before_map.insert(aux.name, staged);
                    }
                } else {
                    after_staged.push(staged);
                }
            }

            // True topological sort of before-theorem constants by `Expr` `E::Const` references
            // (`Writer::transport_ordered` preserves input order for non-inductive constants).
            let before_sorted_names: Vec<Name> = if before_order_input.len() <= 1 {
                before_order_input
            } else {
                let mut sorted = Vec::with_capacity(before_order_input.len());
                let mut visiting: FxHashSet<Name> = Default::default();
                let mut visited: FxHashSet<Name> = Default::default();
                fn visit_before(
                    name: Name,
                    st: &Store,
                    env: &crate::env::Env,
                    map: &FxHashMap<Name, StagedConst>,
                    visiting: &mut FxHashSet<Name>,
                    visited: &mut FxHashSet<Name>,
                    sorted: &mut Vec<Name>,
                ) {
                    if visited.contains(&name) || !visiting.insert(name) {
                        return;
                    }
                    if let Some(staged) = map.get(&name) {
                        let mut deps = Vec::new();
                        collect_const_deps(st, env, &staged.c, &mut deps);
                        for dep in deps {
                            if map.contains_key(&dep) {
                                visit_before(dep, st, env, map, visiting, visited, sorted);
                            }
                        }
                    }
                    visiting.remove(&name);
                    visited.insert(name);
                    sorted.push(name);
                }
                for cname in before_order_input {
                    visit_before(cname, &e.m.st, &e.m.env, &before_map, &mut visiting, &mut visited, &mut sorted);
                }
                sorted
            };

            let mut before_consts = Vec::with_capacity(before_sorted_names.len());
            let mut before_names = Vec::with_capacity(before_sorted_names.len());
            for cname in before_sorted_names {
                let Some(st) = before_map.remove(&cname) else { continue };
                if e.m.contains_kernel(cname) { continue; }
                let adopted = !st.in_branch_decls
                    && !e.m.branch_hides(cname)
                    && e.m.loaded_copy(cname).is_some()
                    && (e.m.adopt_const(&st.c, st.export) || e.m.adopt_stand_in_realization(&st.c, st.export));
                if !adopted {
                    let kp_len_before = e.m.kernel_pending.len();
                    e.install_const_with_limit(st.c, st.export, st.limit).map_err(|ex| format!("{ex:?}"))?;
                    if e.m.kernel_pending.len() > kp_len_before && e.m.kernel_pending.last() == Some(&cname) {
                        e.m.kernel_pending.pop();
                    }
                    if let Some(axiom) = st.replacement {
                        e.keep_refused_kernel_form(*axiom);
                    }
                }
                let added = e.m.find_kernel(cname).cloned().expect("installed staged const");
                if st.in_branch_decls {
                    if let Some(branch_list) = e.proof_branches.get_mut(&decl_name) {
                        let mut v = branch_list.to_vec();
                        v.push(cname);
                        *branch_list = v.into();
                    }
                }
                before_consts.push(added);
                before_names.push(cname);
            }

            let mut after_consts = Vec::with_capacity(after_staged.len());
            let mut after_names = Vec::with_capacity(after_staged.len());
            for st in after_staged {
                let cname = st.c.name;
                if e.m.contains_kernel(cname) { continue; }
                let adopted = !st.in_branch_decls
                    && !e.m.branch_hides(cname)
                    && e.m.loaded_copy(cname).is_some()
                    && (e.m.adopt_const(&st.c, st.export) || e.m.adopt_stand_in_realization(&st.c, st.export));
                if !adopted {
                    let kp_len_before = e.m.kernel_pending.len();
                    e.install_const_with_limit(st.c, st.export, st.limit).map_err(|ex| format!("{ex:?}"))?;
                    if e.m.kernel_pending.len() > kp_len_before && e.m.kernel_pending.last() == Some(&cname) {
                        e.m.kernel_pending.pop();
                    }
                    if let Some(axiom) = st.replacement {
                        e.keep_refused_kernel_form(*axiom);
                    }
                }
                let added = e.m.find_kernel(cname).cloned().expect("installed after const");
                if st.in_branch_decls {
                    if let Some(branch_list) = e.proof_branches.get_mut(&decl_name) {
                        let mut v = branch_list.to_vec();
                        v.push(cname);
                        *branch_list = v.into();
                    }
                }
                after_consts.push(added);
                after_names.push(cname);
            }

            // Replay realization side effects (inline attributes, records, and splitter compile queue)
            // for constants newly installed by this proof commit.
            if let Some(fx) = packet.realization_effects {
                let newly_installed: FxHashSet<Name> = before_names.iter().chain(after_names.iter()).copied().collect();
                let replayed = fx.names.replay(&mut e.m.st).names;
                for (ni, kind, attr) in fx.inline_marks {
                    let n = replayed[ni as usize];
                    if newly_installed.contains(&n) {
                        e.inline_marks.push((n, kind, attr));
                    }
                }
                for (ni, impi) in fx.implemented_by {
                    let n = replayed[ni as usize];
                    let imp = replayed[impi as usize];
                    if newly_installed.contains(&n) {
                        e.implemented_by.push((n, imp));
                    }
                }
                for (ns, errs, rf) in fx.compile_groups {
                    let names: Vec<Name> = ns.into_iter().map(|i| replayed[i as usize]).filter(|n| newly_installed.contains(n)).collect();
                    if !names.is_empty() {
                        e.compile_queue.push(super::CompileGroup {
                            names,
                            errors: errs,
                            reference: e.reference.clone(),
                            realized_for: rf.map(|i| replayed[i as usize]),
                        });
                    }
                }
                if !fx.records_bytes.is_empty() {
                    let recs = crate::record_bin::decode(&mut e.m.st.names, &fx.records_bytes)?;
                    for rec in recs {
                        if !e.module_records.contains(&rec) {
                            e.m.add_entry(&rec);
                            e.module_records.push(rec);
                        }
                    }
                }
            }

            // Patch `decl_name`'s theorem value in `e.m.env`, `consts`, and `e.m.kernel_pending`.
            e.m.env.set_thm_value(decl_name, real_value);
            let updated_thm = e.m.env_get(decl_name).cloned().expect("patched theorem const");

            // If a later main-thread command already realized a constant that this proof or its
            // staged realizations reference (e.g. `_sparseCasesOn_1.else_eq`), that constant now sits
            // in `kernel_pending` and `consts` AFTER `decl_name`. Pull it (and its transitive deps
            // in the tail, preserving their relative order) ahead of `before_names`.
            let mut pulled_names: Vec<Name> = Vec::new();
            if let Some(pos) = e.m.kernel_pending.iter().position(|&n| n == decl_name) {
                let tail_slice = &e.m.kernel_pending[pos + 1..];
                if !tail_slice.is_empty() {
                    let tail_set: FxHashSet<Name> = tail_slice.iter().copied().collect();
                    let mut needed: FxHashSet<Name> = Default::default();
                    let mut worklist: Vec<Name> = Vec::new();
                    let mut raw_deps: Vec<Name> = Vec::new();
                    for c in before_consts.iter().chain(std::iter::once(&updated_thm)).chain(after_consts.iter()) {
                        raw_deps.clear();
                        collect_const_deps(&e.m.st, &e.m.env, c, &mut raw_deps);
                        for dep in raw_deps.drain(..) {
                            if tail_set.contains(&dep) && needed.insert(dep) {
                                worklist.push(dep);
                            }
                        }
                    }
                    while let Some(dep) = worklist.pop() {
                        if let Some(dc) = e.m.find_kernel(dep) {
                            raw_deps.clear();
                            collect_const_deps(&e.m.st, &e.m.env, dc, &mut raw_deps);
                            for sub in raw_deps.drain(..) {
                                if tail_set.contains(&sub) && needed.insert(sub) {
                                    worklist.push(sub);
                                }
                            }
                        }
                    }
                    if !needed.is_empty() {
                        for &n in tail_slice {
                            if needed.contains(&n) {
                                pulled_names.push(n);
                            }
                        }
                    }
                }
                if !pulled_names.is_empty() || !before_names.is_empty() || !after_names.is_empty() {
                    let pulled_set: FxHashSet<Name> = pulled_names.iter().copied().collect();
                    let tail = e.m.kernel_pending.split_off(pos + 1);
                    let thm_name = e.m.kernel_pending.pop().expect("decl_name at pos");
                    e.m.kernel_pending.extend(pulled_names.iter().copied());
                    e.m.kernel_pending.extend(before_names);
                    e.m.kernel_pending.push(thm_name);
                    e.m.kernel_pending.extend(after_names);
                    e.m.kernel_pending.extend(tail.into_iter().filter(|n| !pulled_set.contains(n)));
                }
            }

            let patched = patch_consts_vec(&mut e.effects.consts, decl_name, &updated_thm, &pulled_names, &before_consts, &after_consts)
                || driver_consts.as_deref_mut().is_some_and(|cs| {
                    patch_consts_vec(cs, decl_name, &updated_thm, &pulled_names, &before_consts, &after_consts)
                });
            if !patched {
                deferred_driver_patches.push((decl_name, updated_thm, pulled_names, before_consts, after_consts));
            }
        }
        Err(err_msg) => {
            if errors.is_empty() {
                errors.push(err_msg.clone());
                if let Some(b) = buckets.get_mut(cmd_id) {
                    b.errors.push(err_msg);
                }
            }
            if let Ok(sorry) = e.mk_sorry(pending.ty, false) {
                let sorry = e.m.st.persist(sorry).expect("the persistent segment is full");
                e.m.env.set_thm_value(decl_name, sorry);
                if let Some(updated) = e.m.env_get(decl_name).cloned() {
                    let patched = patch_consts_vec(&mut e.effects.consts, decl_name, &updated, &[], &[], &[])
                        || driver_consts.as_deref_mut().is_some_and(|cs| {
                            patch_consts_vec(cs, decl_name, &updated, &[], &[], &[])
                        });
                    if !patched {
                        deferred_driver_patches.push((decl_name, updated, Vec::new(), Vec::new(), Vec::new()));
                    }
                }
            }
        }
    }
    Ok(returned_info)
}

fn collect_const_deps(st: &Store, env: &crate::env::Env, c: &Const, out: &mut Vec<Name>) {
    let mut stack = vec![c.ty];
    if let Some(val) = env.value(st, c) {
        stack.push(val);
    }
    let mut seen: FxHashSet<Expr> = Default::default();
    while let Some(expr) = stack.pop() {
        if !seen.insert(expr) {
            continue;
        }
        match st.get(expr) {
            crate::expr::E::Const(n, _) => out.push(n),
            crate::expr::E::App(f, a) => {
                stack.push(f);
                stack.push(a);
            }
            crate::expr::E::Lam(_, _, ty, body) | crate::expr::E::Pi(_, _, ty, body) => {
                stack.push(ty);
                stack.push(body);
            }
            crate::expr::E::Let(_, ty, val, body, _) => {
                stack.push(ty);
                stack.push(val);
                stack.push(body);
            }
            crate::expr::E::Proj(n, _, s) => {
                out.push(n);
                stack.push(s);
            }
            crate::expr::E::MData(_, inner) => stack.push(inner),
            crate::expr::E::BVar(_)
            | crate::expr::E::FVar(_)
            | crate::expr::E::MVar(_)
            | crate::expr::E::Sort(_)
            | crate::expr::E::Nat(_)
            | crate::expr::E::BigNat(_)
            | crate::expr::E::Str(_) => {}
        }
    }
}

fn patch_consts_vec(
    consts: &mut Vec<Const>,
    decl_name: Name,
    updated: &Const,
    pulled_names: &[Name],
    before: &[Const],
    after: &[Const],
) -> bool {
    let Some(pos) = consts.iter().rposition(|c| c.name == decl_name) else {
        return false;
    };
    consts[pos] = updated.clone();
    if !pulled_names.is_empty() || !before.is_empty() || !after.is_empty() {
        let pulled_set: FxHashSet<Name> = pulled_names.iter().copied().collect();
        let tail = consts.split_off(pos + 1);
        let thm = consts.pop().expect("thm at pos");
        let mut pulled = Vec::with_capacity(pulled_set.len());
        let mut rest = Vec::with_capacity(tail.len());
        for c in tail {
            if pulled_set.contains(&c.name) {
                pulled.push(c);
            } else {
                rest.push(c);
            }
        }
        consts.extend(pulled);
        consts.extend_from_slice(before);
        consts.push(thm);
        consts.extend_from_slice(after);
        consts.extend(rest);
    }
    true
}
