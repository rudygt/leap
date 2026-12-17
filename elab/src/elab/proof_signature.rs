//! Proof-body signature transport, monotonic worker advance, and differential oracle verification.
#![forbid(unsafe_code)]
use super::branch_result::{
    BranchElaborated, BranchModuleStep, BranchModuleWatermark, BranchRealizationMemo,
    BranchTransientHeader,
};
use super::branch_scope::{BranchExtensionScope, BranchNativeScope};
use super::decl::{AsyncProofCommit, BranchBodyInputs, DeclBodyInputs, Elaborated};
use super::lean_meta::{
    self, BranchExtensionStateTracker, BranchExtensionStatesDelta, BranchScopeOptions,
    ProofRuntime, SavedOptions,
};
use super::proof_worker::{ProofWorker, WorkerCursor};
use super::Elab;
use crate::branch_terms::{BranchSyntax, BranchTerms, TermRoots};
use crate::meta::{Ex, Meta as NativeMeta, ProofModuleBase, R};
use crate::name::Name;
use rustc_hash::FxHashMap;
use std::sync::{Arc, Mutex};
use std::time::Instant;

/// Commit metadata transported alongside a theorem body so the worker validates against the signature.
struct BranchCommitInputs {
    terms: BranchTerms,
    lparam_count: usize,
    decl: BranchSyntax,
    decl_id: BranchSyntax,
    fun_local: Option<u32>,
    fun_lctx: crate::meta::Ctx,
    info_enabled: bool,
}

impl BranchCommitInputs {
    fn capture(commit: &AsyncProofCommit, m: &NativeMeta, source: &std::sync::Arc<str>) -> Self {
        let mut names = commit.lparams.clone();
        let lparam_count = names.len();
        names.push(commit.decl_name);
        let roots = TermRoots { names, levels: Vec::new(), exprs: vec![commit.ty] };
        Self {
            terms: BranchTerms::capture(&m.st, &roots),
            lparam_count,
            decl: BranchSyntax::capture(&commit.decl, &m.st, source),
            decl_id: BranchSyntax::capture(&commit.decl_id, &m.st, source),
            fun_local: commit.fun_local,
            fun_lctx: commit.fun_lctx,
            info_enabled: commit.info_enabled,
        }
    }

    fn replay(self, m: &mut NativeMeta) -> AsyncProofCommit {
        let roots = self.terms.replay(&mut m.st);
        let lparams = roots.names[..self.lparam_count].to_vec();
        let decl_name = roots.names[self.lparam_count];
        let ty = roots.exprs[0];
        AsyncProofCommit {
            lparams,
            ty,
            decl_name,
            decl: self.decl.replay(&mut m.st),
            decl_id: self.decl_id.replay(&mut m.st),
            fun_local: self.fun_local,
            fun_lctx: self.fun_lctx,
            info_enabled: self.info_enabled,
        }
    }
}

/// Strictly monotonic permanent module delta shared across all workers in a module.
pub(super) struct ProofStepDelta {
    module: BranchModuleStep,
    ext_scope: BranchExtensionScope,
    ext_states: BranchExtensionStatesDelta,
}

impl ProofStepDelta {
    fn apply_permanent(&self, e: &mut Elab<NativeMeta>, cursor: &mut WorkerCursor) -> Result<(), String> {
        self.module.install_permanent(e)?;
        lean_meta::with_proof_runtime(e, |rt| {
            lean_meta::install_proof_scope_ref(rt, &self.ext_scope);
            self.ext_states.install_incremental(rt, &mut cursor.remapped_nodes)
        }).ok_or("proof worker has no Lean runtime")??;
        Ok(())
    }
}

/// Append-only log of permanent module deltas shared by all workers in a module.
pub(super) type ProofStepLog = Arc<Mutex<Vec<Option<Arc<Mutex<ProofStepDelta>>>>>>;

/// Command-thread capture state for O(delta) monotonic step emission.
type RealizationMemoFp = ([usize; 14], u64);

#[derive(Default)]
pub(super) struct ProofStepCapture {
    module_wm: BranchModuleWatermark,
    ext_tracker: BranchExtensionStateTracker,
    scope_len: usize,
    cached_realization_memo: Option<(RealizationMemoFp, Arc<BranchRealizationMemo>)>,
}

/// Theorem signature and transient header state needed to elaborate one eligible proof body on a worker thread.
pub(super) struct BranchProofSignature {
    pub(super) target_step: usize,
    pub(super) step_log: ProofStepLog,
    transient: BranchTransientHeader,
    native_scope: BranchNativeScope,
    realization_memo: Arc<BranchRealizationMemo>,
    options: BranchScopeOptions,
    body: BranchBodyInputs,
    commit: BranchCommitInputs,
    decl_terms: BranchTerms,
    scope_level_count: usize,
    level_count: usize,
    extra_level_count: usize,
    aux_rec_fvars: Vec<u32>,
    section_fvar_count: usize,
    next_param_idx: u32,
    exporting: bool,
    in_example: bool,
}

pub(super) struct CaptureTiming {
    pub mod_delta_us: u64,
    pub ext_states_us: u64,
    pub other_us: u64,
    pub trans_us: u64,
    pub scope_us: u64,
    pub realize_us: u64,
    pub body_us: u64,
    pub max_fvars: usize,
    pub max_mvars: usize,
    pub max_realized: usize,
    pub ext_base_upd: usize,
    pub ext_cur_chg: usize,
    pub ext_decls_chg: usize,
}

impl BranchProofSignature {

    /// Capture only the monotonic module+extension step delta + transient/scope/options for an async linter job.
    pub(super) fn capture_lint_env(
        e: &mut Elab<NativeMeta>,
        cap: &mut ProofStepCapture,
        step_log: &ProofStepLog,
    ) -> Result<(usize, BranchTransientHeader, BranchNativeScope, BranchScopeOptions), String> {
        let (module_step, wm_update) = BranchModuleStep::capture_incremental(e, &cap.module_wm)?;
        let transient = BranchTransientHeader::capture(e);
        let native_scope = BranchNativeScope::capture(&e.scope, &e.m, &e.file_text)?;
        let prev_scope_len = cap.scope_len;
        let (options, ext_scope, new_scope_len, ext_states) = lean_meta::with_proof_runtime(e, |rt| {
            let options = BranchScopeOptions::capture(rt).map_err(|lean_rt::interp::Trap(message)| message)?;
            let (ext_scope, new_scope_len) = lean_meta::capture_proof_scope_from(rt, prev_scope_len);
            if new_scope_len < prev_scope_len {
                return Err("proof scope log shrank since previous checkpoint".into());
            }
            let ext_states = BranchExtensionStatesDelta::capture_incremental(rt, &mut cap.ext_tracker)?;
            Ok::<_, String>((options, ext_scope, new_scope_len, ext_states))
        }).ok_or("lint capture has no Lean runtime")??;
        cap.module_wm.apply(wm_update);
        cap.scope_len = new_scope_len;
        let step = Arc::new(Mutex::new(ProofStepDelta {
            module: module_step,
            ext_scope,
            ext_states,
        }));
        let target_step = {
            let mut log = step_log.lock().expect("proof step log lock");
            log.push(Some(step));
            log.len()
        };
        Ok((target_step, transient, native_scope, options))
    }

    pub(super) fn capture_incremental(
        e: &mut Elab<NativeMeta>,
        body: &DeclBodyInputs,
        commit: &AsyncProofCommit,
        cap: &mut ProofStepCapture,
        step_log: &ProofStepLog,
    ) -> Result<(Self, CaptureTiming), String> {
        let t0 = Instant::now();
        let (module_step, wm_update) = BranchModuleStep::capture_incremental(e, &cap.module_wm)?;
        let t0b = Instant::now();
        let transient = BranchTransientHeader::capture(e);
        let t1 = Instant::now();
        let native_scope = BranchNativeScope::capture(&e.scope, &e.m, &e.file_text)?;
        let t1b = Instant::now();
        let rm_fp = BranchRealizationMemo::fingerprint(e);
        let realization_memo = if let Some((prev_fp, prev_memo)) = &cap.cached_realization_memo && *prev_fp == rm_fp {
            Arc::clone(prev_memo)
        } else {
            let memo = Arc::new(BranchRealizationMemo::capture(e)?);
            cap.cached_realization_memo = Some((rm_fp, Arc::clone(&memo)));
            memo
        };
        let t2 = Instant::now();
        let prev_scope_len = cap.scope_len;
        let (options, ext_scope, new_scope_len, ext_states) = lean_meta::with_proof_runtime(e, |rt| {
            let options = BranchScopeOptions::capture(rt).map_err(|lean_rt::interp::Trap(message)| message)?;
            let (ext_scope, new_scope_len) = lean_meta::capture_proof_scope_from(rt, prev_scope_len);
            if new_scope_len < prev_scope_len {
                return Err("proof scope log shrank since previous checkpoint".into());
            }
            let ext_states = BranchExtensionStatesDelta::capture_incremental(rt, &mut cap.ext_tracker)?;
            Ok::<_, String>((options, ext_scope, new_scope_len, ext_states))
        }).ok_or("proof signature has no Lean runtime")??;
        let t3 = Instant::now();
        let (ext_base_upd, ext_cur_chg, ext_decls_chg) = ext_states.debug_counts();

        // Commit watermarks and append step only after all captures succeeded.
        cap.module_wm.apply(wm_update);
        cap.scope_len = new_scope_len;
        let step = Arc::new(Mutex::new(ProofStepDelta {
            module: module_step,
            ext_scope,
            ext_states,
        }));
        let target_step = {
            let mut log = step_log.lock().expect("proof step log lock");
            log.push(Some(step));
            log.len()
        };

        let t3b = Instant::now();
        let extra_ctxs = [commit.fun_lctx];
        let extra_fvars: Vec<u32> = e.aux_rec_decls.iter().map(|&(fv, _)| fv).collect();
        let mut extra_exprs: Vec<crate::expr::Expr> = Vec::with_capacity(e.section_fvars.len() + e.expr_stx.len() + 1);
        extra_exprs.push(commit.ty);
        extra_exprs.extend(e.section_fvars.iter().map(|&(_, ex)| ex));
        extra_exprs.extend(e.expr_stx.iter().copied());
        let body_pkt = BranchBodyInputs::capture_pruned(body, &e.m, &e.file_text, &extra_ctxs, &extra_fvars, &extra_exprs);
        let commit_pkt = BranchCommitInputs::capture(commit, &e.m, &e.file_text);
        let t4 = Instant::now();
        let mut names = vec![e.decl_name, e.decl_short];
        let scope_level_count = e.scope_level_names.len();
        names.extend(e.scope_level_names.iter().copied());
        let level_count = e.level_names.len();
        names.extend(e.level_names.iter().copied());
        let extra_level_count = e.extra_level_names.len();
        names.extend(e.extra_level_names.iter().copied());
        let mut aux_rec_fvars = Vec::with_capacity(e.aux_rec_decls.len());
        for &(fv, n) in e.aux_rec_decls.iter() {
            aux_rec_fvars.push(fv);
            names.push(n);
        }
        let section_fvar_count = e.section_fvars.len();
        let mut exprs = Vec::with_capacity(section_fvar_count + e.expr_stx.len());
        for &(n, ex) in &e.section_fvars {
            names.push(n);
            exprs.push(ex);
        }
        exprs.extend(e.expr_stx.iter().copied());
        let decl_terms = BranchTerms::capture(&e.m.st, &TermRoots { names, levels: Vec::new(), exprs });
        let timing = CaptureTiming {
            mod_delta_us: t0b.duration_since(t0).as_micros() as u64,
            ext_states_us: t3.duration_since(t2).as_micros() as u64,
            other_us: (t2.duration_since(t1) + t3.elapsed()).as_micros() as u64,
            trans_us: t1.duration_since(t0b).as_micros() as u64,
            scope_us: t1b.duration_since(t1).as_micros() as u64,
            realize_us: t2.duration_since(t1b).as_micros() as u64,
            body_us: t4.duration_since(t3b).as_micros() as u64,
            max_fvars: e.m.fvars.len(),
            max_mvars: e.m.mvars.len(),
            max_realized: e.realized_by.len() + e.proof_branches.len(),
            ext_base_upd,
            ext_cur_chg,
            ext_decls_chg,
        };
        Ok((Self {
            target_step,
            step_log: Arc::clone(step_log),
            transient,
            native_scope,
            realization_memo,
            options,
            body: body_pkt,
            commit: commit_pkt,
            decl_terms,
            scope_level_count,
            level_count,
            extra_level_count,
            aux_rec_fvars,
            section_fvar_count,
            next_param_idx: e.next_param_idx,
            exporting: e.exporting(),
            in_example: e.in_example,
        }, timing))
    }

    pub(super) fn advance_worker(
        step_log: &ProofStepLog,
        target_step: usize,
        e: &mut Elab<NativeMeta>,
        cursor: &mut WorkerCursor,
    ) -> Result<(), String> {
        if cursor.step > target_step {
            return Err(format!("proof worker cursor {} exceeds target step {target_step}", cursor.step));
        }
        Self::advance_worker_at_least(step_log, target_step, e, cursor)
    }

    pub(super) fn advance_worker_at_least(
        step_log: &ProofStepLog,
        target_step: usize,
        e: &mut Elab<NativeMeta>,
        cursor: &mut WorkerCursor,
    ) -> Result<(), String> {
        if cursor.step >= target_step {
            return Ok(());
        }
        let pending: Vec<Arc<Mutex<ProofStepDelta>>> = {
            let log = step_log.lock().expect("proof step log lock");
            log[cursor.step..target_step].iter().map(|s| Arc::clone(s.as_ref().expect("pruned proof step delta"))).collect()
        };
        for step in pending {
            let guard = step.lock().expect("proof step delta lock");
            guard.apply_permanent(e, cursor)?;
            cursor.step += 1;
        }
        Ok(())
    }

    pub(super) fn install_transient(self, e: &mut Elab<NativeMeta>) -> Result<(DeclBodyInputs, AsyncProofCommit, SavedOptions), String> {
        self.transient.install_transient(e)?;
        self.realization_memo.install(e)?;
        let (options, inherited) = self.options.install();
        e.scope = self.native_scope.replay(&mut e.m, options);
        e.scope.sync(&mut e.m);
        e.m.clear_branch_arena();
        let body = self.body.replay(&mut e.m);
        let commit = self.commit.replay(&mut e.m);
        let roots = self.decl_terms.replay(&mut e.m.st);
        let mut ni = roots.names.into_iter();
        let mut ei = roots.exprs.into_iter();
        e.decl_name = ni.next().unwrap();
        e.decl_short = ni.next().unwrap();
        e.scope_level_names = ni.by_ref().take(self.scope_level_count).collect();
        e.level_names = ni.by_ref().take(self.level_count).collect();
        e.extra_level_names = ni.by_ref().take(self.extra_level_count).collect();
        let aux_rec: Vec<(u32, Name)> = self.aux_rec_fvars.into_iter().map(|fv| (fv, ni.next().unwrap())).collect();
        e.aux_rec_decls = std::rc::Rc::new(aux_rec);
        e.section_fvars = (0..self.section_fvar_count).map(|_| (ni.next().unwrap(), ei.next().unwrap())).collect();
        e.expr_stx = ei.collect();
        e.next_param_idx = self.next_param_idx;
        e.set_exporting(self.exporting);
        e.in_example = self.in_example;
        Ok((body, commit, inherited))
    }

    pub(super) fn run_oracle_job(
        self,
        e: &mut Elab<NativeMeta>,
        cursor: &mut WorkerCursor,
    ) -> Result<BranchProofOutput, String> {
        let t0 = Instant::now();
        Self::advance_worker(&self.step_log, self.target_step, e, cursor)?;
        assert!(
            e.realized_by.is_empty() && e.realized_consts.is_empty() && e.realizations_enabled.is_empty()
                && e.held_realizations.is_empty() && e.realized_for.is_empty() && e.realizations_of.is_empty()
                && e.realizations_off.is_empty() && e.realization_barriers.is_empty(),
            "proof worker needs a fresh realization memo"
        );
        let perm_records_len = e.module_records.len();
        let saved_eqn_owner = e.eqn_thm_owner.clone();
        let res = e.with_discarded_environment(|e| {
            let (body, commit, inherited) = self.install_transient(e).map_err(Ex::error)?;
            let worker_install_us = t0.elapsed().as_micros() as u64;
            let t1 = Instant::now();
            // Fable #1: clear transient caches so worker and inline start from the exact same baseline.
            e.m.clear_proof_caches();
            let hb0 = 0u64;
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
            let hb_used = 0u64;
            let worker_elab_us = t1.elapsed().as_micros() as u64;
            let aux_names: Vec<String> = e.aux_decls.iter().map(|a| e.m.st.names.display(a.name).to_string()).collect();
            let rendered_errors = e.command_logged_errors();
            let messages: Vec<String> = e.take_module_messages();
            let (result, uses_sorry) = match out {
                Ok(el) => {
                    let sorry = e.has_sorry(el.value);
                    (Ok(BranchElaborated::capture(el, &e.m.st, &e.file_text)), sorry)
                }
                Err(ex) => (Err(format!("{ex:?}")), false),
            };
            Ok(BranchProofOutput {
                result,
                aux_names,
                messages,
                rendered_errors,
                heartbeats_used: hb_used,
                uses_sorry,
                worker_install_us,
                worker_elab_us,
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
        e.branch_only_realized.clear();
        e.private_realizations.clear();
        e.unsafe_cliques.clear();
        e.superseded.clear();
        e.proof_branches.clear();
        res.map_err(|ex| format!("{ex:?}"))
    }
}

pub(super) struct BranchProofOutput {
    pub result: Result<BranchElaborated, String>,
    pub aux_names: Vec<String>,
    pub messages: Vec<String>,
    pub rendered_errors: Vec<String>,
    pub heartbeats_used: u64,
    pub uses_sorry: bool,
    pub worker_install_us: u64,
    pub worker_elab_us: u64,
}


#[cfg(test)]
mod tests {
    use super::{BranchProofSignature, ProofStepDelta};

    #[test]
    fn signature_packet_crosses_a_thread_boundary() {
        fn assert_send<T: Send>() {}
        assert_send::<BranchProofSignature>();
        assert_send::<ProofStepDelta>();
    }
}
