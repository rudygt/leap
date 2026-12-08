//! Native work Lean code enters (a callback from `CoreM`, a command Lean code elaborates natively, the auxiliary
//! declarations a command's Lean code reaches) takes its records in an environment layer of its own
//! (`crate::record::RecordLayer`). When the work returns, the layer is bound to the constants epoch at which the Lean
//! caller's environment holds its records, as Lean's environment holds the entries Lean code adds. When Lean code
//! selects a saved environment, its epoch selects the layers in the module's records, the extension states and the
//! native registrations. A layer with an epoch the selected environment does not see stays available to the
//! environments that saw it.
#![forbid(unsafe_code)]
use crate::elab::lean_meta::lend::Lend as _;
use super::{MetaHost, env};
use crate::core::Core;
use crate::record::RecordLayer;
use lean_rt::interp::{R, Rt, Trap};
use lean_rt::obj::Ref;

type H<C> = MetaHost<C>;

/// A layer native work entered, with the layers it replaced.
pub(super) struct Entered {
    layer: RecordLayer,
    entries: (RecordLayer, bool),
    engine: (RecordLayer, bool),
}

/// Select the record layers of the Lean caller's Core state.
pub(super) fn prepare_caller<C: Core>(rt: &mut Rt<H<C>>, state: env::CoreRef<'_>) -> R<bool> {
    let (engine, seen) = state.with_value(rt, |st| (super::env::Env::lean(st.env()).engine(), super::env::Env::lean(st.env()).epoch()));
    if !engine {
        return Ok(false);
    }
    select_environment(rt, seen, Selection::Caller(state.addr())).map_err(Trap)?;
    Ok(true)
}

/// Take the records of native work Lean code entered in a layer of their own.
pub(super) fn enter<C: Core>(rt: &mut Rt<H<C>>) -> Entered {
    let layer = env::new_record_layer(rt);
    let e = rt.elab();
    let entries = e.effects.entries.enter_layer(layer);
    let engine = e.m.enter_record_layer(layer);
    Entered { layer, entries, engine }
}

/// Go back to the layers `enter` replaced: the layer entered, when it took a record.
pub(super) fn leave<C: Core>(rt: &mut Rt<H<C>>, entered: Entered) -> Option<RecordLayer> {
    let e = rt.elab();
    let entries = e.effects.entries.leave_layer(entered.entries);
    let engine = e.m.leave_record_layer(entered.engine);
    (entries || engine).then_some(entered.layer)
}

/// Go back to the layers `enter` replaced, the records of the layer entered in the environment of the Lean caller
/// with the Core state reference `state_ref` from now on.
pub(super) fn leave_into<C: Core, S: env::EnvState>(rt: &mut Rt<H<C>>, entered: Entered, state: Ref<'_, lean_rt::view::StRef<S>>) -> R<()> {
    if let Some(layer) = leave(rt, entered) {
        env::bind_record_layer(rt, layer, state)?;
    }
    Ok(())
}

pub(super) enum Selection {
    /// A writable frame is selecting the environment it leaves.
    After(usize),
    /// A callback can select the records of its own Core state (its reference's address).
    Caller(usize),
}

/// Select the record layers in the scope of `env` (borrowed) using its constants epoch.
pub(super) fn select_environment<C: Core>(rt: &mut Rt<H<C>>, seen: usize, scope: Selection) -> Result<(), String> {
    let layers = env::select_record_layers(rt, seen, scope);
    if layers.is_empty() {
        return Ok(());
    }
    let visibility = |l| layers.iter().find_map(|&(layer, _, visible)| (l == layer).then_some(visible));
    let dropped = |l| visibility(l) == Some(false);
    let e = rt.elab();
    for &(layer, _, visible) in &layers {
        e.effects.entries.set_layer_visibility(layer, visible);
        e.new_entries.set_layer_visibility(layer, visible);
    }
    e.select_native_layers(&visibility);
    e.select_scope_layers(&visibility);
    let module = e.m.st_ref().names.display(e.module).to_string();
    let removed = super::drop_logged(&module, &dropped);
    // The versions that took the dropped records when read (a Lean caller's, which native work's frames read while the
    // records were visible) go back to their states before, as native backtracking's do.
    if let Some(first) = removed.iter().map(|l| l.id as usize).min() {
        env::rewind_versions(&mut rt.host.exts, first);
    }
    let restored = env::resume_retired_layers(rt, &layers);
    super::resume_logged(&module, &restored);
    env::restore_layered_states(rt, &removed, &restored);
    env::retire_dropped(rt, removed, &layers);
    rt.elab().select_syntax_layers(&visibility)
}
