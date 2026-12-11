//! Collect addressed targets in MIR constants and static initializers, including vtable allocations.
use rustc_middle::mir::{
    self, Body, Location,
    interpret::{AllocId, GlobalAlloc, Scalar},
    visit::Visitor,
};
use rustc_middle::mono::MonoItem;
use rustc_middle::ty::{self, Instance, TyCtxt};
use rustc_span::Span;
use std::collections::HashSet;

fn targets<'tcx>(
    tcx: TyCtxt<'tcx>,
    roots: impl IntoIterator<Item = AllocId>,
) -> Vec<MonoItem<'tcx>> {
    let mut work: Vec<_> = roots.into_iter().collect();
    let mut seen = HashSet::new();
    let mut found = Vec::new();
    while let Some(allocation) = work.pop() {
        if !seen.insert(allocation) {
            continue;
        }
        match tcx.global_alloc(allocation) {
            GlobalAlloc::Static(def) => found.push(MonoItem::Static(def)),
            GlobalAlloc::Function { instance } => found.push(MonoItem::Fn(instance)),
            GlobalAlloc::Memory(value) => work.extend(
                value
                    .inner()
                    .provenance()
                    .ptrs()
                    .values()
                    .map(|p| p.alloc_id()),
            ),
            GlobalAlloc::VTable(ty, dyn_) => {
                let principal = dyn_
                    .principal()
                    .map(|p| tcx.instantiate_bound_regions_with_erased(p));
                work.push(tcx.vtable_allocation((ty, principal)));
            }
            GlobalAlloc::TypeId { .. } => {}
        }
    }
    found
}

pub fn static_targets<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: rustc_span::def_id::DefId,
) -> Vec<MonoItem<'tcx>> {
    let allocation = tcx
        .eval_static_initializer(def)
        .expect("static initializer");
    targets(
        tcx,
        allocation
            .inner()
            .provenance()
            .ptrs()
            .values()
            .map(|p| p.alloc_id()),
    )
}

pub struct Constants<'a, 'tcx> {
    pub tcx: TyCtxt<'tcx>,
    pub instance: Instance<'tcx>,
    pub body: &'a Body<'tcx>,
    pub references: Vec<(mir::SourceScope, Span, MonoItem<'tcx>)>,
}
impl<'tcx> Visitor<'tcx> for Constants<'_, 'tcx> {
    fn visit_const_operand(&mut self, constant: &mir::ConstOperand<'tcx>, location: Location) {
        let typing = ty::TypingEnv::fully_monomorphized();
        let value = self.instance.instantiate_mir_and_normalize_erasing_regions(
            self.tcx,
            typing,
            ty::EarlyBinder::bind(self.tcx, constant.const_),
        );
        let pointer = match value
            .eval(self.tcx, typing, constant.span)
            .expect("compile-time constant")
        {
            mir::ConstValue::Scalar(Scalar::Ptr(p, _)) => p.provenance.alloc_id(),
            mir::ConstValue::Indirect { alloc_id, .. }
            | mir::ConstValue::Slice { alloc_id, .. } => alloc_id,
            _ => return,
        };
        let scope = self.body.source_info(location).scope;
        for target in targets(self.tcx, [pointer]) {
            self.references.push((scope, constant.span, target));
        }
    }
}
