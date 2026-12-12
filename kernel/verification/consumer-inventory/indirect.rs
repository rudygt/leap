//! Resolve vtable entries using the same concrete coercion that rustc's mono collector uses.
use rustc_hir::attrs::lang_items::LangItem;
use rustc_middle::traits::ImplSource;
use rustc_middle::ty::adjustment::CustomCoerceUnsized;
use rustc_middle::ty::{self, Instance, Ty, TyCtxt, VtblEntry};
use rustc_span::Span;

fn unsized_tails<'tcx>(
    tcx: TyCtxt<'tcx>,
    span: Span,
    src: Ty<'tcx>,
    dst: Ty<'tcx>,
) -> (Ty<'tcx>, Ty<'tcx>) {
    let typing = ty::TypingEnv::fully_monomorphized();
    match (src.kind(), dst.kind()) {
        (&ty::Pat(inner, _), &ty::Pat(other, _)) => unsized_tails(tcx, span, inner, other),
        (&ty::Ref(_, inner, _), &ty::Ref(_, other, _) | &ty::RawPtr(other, _))
        | (&ty::RawPtr(inner, _), &ty::RawPtr(other, _)) => tcx
            .at(span)
            .struct_lockstep_tails_for_codegen(inner, other, typing),
        _ if let Some(inner) = src.boxed_ty()
            && let Some(other) = dst.boxed_ty() =>
        {
            tcx.at(span)
                .struct_lockstep_tails_for_codegen(inner, other, typing)
        }
        (&ty::Adt(def, args), &ty::Adt(other, new_args)) => {
            assert_eq!(def, other);
            let coerce = tcx.require_lang_item(LangItem::CoerceUnsized, span);
            let trait_ref = ty::TraitRef::new(tcx, coerce, [src, dst]);
            let impl_ = tcx
                .codegen_select_candidate(typing.as_query_input(trait_ref))
                .expect("coercion implementation");
            let ImplSource::UserDefined(impl_) = impl_ else {
                panic!("expected user-defined unsizing coercion")
            };
            let CustomCoerceUnsized::Struct(index) = tcx
                .coerce_unsized_info(impl_.impl_def_id)
                .unwrap()
                .custom_kind
                .unwrap();
            let field = &def.non_enum_variant().fields[index];
            let inner = tcx.normalize_erasing_regions(typing, field.ty(tcx, args));
            let other = tcx.normalize_erasing_regions(typing, field.ty(tcx, new_args));
            unsized_tails(tcx, span, inner, other)
        }
        pair => panic!("unhandled rustc unsize coercion: {pair:?}"),
    }
}

pub fn vtable_targets<'tcx>(
    tcx: TyCtxt<'tcx>,
    span: Span,
    src: Ty<'tcx>,
    dst: Ty<'tcx>,
    mut emit: impl FnMut(usize, Ty<'tcx>, Instance<'tcx>),
) {
    let (src, dst) = unsized_tails(tcx, span, src, dst);
    let ty::Dynamic(predicates, ..) = dst.kind() else {
        return;
    };
    if src.is_trait() {
        return;
    }
    if let Some(principal) = predicates.principal() {
        let trait_ref = tcx.instantiate_bound_regions_with_erased(principal.with_self_ty(tcx, src));
        for (slot, entry) in tcx.vtable_entries(trait_ref).iter().enumerate() {
            if let VtblEntry::Method(target) = entry {
                emit(slot, dst, *target);
            }
        }
    }
    if src.needs_drop(tcx, ty::TypingEnv::fully_monomorphized()) {
        emit(0, dst, Instance::resolve_drop_glue(tcx, src));
    }
}
