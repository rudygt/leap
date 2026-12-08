//! Syntax-valued expression annotations keep the substrings which Lean code can inspect after the source file changes.
#![forbid(unsafe_code)]
use super::*;
use crate::expr::syntax_value::{
    Resolved, Source, Substring, SyntaxName, SyntaxValue, Tree, intern_source,
};
use rustc_hash::FxHashMap;

pub(in crate::elab::lean_meta) fn metadata_syntax<C: Core>(
    h: &mut MetaHost<C>,
    stx: Ref<'_>,
) -> R<SyntaxValue> {
    type Current = Option<(usize, Rc<str>)>;
    fn name<C: Core>(h: &mut MetaHost<C>, n: Ref<'_, lean::Name>) -> SyntaxName {
        let n = native_name_ref(h, n);
        SyntaxName::capture(&h.elab_held().m.st_ref().names, n)
    }
    fn at<T: TryFrom<u64>>(n: Ref<'_>) -> R<T> {
        let n = n.downcast::<Nat>().map_err(Trap)?;
        n.to_machine().ok_or_else(|| Trap("syntax position out of range".into()))
    }
    /// `Substring { str, startPos, stopPos }` `o`.
    fn span(o: Ref<'_>, indexes: &mut FxHashMap<usize, usize>, sources: &mut Vec<Rc<str>>, current: &Current) -> R<Substring> {
        let text = o.field(0);
        let source = *indexes.entry(text.addr()).or_insert_with(|| {
            let string = match current {
                Some((p, shared)) if *p == text.addr() && &**shared == text.str() => shared.clone(),
                _ => text.str().into(),
            };
            intern_source(sources, &string)
        });
        Ok(Substring { source, start: at(o.field(1))?, end: at(o.field(2))? })
    }
    fn info(i: Ref<'_, lean::SourceInfo>, indexes: &mut FxHashMap<usize, usize>, sources: &mut Vec<Rc<str>>, current: &Current) -> R<Source> {
        Ok(match i.view() {
            SourceInfoView::None => Source::None,
            SourceInfoView::Original(x) => Source::Original(
                span(x.leading().erase(), indexes, sources, current)?,
                at(x.pos().erase())?,
                span(x.trailing().erase(), indexes, sources, current)?,
                at(x.end_pos().erase())?,
            ),
            SourceInfoView::Synthetic(x) => Source::Synthetic(
                super::synth_pos_of_lean(x.pos().erase())? as usize,
                super::synth_pos_of_lean(x.end_pos().erase())? as usize,
                x.canonical() != 0,
            ),
        })
    }
    fn tree<C: Core>(
        h: &mut MetaHost<C>,
        s: Ref<'_, lean::Syntax>,
        indexes: &mut FxHashMap<usize, usize>,
        sources: &mut Vec<Rc<str>>,
        current: &Current,
    ) -> R<Tree> {
        Ok(match s.view() {
            SyntaxView::Missing => Tree::Missing,
            SyntaxView::Node(n) => {
                let i = info(n.info(), indexes, sources, current)?;
                let kind = name(h, n.kind());
                let args = n.args().iter().map(|x| tree(h, x, indexes, sources, current)).collect::<R<_>>()?;
                Tree::Node(i, kind, args)
            }
            SyntaxView::Atom(a) => Tree::Atom(info(a.info(), indexes, sources, current)?, a.val().as_str().into()),
            SyntaxView::Ident(x) => {
                let i = info(x.info(), indexes, sources, current)?;
                let ps = x.preresolved().iter().map(|p| match p.view() {
                    PreresolvedView::Namespace(ns) => Resolved::Namespace(name(h, ns.ns())),
                    PreresolvedView::Decl(d) => {
                        let n = name(h, d.n());
                        Resolved::Decl(n, d.fields().iter().map(|f| f.as_str().into()).collect())
                    }
                }).collect();
                let raw = span(x.raw_val().erase(), indexes, sources, current)?;
                Tree::Ident(i, raw, name(h, x.val()), ps)
            }
        })
    }
    let stx = stx.downcast::<lean::Syntax>().map_err(Trap)?;
    let mut indexes = FxHashMap::default();
    let mut sources = Vec::new();
    let source = h.source.borrow().addr();
    let current = h
        .elab_held()
        .parser_view
        .as_ref()
        .map(|v| (source, v.src.clone()));
    let tree = tree(h, stx, &mut indexes, &mut sources, &current)?;
    Ok(SyntaxValue { sources, tree })
}

pub(in crate::elab::lean_meta) fn lean_metadata_syntax<C: Core>(
    h: &mut MetaHost<C>,
    stx: &SyntaxValue,
) -> Obj {
    fn name<C: Core>(h: &mut MetaHost<C>, n: &SyntaxName) -> Obj {
        let n = n.intern(&mut h.elab_held().m.st().names);
        lean_name_owned(h, n).erase()
    }
    fn span(s: &Substring, strings: &[Obj]) -> Obj {
        Obj::ctor(0, [strings[s.source].clone(), Obj::scalar(s.start), Obj::scalar(s.end)], 0)
    }
    fn info(i: &Source, strings: &[Obj]) -> Obj {
        match i {
            Source::None => Obj::scalar(NO_INFO),
            Source::Original(lead, pos, trail, end) => {
                Obj::ctor(0, [span(lead, strings), Obj::scalar(*pos), span(trail, strings), Obj::scalar(*end)], 0)
            }
            Source::Synthetic(pos, end, canonical) => super::synthetic_info(*pos as u32, *end as u32, *canonical),
        }
    }
    fn list(xs: Vec<Obj>) -> Obj {
        xs.into_iter().rev().fold(Obj::scalar(0), |l, x| Obj::ctor(1, [x, l], 0))
    }
    fn tree<C: Core>(h: &mut MetaHost<C>, s: &Tree, strings: &[Obj]) -> Obj {
        match s {
            Tree::Missing => Obj::scalar(0),
            Tree::Atom(i, a) => Obj::ctor(2, [info(i, strings), Obj::string(a)], 0),
            Tree::Node(i, k, args) => {
                let args: Vec<Obj> = args.iter().map(|s| tree(h, s, strings)).collect();
                Obj::ctor(1, [info(i, strings), name(h, k), Obj::array(args.into_iter())], 0)
            }
            Tree::Ident(i, raw, n, ps) => {
                let ps = ps
                    .iter()
                    .map(|p| match p {
                        Resolved::Namespace(n) => Obj::ctor(0, [name(h, n)], 0),
                        Resolved::Decl(n, fs) => Obj::ctor(1, [name(h, n), list(fs.iter().map(|s| Obj::string(s)).collect())], 0),
                    })
                    .collect();
                Obj::ctor(3, [info(i, strings), span(raw, strings), name(h, n), list(ps)], 0)
            }
        }
    }
    let strings: Vec<Obj> = stx.sources.iter().map(|s| Obj::string(s)).collect();
    tree(h, &stx.tree, &strings)
}
