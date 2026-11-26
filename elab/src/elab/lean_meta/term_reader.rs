//! The lexical part of a term reader across postponement and native/interpreted calls.
use crate::elab::lean_meta::lend::Lend as _;
use super::{MetaHost, env::State, frame, options, syntax};
use crate::core::Core;
use crate::elab::{OpenDecl, SavedTermContext};
use crate::name::Name;
use crate::syntax::Syntax;
use lean_rt::interp::{R, Rt};
use lean_rt::obj::*;
use std::rc::Rc;

/// Interpreted fixed elaborators carry Lean closures. Native expansions extend the caller's macro stack.
#[derive(Clone, Default)]
pub(in crate::elab) struct TermReader {
    macros: Option<Rc<State>>,
    pub(in crate::elab) fixed: crate::elab::do_elab::FixedScope,
    pub(in crate::elab) expansions: im::Vector<(Syntax, Syntax)>,
}

impl std::fmt::Debug for TermReader {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("TermReader").field("expansions", &self.expansions.len()).finish_non_exhaustive()
    }
}

impl TermReader {
    fn from_lean(macros: O, fixed: O) -> Self {
        let macros = (!is_scalar(macros)).then(|| Rc::new(State::retain(macros)));
        let fixed = crate::elab::do_elab::FixedScope::from_lean(unsafe { Ref::from_raw(fixed) });
        Self { macros, fixed, expansions: Default::default() }
    }
}

fn decl_name<C: Core>(host: &mut MetaHost<C>, name: O) -> Name {
    if is_scalar(name) { Name::ANON } else { syntax::native_name(host, unsafe { ctor_get(name, 0) }) }
}

fn open_decls<C: Core>(host: &mut MetaHost<C>, mut list: O) -> Vec<OpenDecl> {
    let mut result = Vec::new();
    while !is_scalar(list) {
        unsafe {
            let d = ctor_get(list, 0);
            let name = syntax::native_name(host, ctor_get(d, 0));
            let arg = ctor_get(d, 1);
            result.push(if tag(d) == 0 {
                let mut hidden = Vec::new();
                let mut tail = arg;
                while !is_scalar(tail) {
                    hidden.push(syntax::native_name(host, ctor_get(tail, 0)));
                    tail = ctor_get(tail, 1);
                }
                OpenDecl::Simple(name, hidden)
            } else {
                OpenDecl::Explicit(name, syntax::native_name(host, arg))
            });
            list = ctor_get(list, 1);
        }
    }
    result.reverse();
    result
}

/// Take the fields from the synthetic metavariable's own `Term.SavedContext`.
pub(super) fn saved<C: Core>(rt: &mut Rt<MetaHost<C>>, ctx: O) -> R<Rc<SavedTermContext>> {
    unsafe {
        let opts = ctor_get(ctx, 1);
        inc(opts);
        let mut result = options::with_native(rt, opts, |rt| rt.elab().save_term_context())?;
        result.decl_name = decl_name(&mut rt.host, ctor_get(ctx, 0));
        result.opens = Rc::new(open_decls(&mut rt.host, ctor_get(ctx, 2)));
        result.reader = TermReader::from_lean(ctor_get(ctx, 3), ctor_get(ctx, 5));
        result.level_names = frame::decode_levels(rt, ctor_get(ctx, 4));
        let mode = super::fun(rt, "Leap.savedDeprecationMode");
        result.check_deprecated = crate::elab::DeprecationCheck::from_tag(rt.call_borrowing(mode, &[ctx as u64])? as u8);
        result.err_to_sorry = *ctor_scalar(ctx, ctor_num_objs(ctx), 0) != 0;
        Ok(Rc::new(result))
    }
}

/// Install an interpreted caller's term reader around native `elabTerm`.
pub(super) fn with_caller<C: Core, T>(rt: &mut Rt<MetaHost<C>>, term: O, core: O, f: impl FnOnce(&mut Rt<MetaHost<C>>) -> T) -> R<T> {
    let fields = super::fun(rt, "Leap.termReaderFields");
    let fields = State(rt.call_borrowing(fields, &[term as u64, core as u64])? as O);
    let (name, opens, reader, flags) = unsafe {
        let pair = ctor_get(fields.0, 1);
        let rest = ctor_get(pair, 1);
        let fixed_and_flags = ctor_get(rest, 1);
        (decl_name(&mut rt.host, ctor_get(fields.0, 0)), open_decls(&mut rt.host, ctor_get(pair, 0)),
            TermReader::from_lean(ctor_get(rest, 0), ctor_get(fixed_and_flags, 0)), unbx(ctor_get(fixed_and_flags, 1)))
    };
    let core_ctx = unsafe { Ref::from_raw(core).cast::<lean_rt::views::CoreContext>() };
    let check = crate::elab::DeprecationCheck::from_tag(core_ctx.check_deprecated());
    // `Term.Context.sectionFVars`: a quotation's identifier pre-resolved to a section variable's unique name captures
    // the caller's local for it (`resolveName`).
    let section = super::fun(rt, "Leap.termSectionFVars");
    let section = State(rt.call_borrowing(section, &[term as u64])? as O);
    let section = (0..unsafe { array_size(section.0) }).map(|i| unsafe {
        let pair = Ref::from_raw(section.0).array_get(i);
        let uid = syntax::native_name(&mut rt.host, ctor_get(pair.raw(), 0));
        Ok((uid, super::handles::to_expr(&mut rt.host, Ref::from_raw(ctor_get(pair.raw(), 1)))?))
    }).collect::<R<Vec<_>>>()?;
    let e = rt.elab();
    let section = std::mem::replace(&mut e.section_fvars, section);
    let check = std::mem::replace(&mut e.check_deprecated, check);
    let name = std::mem::replace(&mut e.decl_name, name);
    let opens = std::mem::replace(&mut e.scope.opens, Rc::new(opens));
    let reader = std::mem::replace(&mut e.term_reader, reader);
    let save_rec_app_syntax = std::mem::replace(&mut e.save_rec_app_syntax, flags & 1 != 0);
    let noncomputable = std::mem::replace(&mut e.scope.noncomputable, flags & 2 != 0);
    let result = f(rt);
    let e = rt.elab();
    e.section_fvars = section;
    e.save_rec_app_syntax = save_rec_app_syntax;
    e.scope.noncomputable = noncomputable;
    e.term_reader = reader;
    e.scope.opens = opens;
    e.decl_name = name;
    e.check_deprecated = check;
    Ok(result)
}

/// The Lean macro stacks of the last frame: the stack of each prefix of the native expansions over the base, one
/// reference held each. A frame's stack shares the nodes of the expansions it has in common with the last one, by
/// identity: the same syntax over the same base and source.
#[derive(Default)]
pub(super) struct MacroStacks {
    base: Option<Rc<State>>,
    source: usize,
    nodes: Vec<((Syntax, Syntax), O)>,
}

impl MacroStacks {
    pub(super) fn clear(&mut self) {
        for (_, o) in self.nodes.drain(..) {
            dec(o);
        }
        self.base = None;
    }
}

impl Drop for MacroStacks {
    fn drop(&mut self) { self.clear(); }
}

fn same_syntax(a: &Syntax, b: &Syntax) -> bool {
    Rc::ptr_eq(&a.0, &b.0) && a.1 == b.1
}

/// The macro stack of a new interpreted frame, owned by the caller.
pub(super) fn macro_stack<C: Core>(rt: &mut Rt<MetaHost<C>>) -> O {
    let reader = rt.elab().term_reader.clone();
    let source = rt.host.source as usize;
    let memo = &mut rt.host.macro_stacks;
    let same_base = match (&memo.base, &reader.macros) {
        (Some(a), Some(b)) => Rc::ptr_eq(a, b),
        (None, None) => true,
        _ => false,
    };
    if !same_base || memo.source != source {
        memo.clear();
        memo.base = reader.macros.clone();
        memo.source = source;
    }
    let kept = memo.nodes.iter().zip(reader.expansions.iter())
        .take_while(|(((b, a), _), (before, after))| same_syntax(b, before) && same_syntax(a, after)).count();
    for (_, o) in memo.nodes.drain(kept..) {
        dec(o);
    }
    let mut stack = match memo.nodes.last() {
        Some(&(_, o)) => o,
        None => reader.macros.as_ref().map_or(bx(0), |base| base.0),
    };
    inc(stack);
    for (before, after) in reader.expansions.iter().skip(kept) {
        let entry = syntax::mk(0, &[syntax::to_lean(&mut rt.host, before), syntax::to_lean(&mut rt.host, after)]);
        stack = syntax::mk(1, &[entry, stack]);
        inc(stack);
        rt.host.macro_stacks.nodes.push(((before.clone(), after.clone()), stack));
    }
    stack
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elab::Elab;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn frames_share_the_macro_stack_of_their_common_expansions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let (a, b, c) = (Syntax::atom("a"), Syntax::atom("b"), Syntax::atom("c"));
            rt.elab().term_reader.expansions.push_back((a.clone(), b.clone()));
            let one = macro_stack(rt);
            let again = macro_stack(rt);
            assert_eq!(one, again);
            rt.elab().term_reader.expansions.push_back((b.clone(), c.clone()));
            let two = macro_stack(rt);
            assert_eq!(unsafe { ctor_get(two, 1) }, one);
            // Equal syntax that is another object converts again.
            rt.elab().term_reader.expansions.pop_back();
            rt.elab().term_reader.expansions.pop_back();
            rt.elab().term_reader.expansions.push_back((Syntax::atom("a"), b));
            let other = macro_stack(rt);
            assert_ne!(other, one);
            assert_eq!(rt.host.macro_stacks.nodes.len(), 1);
            for o in [one, again, two, other] { dec(o); }
            rt.host.macro_stacks.clear();
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }
}
