//! The file build's kernel process. Requests carry self-contained declarations, retaining metadata for readback.
//! The kernel environment survives requests; decoded elaborator terms live only for one request. Inductive
//! recursors return to the elaborator for binder-name reconstruction.
use super::Kernel;
use crate::build::write::Writer;
use crate::env::{Const, Env, Hints, Block, Kind, Store};
use crate::expr::Expr;
use crate::name::{Name, Part};
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use std::io::{BufReader, BufWriter, Read, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

#[derive(Clone, Serialize, Deserialize, PartialEq)]
enum Component { Str(String), Num(u64) }
type WireName = Vec<Component>;

fn name(st: &Store, n: Name) -> WireName {
    st.names.parts(n).into_iter().map(|p| match p {
        Part::Str(s) => Component::Str(st.names.sym_str(s).into()),
        Part::Num(n) => Component::Num(n),
    }).collect()
}

fn intern(st: &mut Store, n: WireName) -> Name {
    n.into_iter().fold(Name::ANON, |p, c| match c {
        Component::Str(s) => st.names.str(p, &s),
        Component::Num(n) => st.names.num(p, n),
    })
}

/// A module as the kernel's artifact sections name it: the build's index of the module and its name, and its direct
/// imports in source order, repeats included (each import's index and the BLAKE3 of its kernel section).
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct NativeModule {
    pub index: u32,
    pub name: String,
    pub imports: Vec<(u32, crate::artifact::Hash)>,
}

impl NativeModule {
    fn with_kernel<T>(&self, f: impl FnOnce(&leap_kernel::parse::artifact::Module<'_>) -> T) -> T {
        let imports: Vec<leap_kernel::parse::artifact::Import> = self.imports.iter()
            .map(|&(module, hash)| leap_kernel::parse::artifact::Import { module, hash }).collect();
        f(&leap_kernel::parse::artifact::Module { index: self.index, name: &self.name, toolchain: crate::artifact::toolchain(),
            imports: &imports })
    }
}

/// How a module's kernel section came to be.
#[derive(Serialize, Deserialize, Clone, Copy, Debug, PartialEq, Eq)]
pub enum Provenance {
    /// Elaborated from source.
    Source,
    /// Stock's declarations standing in for a module the stack did not build, checked.
    StandIn,
}

impl Provenance {
    fn kernel(self) -> leap_kernel::parse::artifact::Provenance {
        match self {
            Provenance::Source => leap_kernel::parse::artifact::Provenance::Source,
            Provenance::StandIn => leap_kernel::parse::artifact::Provenance::StandIn,
        }
    }
}

/// A kernel section of a module artifact: its file, where it lies, and its BLAKE3.
#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct SectionAt {
    pub path: std::path::PathBuf,
    pub offset: u64,
    pub len: u64,
    pub hash: crate::artifact::Hash,
}

#[derive(Serialize, Deserialize)]
enum Request {
    /// The build's module `index` is `name`, for every section that names it: once per module, outside any module.
    RegisterModule { index: u32, name: String },
    /// Install a module from its kernel section, over its imports already installed.
    ImportSection(NativeModule, SectionAt),
    /// Write the dependencies' kernel image to the path: a fresh kernel's replay of their bootstrap sections, in order.
    WriteBootstrapImage(std::path::PathBuf, Vec<(NativeModule, SectionAt)>),
    /// Take the dependencies' kernel image at the path, of their bootstrap sections `(index, hash)` in replay order, as
    /// the kernel: before any other module.
    LoadBootstrapImage(std::path::PathBuf, Vec<(u32, crate::artifact::Hash)>),
    /// Enter a module over its imports' sections.
    BeginModule(NativeModule),
    /// Commit the entered module and answer its kernel section (BLAKE3, then the bytes).
    CommitModule(Provenance),
    RollbackModule,
    Check(#[serde(with = "bytes")] Vec<u8>),
    Inductive(#[serde(with = "bytes")] Vec<u8>),
    Query(#[serde(with = "bytes")] Vec<u8>),
    /// Check a batch and keep it installed as a tentative layer: the elaborator publishes it next, or retracts it.
    Tentative(#[serde(with = "bytes")] Vec<u8>),
    /// Roll back the tentative layers from this depth on.
    Retract(u32),
    /// Lean's `Kernel.whnf` (`true`) or `Kernel.isDefEq` (`false`): auxiliary declarations, then the query terms as
    /// definitions (one, or two to compare) closed over the given number of leading local binders.
    KernelQuery(#[serde(with = "bytes")] Vec<u8>, u32, bool),
    Declared(WireName),
    Quit,
}

#[derive(Serialize, Deserialize)]
struct Response {
    #[serde(with = "bytes::result")]
    result: Result<Vec<u8>, String>,
    report: Option<super::report::Report>,
    instructions: u64,
    /// The worker's [`crate::instr::cpu_times`].
    cpu: [u64; 2],
    /// The worker's cycles since it started.
    cycles: u64,
}

/// Byte payloads on the wire as one length and the raw bytes (serde's own `Vec<u8>` goes element by element).
mod bytes {
    use serde::{Deserializer, Serializer, de};

    pub fn serialize<S: Serializer>(bytes: &[u8], s: S) -> Result<S::Ok, S::Error> {
        s.serialize_bytes(bytes)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Vec<u8>, D::Error> {
        struct Bytes;
        impl de::Visitor<'_> for Bytes {
            type Value = Vec<u8>;
            fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
                f.write_str("bytes")
            }
            fn visit_byte_buf<E: de::Error>(self, bytes: Vec<u8>) -> Result<Vec<u8>, E> {
                Ok(bytes)
            }
            fn visit_bytes<E: de::Error>(self, bytes: &[u8]) -> Result<Vec<u8>, E> {
                Ok(bytes.to_vec())
            }
        }
        d.deserialize_byte_buf(Bytes)
    }

    /// A result whose success is a byte payload.
    pub mod result {
        use serde::{Deserialize, Deserializer, Serialize, Serializer};

        #[derive(Serialize)]
        enum Ref<'a> {
            Ok(#[serde(with = "super")] &'a [u8]),
            Err(&'a str),
        }

        #[derive(Deserialize)]
        enum Owned {
            Ok(#[serde(with = "super")] Vec<u8>),
            Err(String),
        }

        pub fn serialize<S: Serializer>(result: &Result<Vec<u8>, String>, s: S) -> Result<S::Ok, S::Error> {
            match result {
                Ok(bytes) => Ref::Ok(bytes),
                Err(error) => Ref::Err(error),
            }.serialize(s)
        }

        pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Result<Vec<u8>, String>, D::Error> {
            Ok(match Owned::deserialize(d)? {
                Owned::Ok(bytes) => Ok(bytes),
                Owned::Err(error) => Err(error),
            })
        }
    }
}

fn send<T: Serialize>(w: &mut impl Write, value: &T) -> Result<(), String> {
    bincode::serialize_into(&mut *w, value).map_err(|e| format!("kernel worker write: {e}"))?;
    w.flush().map_err(|e| format!("kernel worker flush: {e}"))
}

fn receive<T: serde::de::DeserializeOwned>(r: &mut impl Read) -> Result<T, String> {
    bincode::deserialize_from(r).map_err(|e| format!("kernel worker read: {e}"))
}

pub enum BuildKernel {
    Background(Worker),
    #[cfg(test)]
    Local(Kernel),
}

impl BuildKernel {
    pub fn start() -> Result<Self, String> {
        let mut command = Command::new(std::env::current_exe().map_err(|e| e.to_string())?);
        command.arg("kernel-worker").stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::inherit());
        crate::worker_lifetime::configure(&mut command);
        let mut child = command.spawn().map_err(|e| format!("start kernel worker: {e}"))?;
        let mut worker = Worker {
            output: BufReader::new(child.stdout.take().expect("piped stdout")),
            input: BufWriter::new(child.stdin.take().expect("piped stdin")), child, pending: None, deferred_failure: None,
            kept: Kept::default(), report: None, refused: Vec::new(), refused_before: Default::default(),
        };
        worker.read_done()??;
        Ok(Self::Background(worker))
    }

    pub fn check(&mut self, st: &Store, env: &Env, cs: &[&Const]) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.submit(st, env, cs)?;
                w.finish()
            }
            #[cfg(test)]
            Self::Local(k) => k.check(st, cs),
        }
    }

    /// Lean's synchronous `addDecl` check of a batch before the elaborator publishes it: the kernel checks it once,
    /// with the pending declarations it depends on, and keeps it installed as a layer, which `retract` takes back
    /// until the module ends, for an environment restored to before the batch (Lean code may retry with other
    /// declarations of the same names). A refused batch leaves nothing installed.
    pub fn check_tentative(&mut self, st: &Store, env: &Env, pending: &[&Const], candidates: &[&Const]) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                w.kept.resolve(env);
                let forms = w.kernel_forms(env, pending);
                let pending: Vec<&Const> = pending.iter().zip(&forms).map(|(&c, f)| f.as_ref().unwrap_or(c)).collect();
                let mut batch = w.kept.unchecked(&pending, env);
                batch.extend_from_slice(candidates);
                w.request(&Request::Tentative(Writer::transport(st, &batch)));
                w.done()?;
                w.kept.add_layer(env, &batch);
                Ok(())
            }
            #[cfg(test)]
            Self::Local(k) => {
                let mut batch = pending.to_vec();
                batch.extend_from_slice(candidates);
                validate(k, st, &batch)
            }
        }
    }

    /// Take back the first layer holding any of `names`, and every later one: the names of their declarations, which
    /// the caller submits again (`resubmit`) where its environment keeps them.
    pub fn retract(&mut self, names: &[Name]) -> Vec<Name> {
        match self {
            Self::Background(w) => {
                // A failed batch is the module's failure; its layer is not installed.
                let _ = w.finish();
                let Some(depth) = w.kept.layer_holding(names) else { return Vec::new() };
                w.request(&Request::Retract(depth as u32));
                w.done().expect("retract kernel layers");
                w.kept.retract(depth)
            }
            #[cfg(test)]
            Self::Local(_) => Vec::new(),
        }
    }

    /// Submit again the declarations of retracted layers (`retracted`, from `retract`) that `env` keeps.
    pub fn resubmit(&mut self, st: &Store, env: &Env, retracted: &[Name]) -> Result<(), String> {
        let kept: Vec<&Const> = retracted.iter().filter_map(|&n| env.get(n)).collect();
        if kept.is_empty() { return Ok(()) }
        self.submit(st, env, &kept)
    }

    /// A declaration the elaborator refuses before the kernel sees it, as the kernel refuses one it checks after its
    /// command (`addDeclCore`'s checking task): its error `message`, and `fallback` with the constant the kernel takes
    /// instead (`replacement`; none when the declaration's own constant, an axiom at its type, is the replacement).
    pub fn refuse(&mut self, n: Name, message: String, fallback: Fallback, replacement: Option<Const>) {
        match self {
            Self::Background(w) => { w.refused_before.insert(n, (message, fallback, replacement)); }
            #[cfg(test)]
            Self::Local(_) => {}
        }
    }

    /// The kernel holds `replacement` (`addAsAxiom`'s axiom) for the constant of name `n` that `env` has, a
    /// declaration the kernel refused that the elaborator keeps as Lean's preliminary constant: that installation is
    /// `replacement` wherever the kernel checks it again.
    pub fn hold(&mut self, env: &Env, n: Name, replacement: Const) {
        match self {
            Self::Background(w) => { w.kept.held.insert(env.index_of(n).expect("an installed constant"), replacement); }
            #[cfg(test)]
            Self::Local(_) => {}
        }
    }

    /// Queue completed declarations while elaboration continues. `finish` is required before accepting the module.
    pub fn submit(&mut self, st: &Store, env: &Env, cs: &[&Const]) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.submit(st, env, cs)
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    pub fn finish(&mut self) -> Result<(), String> {
        match self {
            Self::Background(w) => w.finish(),
            #[cfg(test)]
            Self::Local(_) => Ok(()),
        }
    }

    /// The declarations the kernel refused in the batches checked so far, with their replacements, once.
    pub fn take_refusals(&mut self) -> Vec<Refusal> {
        match self {
            Self::Background(w) => std::mem::take(&mut w.refused),
            #[cfg(test)]
            Self::Local(_) => Vec::new(),
        }
    }

    /// The refusals of the declarations named `names` among those taken so far, once; the others stay for
    /// `take_refusals`. With `finish` first, those of everything the caller submitted (a command Lean code runs).
    pub fn take_refusals_of(&mut self, st: &Store, names: &[Name]) -> Vec<Refusal> {
        match self {
            Self::Background(w) => take_named(&mut w.refused, &names.iter().map(|&n| name(st, n)).collect::<Vec<_>>()),
            #[cfg(test)]
            Self::Local(_) => Vec::new(),
        }
    }

    /// Lean's `Kernel.whnf` or `Kernel.isDefEq` (`Kernel::query`): the auxiliary declarations `aux` in a transaction
    /// rolled back after, then the `queries` closed over `nlocals` leading local binders.
    pub fn query(&mut self, st: &mut Store, params: &[Name], aux: &[Const], queries: &[Expr], nlocals: usize, op: super::Op) -> Result<super::Answer, String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                let whnf = matches!(op, super::Op::Whnf);
                // The packet keeps one constant per name: each query has a name of its own, which no constant has.
                let prefix = st.names.of("_leap_kernel_query");
                let qs: Vec<Const> = queries.iter().enumerate().map(|(i, &value)| Const {
                    name: st.names.num(prefix, i as u64), lparams: params.to_vec(), ty: value, kind: Kind::Def { value, hints: Hints::Opaque, all: Block::Alone, partial: false }, unsafe_: false,
                }).collect();
                let mut cs: Vec<&Const> = aux.iter().collect();
                cs.extend(qs.iter());
                w.request(&Request::KernelQuery(Writer::transport(st, &cs), nlocals as u32, whnf));
                let bytes = w.done()?;
                if !whnf {
                    return Ok(super::Answer::IsDefEq(bytes == [1]));
                }
                let old = std::mem::replace(st, Store::empty());
                let (new, out) = crate::ingest::read_module(old, &bytes);
                *st = new;
                Ok(super::Answer::Whnf(out[0].value().expect("the reduct's definition")))
            }
            #[cfg(test)]
            Self::Local(k) => k.query(st, params, aux, queries, nlocals, op),
        }
    }

    /// The structured exception of the last declaration the kernel refused, once.
    pub fn take_report(&mut self) -> Option<super::report::Report> {
        match self {
            Self::Background(w) => w.report.take(),
            #[cfg(test)]
            Self::Local(k) => k.take_report(),
        }
    }

    /// Name the build's module `index` `name` for the kernel's sections: once, before its first section.
    pub fn register_module(&mut self, index: u32, name: &str) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                w.request(&Request::RegisterModule { index, name: name.into() });
                w.done().map(|_| ())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// Install `module` from its kernel section `section`, without checking it again.
    pub fn import_section(&mut self, module: NativeModule, section: SectionAt) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                w.request(&Request::ImportSection(module, section));
                w.done().map(|_| ())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// Write the dependencies' kernel image to `path` from their bootstrap sections, in replay order.
    pub fn write_bootstrap_image(&mut self, path: &std::path::Path, sections: Vec<(NativeModule, SectionAt)>) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                w.request(&Request::WriteBootstrapImage(path.to_path_buf(), sections));
                w.done().map(|_| ())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// Take the dependencies' kernel image at `path`, of their bootstrap sections in replay order, as the kernel.
    pub fn load_bootstrap_image(&mut self, path: &std::path::Path, sections: Vec<(u32, crate::artifact::Hash)>) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                w.request(&Request::LoadBootstrapImage(path.to_path_buf(), sections));
                w.done().map(|_| ())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    pub fn begin_module(&mut self, module: NativeModule) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                w.request(&Request::BeginModule(module));
                w.done()?;
                w.kept.begin_module();
                Ok(())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// Commit the entered module: its kernel section's BLAKE3 and bytes.
    pub fn commit_module(&mut self, provenance: Provenance) -> Result<(crate::artifact::Hash, Vec<u8>), String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                w.request(&Request::CommitModule(provenance));
                let mut bytes = w.done()?;
                w.kept.commit_module();
                let section = bytes.split_off(32);
                Ok((bytes.try_into().expect("a section hash"), section))
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    pub fn rollback_module(&mut self) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                if !w.kept.in_module() { return Ok(()) }
                // A failed asynchronous check is discarded together with this speculative suffix.
                let _ = w.finish();
                w.deferred_failure = None;
                w.request(&Request::RollbackModule);
                w.done()?;
                w.kept.rollback_module();
                Ok(())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    pub fn declared(&mut self, st: &Store, n: Name) -> bool {
        match self {
            Self::Background(w) => {
                let response = (|| {
                    w.finish()?;
                    w.request(&Request::Declared(name(st, n)));
                    w.done()
                })().expect("kernel process availability");
                response == [1]
            }
            #[cfg(test)]
            Self::Local(k) => k.declared(st, n),
        }
    }

    pub fn inductive(&mut self, st: &mut Store, block: &[Const]) -> Result<Vec<Const>, String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                w.request(&Request::Inductive(Writer::transport(st, &block.iter().collect::<Vec<_>>())));
                let bytes = w.done()?;
                let old = std::mem::replace(st, Store::empty());
                let (new, mut out) = crate::ingest::read_module(old, &bytes);
                *st = new;
                // The kernel determines inductive flags and recursors. Original signatures retain all metadata.
                for c in &mut out {
                    if let Some(original) = block.iter().find(|o| o.name == c.name) {
                        let kind = c.kind.clone();
                        *c = original.clone();
                        if matches!(kind, Kind::Induct { .. }) { c.kind = kind; }
                    }
                }
                // A layer, confirmed by position once the caller has added them.
                w.kept.tentative.push(Layer { names: out.iter().map(|c| c.name).collect(), keys: Vec::new() });
                w.kept.unresolved.extend(out.iter().map(|c| (c.name, None)));
                Ok(out)
            }
            #[cfg(test)]
            Self::Local(k) => k.inductive(st, block),
        }
    }

    pub(super) fn check_closed(&mut self, st: &mut Store, value: Expr, ty: Expr, params: &[Name], aux: &[Const]) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                let query = Const { name: Name::ANON, lparams: params.to_vec(), ty, kind: Kind::Def { value, hints: Hints::Opaque, all: Block::Alone, partial: false }, unsafe_: false };
                let mut cs: Vec<_> = aux.iter().collect();
                cs.push(&query);
                w.request(&Request::Query(Writer::transport(st, &cs)));
                let result = w.done();
                result.map(|_| ())
            }
            #[cfg(test)]
            Self::Local(k) => k.check_closed(st, value, ty, params, aux),
        }
    }
}

pub struct Worker {
    child: Child,
    input: BufWriter<ChildStdin>,
    output: BufReader<ChildStdout>,
    /// The submitted batch awaiting its reply: each declaration's name, key and wire name.
    pending: Option<Vec<(Name, Option<Confirmed>, WireName)>>,
    deferred_failure: Option<String>,
    kept: Kept,
    /// The declarations the kernel refused in submitted batches, with their replacements, for the elaborator.
    refused: Vec<Refusal>,
    /// The structured exception of the last refusal.
    report: Option<super::report::Report>,
    /// Declarations the elaborator refused before the kernel saw them (`BuildKernel::refuse`): their message,
    /// replacement, and the constant the kernel takes instead (none for the declaration's own axiom view).
    refused_before: rustc_hash::FxHashMap<Name, (String, Fallback, Option<Const>)>,
}

/// A constant the kernel checked: the elaborator's environment's constant at a position, as itself (modules that do
/// not see each other may each declare a constant of one name); the axiom it holds for that position
/// (`BuildKernel::hold`); a constant of a name the environment does not have (a realization's).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Confirmed {
    At(usize),
    Held(usize),
    Named(Name),
}

/// Whether `a` and `b` are one constant: the same name, universe parameters, kind, type and value.
fn same(a: &Const, b: &Const) -> bool {
    a.name == b.name && a.lparams == b.lparams && a.ty == b.ty && a.value() == b.value() && a.unsafe_ == b.unsafe_
        && std::mem::discriminant(&a.kind) == std::mem::discriminant(&b.kind)
}

impl Worker {
    /// The constants the kernel holds instead of the installations among `cs` (`BuildKernel::hold`).
    fn kernel_forms(&self, env: &Env, cs: &[&Const]) -> Vec<Option<Const>> {
        cs.iter().map(|&c| env.index_of(c.name).filter(|&i| std::ptr::eq(env.at(i), c)).and_then(|i| self.kept.held.get(&i)).cloned()).collect()
    }

    fn submit(&mut self, st: &Store, env: &Env, cs: &[&Const]) -> Result<(), String> {
        self.finish()?;
        self.kept.resolve(env);
        let forms = self.kernel_forms(env, cs);
        let cs: Vec<&Const> = cs.iter().zip(&forms).map(|(&c, f)| f.as_ref().unwrap_or(c)).collect();
        // A declaration the elaborator refused is the refusal it recorded, and the kernel checks its replacement.
        let mut replacements = Vec::new();
        let mut kept_cs = Vec::with_capacity(cs.len());
        for &c in &cs {
            match self.refused_before.remove(&c.name) {
                Some((message, fallback, replacement)) => {
                    self.refused.push(Refusal { name: name(st, c.name), message, report: None, fallback });
                    match replacement {
                        Some(r) => replacements.push(r),
                        None => kept_cs.push(c),
                    }
                }
                None => kept_cs.push(c),
            }
        }
        let cs: Vec<&Const> = kept_cs.into_iter().chain(replacements.iter()).collect();
        let cs = self.kept.unchecked(&cs, env);
        if cs.is_empty() { return Ok(()) }
        self.request(&Request::Check(Writer::transport(st, &cs)));
        self.pending = Some(cs.iter().map(|c| (c.name, self.kept.key(env, c), name(st, c.name))).collect());
        Ok(())
    }
    // A transport failure loses the kernel environment. Panic in the active module or stand-in
    // so the build supervisor replays the checked prefix with a fresh kernel worker.
    fn request(&mut self, request: &Request) {
        // Any other request makes the open tentative layers part of the module, as the worker does.
        if settles(request) { self.kept.settle(); }
        send(&mut self.input, request).expect("send request to kernel worker");
    }

    fn done(&mut self) -> Result<Vec<u8>, String> {
        self.read_done().expect("receive reply from kernel worker")
    }

    /// The outer result covers the protocol. The inner result is the kernel's check.
    fn read_done(&mut self) -> Result<Result<Vec<u8>, String>, String> {
        let Response { result, report, instructions, cpu, cycles } = receive(&mut self.output)?;
        crate::instr::set_background(instructions);
        crate::instr::set_background_cycles(cycles);
        crate::instr::set_background_cpu_times(cpu);
        // The last refusal's exception stays until it is taken: an `addAsAxiom` checked after the refusal does not
        // clear it.
        if report.is_some() { self.report = report; }
        Ok(result)
    }
    fn finish(&mut self) -> Result<(), String> {
        if let Some(error) = &self.deferred_failure { return Err(error.clone()); }
        let Some(names) = self.pending.take() else { return Ok(()) };
        let bytes = match self.done() {
            Ok(bytes) => bytes,
            Err(error) => {
                // Queries can catch this error, but the module that submitted the batch must still fail.
                if self.kept.in_module() { self.deferred_failure = Some(error.clone()); }
                return Err(error);
            }
        };
        let refused: Vec<Refusal> = if bytes.is_empty() { Vec::new() } else { bincode::deserialize(&bytes).map_err(|e| format!("kernel refusals: {e}"))? };
        // The batch is a layer. A refused declaration without a replacement leaves the kernel nothing of its name.
        let mut layer = Layer { names: Vec::with_capacity(names.len()), keys: Vec::new() };
        for (n, k, wire) in names {
            layer.names.push(n);
            if let Some(k) = k && !refused.iter().any(|r| r.fallback == Fallback::None && r.name == wire) && self.kept.confirm(k) {
                layer.keys.push(k);
            }
        }
        self.kept.tentative.push(layer);
        self.refused.extend(refused);
        Ok(())
    }
}

/// The declarations the worker's kernel holds, as the elaborator's side knows them.
#[derive(Default)]
struct Kept {
    confirmed: FxHashSet<Confirmed>,
    /// Constants the kernel has that the elaborator's environment does not have yet: an inductive block's, a
    /// tentative batch's candidates until they are published, with the position the name had when they were checked.
    unresolved: Vec<(Name, Option<usize>)>,
    /// The axioms the kernel holds for installations of the module's environment, by their positions
    /// (`BuildKernel::hold`).
    held: rustc_hash::FxHashMap<usize, Const>,
    /// What was confirmed since the module started, which a module rollback discards.
    module: Option<Vec<Confirmed>>,
    /// The open tentative layers, oldest first.
    tentative: Vec<Layer>,
}

/// A tentative layer: its declarations' names, and what it confirmed (by position as they reach the environment).
struct Layer {
    names: Vec<Name>,
    keys: Vec<Confirmed>,
}

impl Kept {
    /// Whether `k` was not confirmed before.
    fn confirm(&mut self, k: Confirmed) -> bool {
        let new = self.confirmed.insert(k);
        if new && let Some(module) = &mut self.module { module.push(k); }
        new
    }
    /// What a check of `c` confirms: the environment's constant at its name's position, the axiom held for that
    /// position, or the name the environment does not have; nothing for another constant of a name the environment
    /// has.
    fn key(&self, env: &Env, c: &Const) -> Option<Confirmed> {
        let Some(i) = env.index_of(c.name) else { return Some(Confirmed::Named(c.name)) };
        if same(env.at(i), c) {
            Some(Confirmed::At(i))
        } else if self.held.get(&i).is_some_and(|h| same(h, c)) {
            Some(Confirmed::Held(i))
        } else {
            None
        }
    }
    /// Confirm `k` as part of the open layer that holds `n`.
    fn confirm_in_layer(&mut self, n: Name, k: Confirmed) {
        if self.confirm(k) && let Some(layer) = self.tentative.iter_mut().find(|l| l.names.contains(&n)) {
            layer.keys.push(k);
        }
    }
    /// Confirm by position what the kernel has that the environment has added since it was checked: the published
    /// constant, or the held axiom when the kernel holds one for that position.
    fn resolve(&mut self, env: &Env) {
        for (n, checked_at) in std::mem::take(&mut self.unresolved) {
            match env.index_of(n) {
                Some(i) if Some(i) != checked_at => {
                    let k = if self.held.contains_key(&i) { Confirmed::Held(i) } else { Confirmed::At(i) };
                    self.confirm_in_layer(n, k);
                }
                _ => self.unresolved.push((n, checked_at)),
            }
        }
    }
    fn unchecked<'a>(&self, cs: &[&'a Const], env: &Env) -> Vec<&'a Const> {
        unchecked(cs, |c| self.key(env, c).is_some_and(|k| self.confirmed.contains(&k)))
    }
    fn in_module(&self) -> bool {
        self.module.is_some()
    }
    fn begin_module(&mut self) {
        assert!(self.module.is_none());
        self.module = Some(Vec::new());
        self.held.clear();
    }
    fn commit_module(&mut self) {
        self.module.take().expect("active module");
    }
    fn rollback_module(&mut self) {
        for k in self.module.take().expect("active module") { self.confirmed.remove(&k); }
        self.unresolved.clear();
    }
    /// A batch the worker installed as a tentative layer: what the environment has is confirmed by position, the
    /// rest once it is published.
    fn add_layer(&mut self, env: &Env, batch: &[&Const]) {
        self.tentative.push(Layer { names: batch.iter().map(|c| c.name).collect(), keys: Vec::new() });
        for &c in batch {
            match self.key(env, c) {
                Some(Confirmed::Named(_)) | None => self.unresolved.push((c.name, env.index_of(c.name))),
                Some(k) => self.confirm_in_layer(c.name, k),
            }
        }
    }
    /// The depth of the first open layer holding any of `names`.
    fn layer_holding(&self, names: &[Name]) -> Option<usize> {
        self.tentative.iter().position(|layer| layer.names.iter().any(|n| names.contains(n)))
    }
    /// The layers from `depth` on are rolled back: nothing of theirs is confirmed or awaited any more. Their
    /// declarations' names, in order.
    fn retract(&mut self, depth: usize) -> Vec<Name> {
        let layers: Vec<Layer> = self.tentative.drain(depth..).collect();
        let keys: FxHashSet<Confirmed> = layers.iter().flat_map(|l| l.keys.iter().copied()).collect();
        let names: Vec<Name> = layers.into_iter().flat_map(|l| l.names).collect();
        for k in &keys { self.confirmed.remove(k); }
        if let Some(module) = &mut self.module { module.retain(|k| !keys.contains(k)); }
        self.unresolved.retain(|(n, _)| !names.contains(n));
        names
    }
    /// The open layers are part of the module now.
    fn settle(&mut self) {
        self.tentative.clear();
    }
}

/// Whether the worker makes its open layers part of the module before `request`: at the module's boundaries.
fn settles(request: &Request) -> bool {
    matches!(request, Request::RegisterModule { .. } | Request::ImportSection(..) | Request::WriteBootstrapImage(..) | Request::LoadBootstrapImage(..) | Request::BeginModule(_) | Request::CommitModule(_) | Request::RollbackModule | Request::Quit)
}

/// Keep unconfirmed declarations, retaining a whole inductive block when any of its members is needed by the
/// packet's binary encoding. A block already checked at its inductive command needs no second packet.
fn unchecked<'a>(cs: &[&'a Const], confirmed: impl Fn(&Const) -> bool) -> Vec<&'a Const> {
    let pending: Vec<_> = cs.iter().copied().filter(|c| !confirmed(c)).collect();
    if pending.iter().all(|c| !matches!(c.kind, Kind::Induct { .. } | Kind::Ctor { .. } | Kind::Rec { .. })) {
        return pending;
    }
    let by_name: FxHashMap<_, _> = cs.iter().map(|&c| (c.name, c)).collect();
    let block = |c: &Const| match &c.kind {
        Kind::Induct { all, .. } | Kind::Rec { all, .. } => all.first().copied(),
        Kind::Ctor { induct, .. } => match by_name.get(induct).map(|c| &c.kind) {
            Some(Kind::Induct { all, .. }) => all.first().copied(),
            _ => Some(*induct),
        },
        _ => None,
    };
    let needed: FxHashSet<_> = pending.iter().filter_map(|c| block(c)).collect();
    cs.iter().copied().filter(|c| !confirmed(c) || block(c).is_some_and(|b| needed.contains(&b))).collect()
}

impl Drop for Worker {
    fn drop(&mut self) {
        let mut shutdown = || -> Result<(), String> {
            if self.pending.is_some() { self.read_done()??; }
            send(&mut self.input, &Request::Quit)?;
            self.read_done()??;
            Ok(())
        };
        if std::thread::panicking() || shutdown().is_err() { let _ = self.child.kill(); }
        let _ = self.child.wait();
    }
}

fn decode(st: &mut Option<Store>, bytes: &[u8]) -> Vec<Const> {
    let (store, cs) = crate::ingest::read_module(st.take().expect("worker store"), bytes);
    *st = Some(store);
    cs
}

fn run(input: &mut impl Read, output: &mut impl Write) -> Result<(), String> {
    // The cycle counter starts with the worker.
    crate::instr::cycles_with_threads();
    let start = crate::instr::count_with_threads();
    // Every module the build imports arrives as a section, its dependencies' as their bootstrap sections.
    let mut kernel = Kernel::empty(std::num::NonZeroUsize::MIN);
    // Retain declarations and handles beside the elaborator, without bootstrap value caches or freed pages.
    kernel.input.flush().map_err(|e| e.to_string())?;
    release_checking_memory(&mut kernel)?;
    send(output, &Response { result: Ok(Vec::new()), report: None, instructions: crate::instr::count_with_threads() - start, cpu: crate::instr::cpu_times(), cycles: crate::instr::cycles_with_threads() })?;
    requests(&mut kernel, input, output, start)?;
    drop(kernel);
    send(output, &Response { result: Ok(Vec::new()), report: None, instructions: crate::instr::count_with_threads() - start, cpu: crate::instr::cpu_times(), cycles: crate::instr::cycles_with_threads() })
}

fn requests(kernel: &mut Kernel, input: &mut impl Read, output: &mut impl Write, start: u64) -> Result<(), String> {
    let mut initial = Store::empty();
    // The decoder's zero level and empty level list survive request-local arena resets.
    initial.lv.checkpoint();
    let mut store = Some(initial);
    let mut module = ModuleTransaction(None);
    let mut tentative = Tentative(Vec::new());
    loop {
        let request = receive(input)?;
        if settles(&request) { tentative.settle(kernel)?; }
        let result = match request {
            Request::RegisterModule { index, name } => kernel.input.name_native_module(index, &name).map(|()| Vec::new()).map_err(|e| e.to_string()),
            Request::ImportSection(m, at) => import_section(kernel, &m, &at).map(|()| Vec::new()),
            Request::WriteBootstrapImage(path, sections) => write_bootstrap_image(&path, &sections).map(|()| Vec::new()),
            Request::LoadBootstrapImage(path, sections) => load_bootstrap_image(&path, &sections)
                .map(|input| { *kernel = Kernel { input, to: super::ToKernel::new() }; Vec::new() }),
            // A module the kernel cannot enter (an import clash) leaves no transaction behind.
            Request::BeginModule(m) => module.begin(kernel, m).map(|()| Vec::new()),
            Request::CommitModule(provenance) => module.commit(kernel, provenance).map(|(hash, mut bytes)| {
                bytes.splice(0..0, hash);
                bytes
            }),
            Request::RollbackModule => module.rollback(kernel).map(|()| Vec::new()),
            Request::Check(bytes) => {
                let cs = decode(&mut store, &bytes);
                drop(bytes);
                let st = store.as_mut().unwrap();
                tentative.layer(kernel, |kernel| check_recovering(kernel, st, &cs.iter().collect::<Vec<_>>()))
                    .map(|refused| if refused.is_empty() { Vec::new() } else { bincode::serialize(&refused).expect("serialize refusals") })
            }
            Request::Tentative(bytes) => {
                let cs = decode(&mut store, &bytes);
                drop(bytes);
                tentative.check(kernel, store.as_ref().unwrap(), &cs.iter().collect::<Vec<_>>()).map(|()| Vec::new())
            }
            Request::Retract(depth) => tentative.retract(kernel, depth as usize).map(|()| Vec::new()),
            Request::KernelQuery(bytes, nlocals, whnf) => {
                let mut cs = decode(&mut store, &bytes);
                drop(bytes);
                let st = store.as_mut().unwrap();
                let Some(at) = cs.len().checked_sub(if whnf { 1 } else { 2 }) else {
                    return Err("a kernel query without its query terms".into());
                };
                let queries = cs.split_off(at);
                let params = queries[0].lparams.clone();
                let terms: Vec<Expr> = queries.iter().map(|q| q.value().expect("a query definition")).collect();
                let op = if whnf { super::Op::Whnf } else { super::Op::IsDefEq };
                kernel.query(st, &params, &cs, &terms, nlocals as usize, op).map(|answer| match answer {
                    super::Answer::Whnf(e) => {
                        let c = Const { name: Name::ANON, lparams: params, ty: e, kind: Kind::Def { value: e, hints: Hints::Opaque, all: Block::Alone, partial: false }, unsafe_: false };
                        Writer::transport(st, &[&c])
                    }
                    super::Answer::IsDefEq(b) => vec![u8::from(b)],
                })
            }
            Request::Query(bytes) => {
                let mut cs = decode(&mut store, &bytes);
                drop(bytes);
                let query = cs.pop().ok_or("missing kernel query")?;
                let Kind::Def { value, .. } = query.kind else { return Err("invalid kernel query".into()) };
                kernel.check_closed(store.as_mut().unwrap(), value, query.ty, &query.lparams, &cs).map(|()| Vec::new())
            }
            Request::Declared(n) => {
                let st = store.as_mut().unwrap();
                let n = intern(st, n);
                Ok(vec![u8::from(kernel.declared(st, n))])
            }
            Request::Inductive(bytes) => {
                let block = decode(&mut store, &bytes);
                drop(bytes);
                let st = store.as_mut().unwrap();
                tentative.layer(kernel, |kernel| kernel.inductive(st, &block)).map(|out| Writer::transport(st, &out.iter().collect::<Vec<_>>()))
            }
            Request::Quit => return Ok(()),
        };
        let report = kernel.take_report().filter(|_| result.is_err());
        reset_request_terms(kernel, store.as_mut().unwrap());
        if kernel.input.take_large_checking_release() {
            collect_pages();
        }
        send(output, &Response { result, report, instructions: crate::instr::count_with_threads() - start, cpu: crate::instr::cpu_times(), cycles: crate::instr::cycles_with_threads() })?;
    }
}

struct ModuleCheckpoint {
    input: leap_kernel::parse::Checkpoint,
    memo: super::Checkpoint,
}

impl ModuleCheckpoint {
    fn new(kernel: &mut Kernel) -> Result<Self, String> {
        let input = kernel.input.checkpoint().map_err(|e| e.to_string())?;
        Ok(Self { input, memo: kernel.to.checkpoint() })
    }
}

#[cfg(test)]
fn validate(kernel: &mut Kernel, st: &Store, cs: &[&Const]) -> Result<(), String> {
    let checkpoint = ModuleCheckpoint::new(kernel)?;
    let result = kernel.to.declare(st, &mut kernel.input, cs)
        .and_then(|()| kernel.input.flush().map_err(|e| e.to_string()));
    let rollback = kernel.input.rollback(checkpoint.input).map_err(|e| e.to_string());
    kernel.to.rollback(checkpoint.memo);
    rollback.and(result)
}

/// The refusals among `refused` of the names `names`, in order, removed from it.
fn take_named(refused: &mut Vec<Refusal>, names: &[WireName]) -> Vec<Refusal> {
    let (taken, kept) = std::mem::take(refused).into_iter().partition(|r| names.contains(&r.name));
    *refused = kept;
    taken
}

/// A declaration the kernel refused in a `Check`, and what Lean's `addAsAxiom` put in its place.
#[derive(Serialize, Deserialize)]
pub struct Refusal {
    name: WireName,
    /// The kernel's error.
    pub message: String,
    /// Its structured exception, read before the refused declaration was rolled back.
    pub report: Option<super::report::Report>,
    pub fallback: Fallback,
}

impl Refusal {
    pub fn name(&self, st: &mut Store) -> Name {
        self.name.iter().fold(Name::ANON, |p, c| match c {
            Component::Str(s) => st.names.str(p, s),
            Component::Num(n) => st.names.num(p, *n),
        })
    }
}

/// `addAsAxiom`'s replacement for a refused declaration, in the order it tries them.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub enum Fallback {
    /// A safe axiom at the declaration's type (definitions and theorems).
    AtType,
    /// `axiom n : sorryAx.{1} Prop true`, without universe parameters.
    Sorry,
    /// Neither was accepted: the kernel has nothing of the name.
    None,
}

/// Lean's `addDeclCore` checking a batch of asynchronously added declarations: the batch at once, and when the kernel
/// refuses it, one declaration (or inductive block) at a time, a refused single declaration replaced as `addAsAxiom`
/// does while the rest of the batch is checked against the environment with the replacement. A refused inductive
/// block refuses the request.
fn check_recovering(kernel: &mut Kernel, st: &mut Store, cs: &[&Const]) -> Result<Vec<Refusal>, String> {
    if attempt(kernel, st, cs)?.is_ok() {
        return Ok(Vec::new());
    }
    let mut refused = Vec::new();
    for unit in units(cs) {
        let Err((message, report)) = attempt(kernel, st, &unit)? else { continue };
        let [c] = unit[..] else { return Err(message) };
        if matches!(c.kind, Kind::Induct { .. } | Kind::Ctor { .. } | Kind::Rec { .. } | Kind::Quot(..)) {
            return Err(message);
        }
        let at_type = matches!(c.kind, Kind::Def { .. } | Kind::Thm { .. })
            .then(|| Const { name: c.name, lparams: c.lparams.clone(), ty: c.ty, kind: Kind::Axiom, unsafe_: false });
        let fallback = if let Some(a) = at_type && attempt(kernel, st, &[&a])?.is_ok() {
            Fallback::AtType
        } else {
            let sorry = st.names.of("sorryAx");
            let one = st.lv.succ(crate::level::LevelStore::ZERO);
            let f = st.cnst(sorry, &[one]);
            let prop = st.prop();
            let tt = st.names.of("Bool.true");
            let tt = st.cnst(tt, &[]);
            let ty = st.apps(f, &[prop, tt]);
            let a = Const { name: c.name, lparams: Vec::new(), ty, kind: Kind::Axiom, unsafe_: false };
            if attempt(kernel, st, &[&a])?.is_ok() { Fallback::Sorry } else { Fallback::None }
        };
        refused.push(Refusal { name: name(st, c.name), message, report, fallback });
    }
    Ok(refused)
}

/// The declarations of `cs` in order, an inductive block's together.
fn units<'a>(cs: &[&'a Const]) -> Vec<Vec<&'a Const>> {
    let block = |c: &Const| match &c.kind {
        Kind::Induct { all, .. } | Kind::Rec { all, .. } => all.first().copied(),
        Kind::Ctor { induct, .. } => cs.iter().find(|d| d.name == *induct).and_then(|d| match &d.kind {
            Kind::Induct { all, .. } => all.first().copied(),
            _ => None,
        }).or(Some(*induct)),
        _ => None,
    };
    let mut out: Vec<Vec<&Const>> = Vec::new();
    let mut last = None;
    for &c in cs {
        let b = block(c);
        match out.last_mut() {
            Some(unit) if b.is_some() && b == last => unit.push(c),
            _ => out.push(vec![c]),
        }
        last = b;
    }
    out
}

/// Check `cs` in a checkpoint of its own: kept when accepted; rolled back when refused, with the kernel's error and
/// its structured exception (read before the rollback invalidates its terms).
fn attempt(kernel: &mut Kernel, st: &Store, cs: &[&Const]) -> Result<Result<(), (String, Option<super::report::Report>)>, String> {
    let checkpoint = ModuleCheckpoint::new(kernel)?;
    let result = kernel.check_finished(st, cs);
    match result {
        Ok(()) => {
            kernel.input.commit_checkpoint(&checkpoint.input).map_err(|e| e.to_string())?;
            Ok(Ok(()))
        }
        Err(message) => {
            let report = kernel.take_report();
            kernel.input.rollback(checkpoint.input).map_err(|e| e.to_string())?;
            kernel.to.rollback(checkpoint.memo);
            Ok(Err((message, report)))
        }
    }
}

/// The tentative layers of the worker: checked batches the elaborator has yet to publish, each in a checkpoint of
/// its own inside the module's transaction.
/// The layers a module's declarations are installed in, each retractable (with the layers after it) until the module
/// ends: a dropped environment takes its declarations back, as Lean's environments are values.
struct Tentative(Vec<ModuleCheckpoint>);

impl Tentative {
    fn check(&mut self, kernel: &mut Kernel, st: &Store, cs: &[&Const]) -> Result<(), String> {
        self.layer(kernel, |kernel| kernel.check_finished(st, cs))
    }
    /// What `install` installs, as a layer of its own: kept when it succeeds, rolled back when it fails.
    fn layer<T>(&mut self, kernel: &mut Kernel, install: impl FnOnce(&mut Kernel) -> Result<T, String>) -> Result<T, String> {
        let checkpoint = ModuleCheckpoint::new(kernel)?;
        match install(kernel) {
            Ok(out) => { self.0.push(checkpoint); Ok(out) }
            Err(e) => {
                kernel.input.rollback(checkpoint.input).map_err(|e| e.to_string())?;
                kernel.to.rollback(checkpoint.memo);
                Err(e)
            }
        }
    }
    /// Roll back the layers from `depth` on, innermost first.
    fn retract(&mut self, kernel: &mut Kernel, depth: usize) -> Result<(), String> {
        while self.0.len() > depth {
            let checkpoint = self.0.pop().expect("a tentative layer");
            kernel.input.rollback(checkpoint.input).map_err(|e| e.to_string())?;
            kernel.to.rollback(checkpoint.memo);
        }
        Ok(())
    }
    /// Keep every layer in the enclosing transaction, innermost first.
    fn settle(&mut self, kernel: &mut Kernel) -> Result<(), String> {
        while let Some(checkpoint) = self.0.pop() {
            kernel.input.commit_checkpoint(&checkpoint.input).map_err(|e| e.to_string())?;
        }
        Ok(())
    }
}

/// The transaction of the module being built: its declarations are accepted together at its end, and written as its
/// kernel section, or discarded before stock's stand-in replaces a failed build. Each request's own transactions
/// (declarations accepted or refused together, a query's temporary declarations) nest inside it.
struct ModuleTransaction(Option<(NativeModule, leap_kernel::parse::artifact::ModuleCheckpoint, super::Checkpoint)>);

impl ModuleTransaction {
    fn begin(&mut self, kernel: &mut Kernel, module: NativeModule) -> Result<(), String> {
        assert!(self.0.is_none(), "a module transaction is active");
        let checkpoint = module.with_kernel(|m| kernel.input.begin_module_artifact(m)).map_err(|e| e.to_string())?;
        self.0 = Some((module, checkpoint, kernel.to.checkpoint()));
        Ok(())
    }
    fn commit(&mut self, kernel: &mut Kernel, provenance: Provenance) -> Result<(crate::artifact::Hash, Vec<u8>), String> {
        let (module, checkpoint, _) = self.0.take().expect("active module");
        let section = module.with_kernel(|m| kernel.input.commit_module_artifact(checkpoint, m, provenance.kernel())).map_err(|e| e.to_string())?;
        release_checking_memory(kernel)?;
        Ok((section.hash, section.bytes))
    }
    fn rollback(&mut self, kernel: &mut Kernel) -> Result<(), String> {
        let (_, checkpoint, memo) = self.0.take().expect("active module");
        kernel.input.rollback_module_artifact(checkpoint).map_err(|e| e.to_string())?;
        kernel.to.rollback(memo);
        release_checking_memory(kernel)
    }
}

/// A fresh kernel's replay of the dependencies' bootstrap sections, written to `path` as their kernel image.
fn write_bootstrap_image(path: &std::path::Path, sections: &[(NativeModule, SectionAt)]) -> Result<(), String> {
    let mut fresh = Kernel::empty(std::num::NonZeroUsize::MIN);
    for (m, _) in sections {
        fresh.input.name_native_module(m.index, &m.name).map_err(|e| e.to_string())?;
    }
    for (m, at) in sections {
        import_section(&mut fresh, m, at)?;
    }
    let order: Vec<(u32, crate::artifact::Hash)> = sections.iter().map(|(m, at)| (m.index, at.hash)).collect();
    leap_kernel::snapshot::write_bootstrap(&fresh.input, path, &order, crate::artifact::toolchain()).map_err(|e| format!("{}: {e}", path.display()))
}

/// The dependencies' kernel image at `path`, mapped.
fn load_bootstrap_image(path: &std::path::Path, sections: &[(u32, crate::artifact::Hash)]) -> Result<leap_kernel::parse::Input, String> {
    let file = std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    // SAFETY: cache entries are replaced only by rename, never written in place.
    let map = unsafe { memmap2::Mmap::map(&file) }.map_err(|e| format!("{}: {e}", path.display()))?;
    leap_kernel::snapshot::load_bootstrap_mapped(std::sync::Arc::new(map), sections, crate::artifact::toolchain(), std::num::NonZeroUsize::MIN)
        .map_err(|e| format!("{}: {e}", path.display()))
}

/// Install `module` from the kernel section at `at`. The mapping is the trusted boundary: the kernel validates and
/// replays the bytes it is handed.
fn import_section(kernel: &mut Kernel, module: &NativeModule, at: &SectionAt) -> Result<(), String> {
    let file = std::fs::File::open(&at.path).map_err(|e| format!("{}: {e}", at.path.display()))?;
    // SAFETY: artifacts are replaced only by rename, never written in place.
    let map = unsafe { memmap2::Mmap::map(&file) }.map_err(|e| format!("{}: {e}", at.path.display()))?;
    let bytes = usize::try_from(at.offset).ok().zip(usize::try_from(at.len).ok())
        .and_then(|(o, l)| map.get(o..o.checked_add(l)?))
        .ok_or_else(|| format!("{}: the kernel section lies outside the file", at.path.display()))?;
    module.with_kernel(|m| kernel.input.import_module_artifact(m, bytes, at.hash)).map(|_| ()).map_err(|e| e.to_string())
}

fn release_checking_memory(kernel: &mut Kernel) -> Result<(), String> {
    kernel.input.release_checking_memory().map_err(|e| e.to_string())?;
    let _ = kernel.input.take_large_checking_release();
    collect_pages();
    Ok(())
}

/// Return freed allocator pages after the checking thread has joined.
fn collect_pages() {
    unsafe extern "C" { fn mi_collect(force: bool); }
    unsafe { mi_collect(true); }
}

fn reset_request_terms(kernel: &mut Kernel, store: &mut Store) {
    kernel.to.reset();
    store.ex.rewind();
    store.ex.release_unused_pages();
    store.lv.rewind();
}

pub fn serve() {
    let result = run(&mut BufReader::new(std::io::stdin().lock()), &mut BufWriter::new(std::io::stdout().lock()));
    if let Err(e) = result { eprintln!("{e}"); std::process::exit(1); }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::expr::BI;

    fn register(index: u32) -> Request {
        Request::RegisterModule { index, name: format!("Module{index}") }
    }

    /// Module `index` without imports.
    fn native(index: u32) -> NativeModule {
        NativeModule { index, name: format!("Module{index}"), imports: Vec::new() }
    }

    /// A dependency, a module checked over it, and both installed again by a fresh kernel from their sections alone.
    #[test]
    fn sections_install_what_their_modules_committed() {
        let mut st = Store::empty();
        let prop = st.prop();
        let a = Const { name: st.names.of("A"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let a_ref = st.cnst(a.name, &[]);
        let b = Const { name: st.names.of("b"), lparams: vec![], ty: prop, kind: Kind::Def { value: a_ref, hints: Hints::Regular(1), all: Block::Alone, partial: false }, unsafe_: false };
        let mut first = Vec::new();
        for request in [register(0), register(1), Request::BeginModule(native(0)), Request::Check(Writer::transport(&st, &[&a])),
            Request::CommitModule(Provenance::Source)] {
            send(&mut first, &request).unwrap();
        }
        let new_kernel = || Kernel { input: leap_kernel::parse::Input::new(std::num::NonZeroUsize::MIN), to: super::super::ToKernel::new() };
        let section = |result: Result<Vec<u8>, String>| { let mut bytes = result.unwrap(); let rest = bytes.split_off(32); (<[u8; 32]>::try_from(bytes).unwrap(), rest) };
        let dir = std::env::temp_dir().join(format!("leap-sections-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let at = |name: &str, (hash, bytes): &([u8; 32], Vec<u8>)| {
            let path = dir.join(name);
            std::fs::write(&path, bytes).unwrap();
            SectionAt { path, offset: 0, len: bytes.len() as u64, hash: *hash }
        };
        let run = |stream: Vec<u8>| { let mut output = Vec::new(); requests(&mut new_kernel(), &mut stream.as_slice(), &mut output, crate::instr::count_with_threads()).unwrap(); output };
        // The dependency's section first: module 1 names its hash.
        send(&mut first, &Request::Quit).unwrap();
        let output = run(first);
        let mut output = output.as_slice();
        for _ in 0..4 { assert!(receive::<Response>(&mut output).unwrap().result.unwrap().is_empty()); }
        let dependency = section(receive::<Response>(&mut output).unwrap().result);
        // Module 1 is checked by a kernel that installed its dependency from the section, written where an artifact would hold it.
        let module1 = NativeModule { index: 1, name: "Module1".into(), imports: vec![(0, dependency.0)] };
        let mut second = Vec::new();
        for request in [register(0), register(1), Request::ImportSection(native(0), at("0", &dependency)), Request::BeginModule(module1.clone()),
            Request::Check(Writer::transport(&st, &[&b])), Request::CommitModule(Provenance::Source), Request::Quit] {
            send(&mut second, &request).unwrap();
        }
        let output = run(second);
        let mut output = output.as_slice();
        for _ in 0..5 { assert!(receive::<Response>(&mut output).unwrap().result.unwrap().is_empty()); }
        let built = section(receive::<Response>(&mut output).unwrap().result);
        // A fresh kernel installs both from their sections.
        let mut third = Vec::new();
        for request in [register(0), register(1), Request::ImportSection(native(0), at("0", &dependency)), Request::ImportSection(module1, at("1", &built)),
            Request::Declared(name(&st, a.name)), Request::Declared(name(&st, b.name)), Request::Quit] {
            send(&mut third, &request).unwrap();
        }
        let output = run(third);
        let mut output = output.as_slice();
        for _ in 0..4 { receive::<Response>(&mut output).unwrap().result.unwrap(); }
        for expected in [vec![1], vec![1]] {
            assert_eq!(receive::<Response>(&mut output).unwrap().result.unwrap(), expected);
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn module_rollback_discards_checked_commands_before_a_standin() {
        let mut st = Store::empty();
        let prop = st.prop();
        let sort_level = st.lv.succ(crate::level::LevelStore::ZERO);
        let sort = st.sort(sort_level);
        let kept = Const { name: st.names.of("kept"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let pending = Const { name: st.names.of("pending"), ..kept.clone() };
        let standin = Const { ty: sort, ..pending.clone() };
        // Refused, and no replacement is accepted either: its type names no constant.
        let nope = st.names.of("Nope");
        let nope = st.cnst(nope, &[]);
        let bad = Const { name: st.names.of("bad"), ty: nope, kind: Kind::Def { value: nope, hints: Hints::Opaque, all: Block::Alone, partial: false }, ..kept.clone() };
        let mut input = Vec::new();
        let packet = |c: &Const| Writer::transport(&st, &[c]);
        // Module 1's build fails and is rolled back; it is entered again for its stand-in.
        for request in [register(0), register(1), Request::BeginModule(native(0)), Request::Check(packet(&kept)), Request::CommitModule(Provenance::Source),
            Request::BeginModule(native(1)), Request::Check(packet(&pending)), Request::Check(packet(&bad)), Request::RollbackModule,
            Request::Declared(name(&st, kept.name)), Request::Declared(name(&st, pending.name)), Request::Declared(name(&st, bad.name)),
            Request::BeginModule(native(1)), Request::Check(packet(&standin)), Request::CommitModule(Provenance::StandIn),
            Request::Declared(name(&st, pending.name)), Request::Quit] {
            send(&mut input, &request).unwrap();
        }
        let mut kernel = Kernel { input: leap_kernel::parse::Input::new(std::num::NonZeroUsize::MIN), to: super::super::ToKernel::new() };
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, crate::instr::count_with_threads()).unwrap();
        let mut output = output.as_slice();
        for _ in 0..9 {
            let Response { result, .. } = receive(&mut output).unwrap();
            result.unwrap();
        }
        for expected in [vec![1], vec![0], vec![0]] {
            let Response { result, .. } = receive(&mut output).unwrap();
            assert_eq!(result.unwrap(), expected);
        }
        for _ in 0..3 {
            let Response { result, .. } = receive(&mut output).unwrap();
            result.unwrap();
        }
        let Response { result, .. } = receive(&mut output).unwrap();
        assert_eq!(result.unwrap(), [1]);
        assert!(output.is_empty());
        assert_eq!(kernel.input.count(), 2);
    }

    #[test]
    fn queries_discard_their_auxiliaries_and_a_module_rollback_discards_the_rest() {
        let mut st = Store::empty();
        let prop = st.prop();
        let prefix = Const { name: st.names.of("prefix"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let suffix = Const { name: st.names.of("suffix"), ..prefix.clone() };
        let aux = Const { name: st.names.of("aux"), ..prefix.clone() };
        let value = st.cnst(aux.name, &[]);
        let mut input = Vec::new();
        for request in [register(3), Request::BeginModule(native(3)), Request::Check(Writer::transport(&st, &[&prefix])),
            Request::Query(Writer::transport(&st, &[&aux, &Const { name: Name::ANON, kind: Kind::Def { value, hints: Hints::Opaque, all: Block::Alone, partial: false }, ..prefix.clone() }])),
            Request::Query(Writer::transport(&st, &[&aux, &Const { name: Name::ANON, kind: Kind::Def { value: prop, hints: Hints::Opaque, all: Block::Alone, partial: false }, ..prefix.clone() }])),
            Request::Check(Writer::transport(&st, &[&suffix])), Request::RollbackModule,
            Request::Declared(name(&st, prefix.name)), Request::Declared(name(&st, suffix.name)),
            Request::Declared(name(&st, aux.name)), Request::Quit] {
            send(&mut input, &request).unwrap();
        }
        let mut kernel = Kernel { input: leap_kernel::parse::Input::new(std::num::NonZeroUsize::MIN), to: super::super::ToKernel::new() };
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, crate::instr::count_with_threads()).unwrap();
        let mut output = output.as_slice();
        for success in [true, true, true, true, false, true, true] {
            let Response { result, .. } = receive(&mut output).unwrap();
            assert_eq!(result.is_ok(), success, "{result:?}");
        }
        for expected in [vec![0], vec![0], vec![0]] {
            let Response { result, .. } = receive(&mut output).unwrap();
            assert_eq!(result.unwrap(), expected);
        }
        assert!(output.is_empty());
        assert_eq!(kernel.input.count(), 0);
    }

    #[test]
    fn refusals_are_taken_by_name_and_the_others_kept_in_order() {
        let mut st = Store::empty();
        let [a, b, c] = ["a", "b", "c"].map(|n| st.names.of(n));
        let refusal = |n| Refusal { name: name(&st, n), message: String::new(), report: None, fallback: Fallback::None };
        let mut refused = vec![refusal(a), refusal(b), refusal(c)];
        let taken = take_named(&mut refused, &[name(&st, c), name(&st, a)]);
        assert!(taken.iter().map(|r| r.name.clone()).eq([name(&st, a), name(&st, c)]));
        assert!(refused.iter().map(|r| r.name.clone()).eq([name(&st, b)]));
    }

    #[test]
    fn retracted_layers_are_submitted_again_and_settled_ones_are_not() {
        let mut st = Store::empty();
        let prop = st.prop();
        let a = Const { name: st.names.of("a"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let b = Const { name: st.names.of("b"), ..a.clone() };
        let c = Const { name: st.names.of("c"), ..a.clone() };
        let env = Env::new(vec![a.clone(), b.clone()]);
        let names = |cs: Vec<&Const>| cs.iter().map(|c| c.name).collect::<Vec<_>>();
        let mut kept = Kept::default();
        kept.begin_module();
        kept.add_layer(&env, &[&a]);
        kept.add_layer(&env, &[&b]);
        assert!(kept.unchecked(&[&a, &b], &env).is_empty());
        // Dropping `b` retracts its layer only; dropping `a` would retract both.
        assert_eq!(kept.layer_holding(&[b.name]), Some(1));
        assert_eq!(kept.layer_holding(&[c.name]), None);
        kept.retract(1);
        assert_eq!(names(kept.unchecked(&[&a, &b], &env)), [b.name]);
        kept.settle();
        assert_eq!(kept.layer_holding(&[a.name]), None);
        // A candidate the environment does not have yet is confirmed by position once published, in its layer.
        kept.add_layer(&env, &[&c]);
        let published = Env::new(vec![a.clone(), b.clone(), c.clone()]);
        kept.resolve(&published);
        assert!(kept.unchecked(&[&c], &published).is_empty());
        kept.retract(0);
        assert_eq!(names(kept.unchecked(&[&a, &c], &published)), [c.name]);
        kept.add_layer(&published, &[&c]);
        kept.rollback_module();
        assert_eq!(names(kept.unchecked(&[&a, &c], &published)), [a.name, c.name]);
    }

    /// A check confirms the constant it checked, never another constant of the same name: a candidate checked while
    /// the name is the environment's earlier constant confirms nothing of it, and the axiom the kernel holds for a
    /// refused installation confirms the axiom, not the refused declaration the environment keeps.
    #[test]
    fn confirmations_follow_the_checked_constant() {
        let mut st = Store::empty();
        let prop = st.prop();
        let other = st.names.of("T");
        let other = st.cnst(other, &[]);
        let n = st.names.of("n");
        let first = Const { name: n, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let second = Const { ty: other, ..first.clone() };
        let names = |cs: Vec<&Const>| cs.iter().map(|c| c.name).collect::<Vec<_>>();
        let env = Env::new(vec![first.clone()]);
        let mut kept = Kept::default();
        kept.begin_module();
        kept.add_layer(&env, &[&second]);
        kept.resolve(&env);
        assert_eq!(names(kept.unchecked(&[&first], &env)), [n]);
        kept.retract(0);
        // `first` is refused and the kernel holds `second` for it.
        kept.held.insert(0, second.clone());
        kept.add_layer(&env, &[&second]);
        assert_eq!(names(kept.unchecked(&[&first], &env)), [n]);
        assert!(kept.unchecked(&[&second], &env).is_empty());
    }

    #[test]
    fn tentative_layers_are_checked_once_and_retracted_or_kept() {
        let mut st = Store::empty();
        let prop = st.prop();
        let good = Const { name: st.names.of("good"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let other = Const { name: st.names.of("other"), ..good.clone() };
        let after = Const { name: st.names.of("after"), ..good.clone() };
        let bad = Const { name: st.names.of("bad"), kind: Kind::Thm { value: prop, all: Block::Alone }, ..good.clone() };
        let packet = |c: &Const| Writer::transport(&st, &[c]);
        let declared = |c: &Const| Request::Declared(name(&st, c.name));
        let mut input = Vec::new();
        for request in [register(1), Request::BeginModule(native(1)), Request::Tentative(packet(&bad)), Request::Tentative(packet(&good)),
            Request::Retract(0), declared(&good), Request::Tentative(packet(&good)), Request::Tentative(packet(&other)),
            // A checked batch is a layer too: retracting it keeps the earlier ones.
            Request::Retract(1), declared(&other), declared(&good), Request::Check(packet(&after)), Request::Retract(1),
            Request::CommitModule(Provenance::Source), declared(&good), declared(&other), declared(&after), Request::Quit] {
            send(&mut input, &request).unwrap();
        }
        let mut kernel = Kernel { input: leap_kernel::parse::Input::new(std::num::NonZeroUsize::MIN), to: super::super::ToKernel::new() };
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, crate::instr::count_with_threads()).unwrap();
        let mut output = output.as_slice();
        // `None`: an accepted request whose answer is the module's section.
        let expected: [Option<Result<Vec<u8>, ()>>; 17] = [Some(Ok(vec![])), Some(Ok(vec![])), Some(Err(())), Some(Ok(vec![])), Some(Ok(vec![])),
            Some(Ok(vec![0])), Some(Ok(vec![])), Some(Ok(vec![])), Some(Ok(vec![])), Some(Ok(vec![0])), Some(Ok(vec![1])), Some(Ok(vec![])),
            Some(Ok(vec![])), None, Some(Ok(vec![1])), Some(Ok(vec![0])), Some(Ok(vec![0]))];
        for (i, e) in expected.into_iter().enumerate() {
            let Response { result, .. } = receive(&mut output).unwrap();
            match e {
                Some(e) => assert_eq!(result.map_err(|_| ()), e, "response {i}"),
                None => { result.unwrap(); }
            }
        }
        assert!(output.is_empty());
        assert_eq!(kernel.input.count(), 1);
    }

    /// A module that declares a name an unrelated module already declared gets its own copy. Once a tentative layer
    /// installs that copy, retracting a later layer keeps it, and the module's batch resubmits the declaration as an
    /// identical one.
    #[test]
    fn a_kept_copy_is_redeclared_after_a_later_layer_is_retracted() {
        let mut st = Store::empty();
        let prop = st.prop();
        let x = Const { name: st.names.of("x"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let other = Const { name: st.names.of("other"), ..x.clone() };
        let packet = |c: &Const| Writer::transport(&st, &[c]);
        let mut input = Vec::new();
        for request in [register(0), register(1),
            Request::BeginModule(native(0)), Request::Check(packet(&x)), Request::CommitModule(Provenance::Source),
            Request::BeginModule(native(1)), Request::Tentative(packet(&x)), Request::Tentative(packet(&other)), Request::Retract(1),
            Request::Check(packet(&x)), Request::CommitModule(Provenance::Source), Request::Quit] {
            send(&mut input, &request).unwrap();
        }
        let mut kernel = Kernel { input: leap_kernel::parse::Input::new(std::num::NonZeroUsize::MIN), to: super::super::ToKernel::new() };
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, crate::instr::count_with_threads()).unwrap();
        let mut output = output.as_slice();
        for i in 0..11 {
            let Response { result, .. } = receive(&mut output).unwrap();
            let bytes = result.unwrap_or_else(|e| panic!("response {i}: {e}"));
            // Responses 3 and 9 are the checks: no refusals. 4 and 10 are sections.
            if i == 3 || i == 9 { assert!(bytes.is_empty(), "response {i} refused: {:?}", bincode::deserialize::<Vec<Refusal>>(&bytes).map(|r| r.len())); }
        }
        assert!(output.is_empty());
    }

    /// A module whose import holds a copy of a name (the import declared it outside the first declarer's closure)
    /// and that declares the name again redeclares that copy, identically.
    #[test]
    fn an_imported_copy_is_redeclared_by_an_importer() {
        let mut st = Store::empty();
        let prop = st.prop();
        let x = Const { name: st.names.of("x"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let packet = |c: &Const| Writer::transport(&st, &[c]);
        let section = |result: Result<Vec<u8>, String>| { let mut bytes = result.unwrap(); let rest = bytes.split_off(32); (<[u8; 32]>::try_from(bytes).unwrap(), rest) };
        let mut first = Vec::new();
        for request in [register(0), register(1), register(2),
            Request::BeginModule(native(0)), Request::Check(packet(&x)), Request::CommitModule(Provenance::Source),
            Request::BeginModule(native(1)), Request::Check(packet(&x)), Request::CommitModule(Provenance::Source), Request::Quit] {
            send(&mut first, &request).unwrap();
        }
        let mut kernel = Kernel { input: leap_kernel::parse::Input::new(std::num::NonZeroUsize::MIN), to: super::super::ToKernel::new() };
        let mut output = Vec::new();
        requests(&mut kernel, &mut first.as_slice(), &mut output, crate::instr::count_with_threads()).unwrap();
        let mut output = output.as_slice();
        for i in 0..8 {
            let Response { result, .. } = receive(&mut output).unwrap();
            if let Err(e) = result { panic!("response {i}: {e}") }
        }
        let copy = section(receive::<Response>(&mut output).unwrap().result);
        let module2 = NativeModule { index: 2, name: "Module2".into(), imports: vec![(1, copy.0)] };
        let mut second = Vec::new();
        for request in [Request::BeginModule(module2), Request::Check(packet(&x)), Request::CommitModule(Provenance::Source), Request::Quit] {
            send(&mut second, &request).unwrap();
        }
        let mut output = Vec::new();
        requests(&mut kernel, &mut second.as_slice(), &mut output, crate::instr::count_with_threads()).unwrap();
        let mut output = output.as_slice();
        for i in 0..3 {
            let Response { result, .. } = receive(&mut output).unwrap();
            let bytes = result.unwrap_or_else(|e| panic!("module 2, response {i}: {e}"));
            if i == 1 { assert!(bytes.is_empty(), "module 2's check refused its redeclaration: {:?}", bincode::deserialize::<Vec<Refusal>>(&bytes).map(|r| r.len())); }
        }
    }

    #[test]
    fn a_refused_declaration_is_replaced_as_add_as_axiom_does_and_the_batch_goes_on() {
        let mut st = Store::empty();
        let prop = st.prop();
        let first = Const { name: st.names.of("first"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        // Its value is not a proof of its type, which is a proposition: an axiom at the type replaces it.
        let bad_thm = Const { name: st.names.of("badThm"), kind: Kind::Thm { value: prop, all: Block::Alone }, ..first.clone() };
        // Its type names no constant: no replacement is accepted either.
        let nope = st.names.of("Nope");
        let nope = st.cnst(nope, &[]);
        let bad_def = Const { name: st.names.of("badDef"), ty: nope, kind: Kind::Def { value: nope, hints: Hints::Opaque, all: Block::Alone, partial: false }, ..first.clone() };
        let after = Const { name: st.names.of("after"), ..first.clone() };
        let declared = |c: &Const| Request::Declared(name(&st, c.name));
        let mut input = Vec::new();
        for request in [register(1), Request::BeginModule(native(1)), Request::Check(Writer::transport(&st, &[&first, &bad_thm, &bad_def, &after])),
            Request::CommitModule(Provenance::Source), declared(&first), declared(&bad_thm), declared(&bad_def), declared(&after), Request::Quit] {
            send(&mut input, &request).unwrap();
        }
        let mut kernel = Kernel { input: leap_kernel::parse::Input::new(std::num::NonZeroUsize::MIN), to: super::super::ToKernel::new() };
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, crate::instr::count_with_threads()).unwrap();
        let mut output = output.as_slice();
        for _ in 0..2 {
            let Response { result, .. } = receive(&mut output).unwrap();
            result.unwrap();
        }
        let Response { result, .. } = receive(&mut output).unwrap();
        let refused: Vec<Refusal> = bincode::deserialize(&result.unwrap()).unwrap();
        let got: Vec<(Name, Fallback)> = refused.iter().map(|r| (r.name(&mut st), r.fallback)).collect();
        assert_eq!(got, [(bad_thm.name, Fallback::AtType), (bad_def.name, Fallback::None)]);
        let Response { result, .. } = receive(&mut output).unwrap();
        result.unwrap();
        for expected in [vec![1], vec![1], vec![0], vec![1]] {
            let Response { result, .. } = receive(&mut output).unwrap();
            assert_eq!(result.unwrap(), expected);
        }
    }

    #[test]
    fn a_declaration_refused_without_replacement_leaves_the_module_transaction_usable() {
        let mut st = Store::empty();
        let prop = st.prop();
        let good = Const { name: st.names.of("good"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let nope = st.names.of("Nope");
        let nope = st.cnst(nope, &[]);
        let bad = Const { name: st.names.of("bad"), ty: nope, kind: Kind::Def { value: nope, hints: Hints::Opaque, all: Block::Alone, partial: false }, ..good.clone() };
        let mut input = Vec::new();
        for request in [register(4), Request::BeginModule(native(4)), Request::Check(Writer::transport(&st, &[&bad])),
            Request::Check(Writer::transport(&st, &[&good])), Request::CommitModule(Provenance::Source),
            Request::Declared(name(&st, good.name)), Request::Declared(name(&st, bad.name)), Request::Quit] {
            send(&mut input, &request).unwrap();
        }
        let mut kernel = Kernel { input: leap_kernel::parse::Input::new(std::num::NonZeroUsize::MIN), to: super::super::ToKernel::new() };
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, crate::instr::count_with_threads()).unwrap();
        let mut output = output.as_slice();
        for success in [true, true, true, true, true] {
            let Response { result, .. } = receive(&mut output).unwrap();
            assert_eq!(result.is_ok(), success, "{result:?}");
        }
        for expected in [vec![1], vec![0]] {
            let Response { result, .. } = receive(&mut output).unwrap();
            assert_eq!(result.unwrap(), expected);
        }
        assert!(output.is_empty());
    }

    #[test]
    fn a_module_rollback_discards_inductive_blocks_and_the_declarations_around_them() {
        let mut st = Store::empty();
        let prop = st.prop();
        let level = st.lv.succ(crate::level::LevelStore::ZERO);
        let sort = st.sort(level);
        let root = st.names.of("Unit");
        let ctor = st.names.str(root, "mk");
        let unit = st.cnst(root, &[]);
        let prefix = Const { name: st.names.of("prefix"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let suffix = Const { name: st.names.of("suffix"), ..prefix.clone() };
        let block = Const { name: root, ty: sort,
            kind: Kind::Induct { nparams: 0, nindices: 0, all: vec![root], ctors: vec![ctor], is_rec: false, reflexive: false, nnested: 0 }, ..prefix.clone() };
        let constructor = Const { name: ctor, ty: unit,
            kind: Kind::Ctor { induct: root, cidx: 0, nparams: 0, nfields: 0 }, ..prefix.clone() };
        let mut input = Vec::new();
        for request in [register(5), Request::BeginModule(native(5)), Request::Check(Writer::transport(&st, &[&prefix])),
            Request::Inductive(Writer::transport(&st, &[&block, &constructor])),
            Request::Check(Writer::transport(&st, &[&suffix])), Request::RollbackModule,
            Request::Declared(name(&st, prefix.name)), Request::Declared(name(&st, root)),
            Request::Declared(name(&st, ctor)), Request::Declared(name(&st, suffix.name)), Request::Quit] {
            send(&mut input, &request).unwrap();
        }
        let mut kernel = Kernel { input: leap_kernel::parse::Input::new(std::num::NonZeroUsize::MIN), to: super::super::ToKernel::new() };
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, crate::instr::count_with_threads()).unwrap();
        let mut output = output.as_slice();
        for _ in 0..6 {
            let Response { result, .. } = receive(&mut output).unwrap();
            result.unwrap();
        }
        for expected in [vec![0], vec![0], vec![0], vec![0]] {
            let Response { result, .. } = receive(&mut output).unwrap();
            assert_eq!(result.unwrap(), expected);
        }
        assert!(output.is_empty());
    }

    #[test]
    fn request_universes_are_reclaimed_without_reusing_kernel_memos() {
        let mut source = Store::empty();
        let mut decoded = Store::empty();
        decoded.lv.checkpoint();
        let mut kernel = Kernel { input: leap_kernel::parse::Input::new(std::num::NonZeroUsize::MIN), to: super::super::ToKernel::new() };
        for i in 1..64 {
            let u = source.names.num(Name::ANON, i);
            let level = source.lv.param(u);
            let level = source.lv.succ(level);
            let ty = source.sort(level);
            let c = Const { name: source.names.num(Name::ANON, i + 64), lparams: vec![u], ty, kind: Kind::Axiom, unsafe_: false };
            let (store, cs) = crate::ingest::read_module(decoded, &Writer::transport(&source, &[&c]));
            decoded = store;
            kernel.check(&decoded, &cs.iter().collect::<Vec<_>>()).unwrap();
            reset_request_terms(&mut kernel, &mut decoded);
            assert_eq!(decoded.lv.len(), 1);
            assert_eq!(decoded.lv.list_len(), 1);
            assert!(kernel.declared(&decoded, cs[0].name));
        }
        assert_eq!(kernel.input.count(), 63);
    }

    #[test]
    fn completed_inductive_blocks_are_not_resent_with_later_declarations() {
        let mut st = Store::empty();
        let root = st.names.of("Unit");
        let ctor = st.names.str(root, "mk");
        let instance = st.names.of("unit");
        let level = st.lv.succ(crate::level::LevelStore::ZERO);
        let sort = st.sort(level);
        let ty = st.cnst(root, &[]);
        let block = Const { name: root, lparams: vec![], ty: sort,
            kind: Kind::Induct { nparams: 0, nindices: 0, all: vec![root], ctors: vec![ctor],
                is_rec: false, reflexive: false, nnested: 0 }, unsafe_: false };
        let constructor = Const { name: ctor, ty,
            kind: Kind::Ctor { induct: root, cidx: 0, nparams: 0, nfields: 0 }, ..block.clone() };
        let value = Const { name: instance, ty, kind: Kind::Axiom, ..block.clone() };
        let cs = [&block, &constructor, &value];
        let env = Env::new(cs.iter().map(|c| (*c).clone()).collect());
        let at = |n| Confirmed::At(env.index_of(n).unwrap());
        let mut kept = Kept { confirmed: [at(root), at(ctor)].into_iter().collect(), ..Kept::default() };
        let pending = kept.unchecked(&cs, &env);
        assert_eq!(pending.iter().map(|c| c.name).collect::<Vec<_>>(), [instance]);
        assert!(kept.unchecked(&cs[..2], &env).is_empty());

        // An incomplete confirmation still has to transmit a decodable, whole inductive block.
        kept.confirmed = [at(root)].into_iter().collect();
        let partial = kept.unchecked(&cs, &env);
        let (_, decoded) = crate::ingest::read_module(Store::empty(), &Writer::transport(&st, &partial));
        assert_eq!(decoded.len(), 3);
        let mut kernel = Kernel { input: leap_kernel::parse::Input::new(std::num::NonZeroUsize::MIN), to: super::super::ToKernel::new() };
        kernel.check(&st, &cs[..2]).unwrap();
        kernel.check(&st, &pending).unwrap();
        assert!(kernel.declared(&st, instance));
    }

    #[test]
    fn request_terms_are_reclaimed_and_declarations_checked_once() {
        let mut st = Store::empty();
        let prop = st.prop();
        let x = st.bvar(0);
        let y = st.bvar(1);
        let body = st.pi(Name::ANON, BI::Default, x, y);
        let ty = st.pi(Name::ANON, BI::Default, prop, body);
        let value = st.lam(Name::ANON, BI::Default, x, x);
        let value = st.lam(Name::ANON, BI::Default, prop, value);
        let good = Const { name: st.names.of("identity"), lparams: vec![], ty, kind: Kind::Thm { value, all: Block::Alone }, unsafe_: false };
        let bad = Const { name: st.names.num(good.name, 17), kind: Kind::Thm { value: prop, all: Block::Alone }, ..good.clone() };
        let other = Const { name: st.names.of("other"), ty: prop, kind: Kind::Axiom, ..good.clone() };
        let mut input = Vec::new();
        for c in [&good, &good, &bad, &other] { send(&mut input, &Request::Check(Writer::transport(&st, &[c]))).unwrap(); }
        for value in [value, prop] {
            let query = Const { name: Name::ANON, kind: Kind::Def { value, hints: Hints::Opaque, all: Block::Alone, partial: false }, ..good.clone() };
            send(&mut input, &Request::Query(Writer::transport(&st, &[&query]))).unwrap();
        }
        send(&mut input, &Request::Declared(name(&st, good.name))).unwrap();
        send(&mut input, &Request::Declared(name(&st, bad.name))).unwrap();
        send(&mut input, &Request::Quit).unwrap();
        let mut kernel = Kernel { input: leap_kernel::parse::Input::new(std::num::NonZeroUsize::MIN), to: super::super::ToKernel::new() };
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, crate::instr::count_with_threads()).unwrap();
        let mut output = output.as_slice();
        // The refused theorem is replaced by an axiom at its type (`addAsAxiom`).
        for success in [true, true, true, true, true, false] {
            let Response { result, .. } = receive(&mut output).unwrap();
            assert_eq!(result.is_ok(), success);
        }
        for expected in [vec![1], vec![1]] {
            let Response { result, .. } = receive(&mut output).unwrap();
            assert_eq!(result.unwrap(), expected);
        }
        assert!(output.is_empty());
        assert_eq!(kernel.input.count(), 3);
    }
}
