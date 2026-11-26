use leap_elab::artifact;
mod build;
mod shared;
mod elab;
mod env;
mod expr;
mod instr;
mod info;
mod ingest;
mod json;
mod kernel;
mod known;
mod lean_map;
mod level;
mod meta;
mod modules;
mod name;
mod parse;
mod core;
mod pp;
mod pretty;
mod qlog;
mod probe;
mod tactic_dump;
mod gate;
mod record;
mod run;
mod stack;
mod worker_lifetime;
mod syntax;
mod term;

#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn main() {
    stack::run(command)
}

fn command() {
    let args: Vec<String> = std::env::args().collect();
    let command = args.get(1).map(String::as_str);
    #[cfg(target_os = "macos")]
    if matches!(command, Some("build-worker" | "kernel-worker")) {
        worker_lifetime::watch_parent();
    }
    if matches!(command, Some("build" | "build-worker" | "kernel-worker")) {
        unsafe extern "C" { fn leap_configure_build_allocator(); }
        unsafe { leap_configure_build_allocator(); }
    }
    match command {
        Some("kernel-worker") => kernel::worker::serve(),
        Some("native-env") => elab::lean_meta::native_env(&args[2..]),
        Some("tactic-dump") => {
            // tactic-dump PROJECT DEPS EXPORT META PARSE OUT MODULE START END [--parser-bootstrap EXPORT] [TRACE…]:
            // MODULE's tactic trace in a build of MODULE and the project modules it imports over the dependency set DEPS.
            lean_rt::obj::prepare_file_build_allocator();
            let p = |i: usize| std::path::Path::new(&args[i]);
            let (bootstrap, traces) = match &args[11..] {
                [flag, dir, traces @ ..] if flag == "--parser-bootstrap" => (Some(std::path::Path::new(dir)), traces),
                traces => (None, traces),
            };
            tactic_dump::init(&build::layout::source(p(2), &args[8]), p(7), args[9].parse().expect("START"), args[10].parse().expect("END"), traces);
            build::driver::build(p(2), p(3), p(4), p(5), p(6), p(7), &args[8..9], bootstrap, None, false);
        }
        Some("measure-memory") => {
            assert!(args.len() >= 4, "measure-memory OUT PROGRAM [ARG…]");
            let out = &args[2];
            let code = build::memory::measure_command(std::path::Path::new(out), &args[3..]).expect("measure command memory");
            std::process::exit(code);
        }
        Some("build") => {
            let status = build::recovery::supervise(&args[2..]);
            std::process::exit(status);
        }
        Some("artifact-format") => {
            // artifact-format: the artifact toolchain identity, a dependency set's `format` (build/deps.rs).
            println!("{}", artifact::hex(&artifact::toolchain()));
        }
        Some("deps-empty") => {
            // deps-empty HEAD SET: the empty dependency set, with HEAD as its head.jsonl (build/deps.rs).
            build::deps::empty(std::path::Path::new(&args[2]), std::path::Path::new(&args[3]));
        }
        Some("deps-set") => {
            // deps-set OUT BASE SET: the dependency set of the build in OUT over its dependency set BASE (build/deps.rs).
            let p = |i: usize| std::path::Path::new(&args[i]);
            build::deps::from_build(p(2), p(3), p(4));
        }
        Some("build-worker") => {
            lean_rt::obj::prepare_file_build_allocator();
            // build PROJECT DEPS EXPORT META PARSE OUT [--parser-bootstrap EXPORT] [--toolchain] [MODULE…]: build every
            // module of the project checked out at PROJECT over the dependency set DEPS, or the named ones and the
            // project modules they import (build/driver.rs); with --toolchain, each module is stock's, stood in.
            let p = |i: usize| std::path::Path::new(&args[i]);
            let t = build::targets(&args[8..]);
            build::driver::build(p(2), p(3), p(4), p(5), p(6), p(7), &t.only, t.parser_bootstrap, t.lake_workspace, t.toolchain);
        }
        Some("equiv") => {
            // equiv STOCK.bin OURS.bin [STOCK.jsonl OURS.jsonl]
            let read = |i: usize| std::fs::read(&args[i]).unwrap_or_else(|e| panic!("{}: {e}", args[i]));
            let st = env::Store::empty();
            let (st, mut r) = build::equiv::constants(st, &read(2), &read(3));
            if args.len() > 5 {
                let s = |i: usize| String::from_utf8(read(i)).expect("UTF-8");
                build::equiv::records(&st.names, &s(4), &s(5), &mut r);
            }
            let show = |n: name::Name| st.names.display(n);
            for n in &r.missing { println!("missing {}", show(*n)); }
            for n in &r.extra { println!("extra {}", show(*n)); }
            for (n, f) in &r.differ { println!("differs {}: {f}", show(*n)); }
            for x in &r.missing_records { println!("missing record {x}"); }
            for x in &r.extra_records { println!("extra record {x}"); }
            for (a, b) in &r.renamed { println!("renamed {} to {}", show(*a), show(*b)); }
            println!("{}", if r.first_difference(&st.names).is_none() { "compatible" } else { "not compatible" });
        }
        Some("equiv-show") => {
            // equiv-show STOCK.bin OURS.bin NAME [DEPTH]: where the constant NAME differs.
            let read = |i: usize| std::fs::read(&args[i]).unwrap_or_else(|e| panic!("{}: {e}", args[i]));
            let depth = args.get(5).map_or(6, |d| d.parse().expect("a depth"));
            println!("{}", build::equiv::show_difference(&read(2), &read(3), &args[4], depth));
        }
        Some("equiv-diff") => {
            // equiv-diff STOCK.bin OURS.bin NAME[=OURNAME] [--corpus ENV]: structural subterm and path as JSON.
            let read = |i: usize| std::fs::read(&args[i]).unwrap_or_else(|e| panic!("{}: {e}", args[i]));
            let corpus=args.get(5).filter(|s|s.as_str()=="--corpus").map(|_|std::path::Path::new(&args[6]));
            println!("{}",build::equiv::term_difference(&read(2),&read(3),&args[4],corpus));
        }
        Some("build-env") => {
            // build-env MODULES META DIR: the snapshot of an environment exported per module with its elaboration data,
            // reusing DIR's snapshot up to the first module that changed since it was built.
            let dir = std::path::Path::new(&args[4]);
            let export = std::path::Path::new(&args[2]);
            let (mut st, env, modules, table, dups) = ingest::build(export, dir);
            let env_names = st.names.len() as u32;
            let info = info::Info::load(&mut st.names, std::path::Path::new(&args[3]));
            eprintln!("{} constants, {} nodes, {} names, {} levels", env.len(), st.ex.len(), st.names.len(), st.lv.len());
            let stamp = env::save(dir, &st, &env, env_names, export, &modules, &table, &dups).expect("save");
            info.save(dir, stamp).expect("save elaboration data");
        }
        Some("build-meta") => {
            // build-meta META DIR: replace the elaboration data of the snapshot in DIR by META's.
            let dir = std::path::Path::new(&args[3]);
            let mut names = env::env_names(dir);
            let info = info::Info::load(&mut names, std::path::Path::new(&args[2]));
            let stamp = env::save_names(dir, &names).expect("save names");
            info.save(dir, stamp).expect("save elaboration data");
        }
        Some("rehash") => env::rehash(std::path::Path::new(&args[2])).expect("rehash"),
        Some("lparams") => {
            let (mut st, env, _) = env::load(std::path::Path::new(&args[2]));
            for a in &args[3..] {
                let n = st.names.of(a);
                match env.get(n) {
                    Some(c) => println!("{a}: {:?}", c.lparams.iter().map(|p| st.names.display(*p)).collect::<Vec<_>>()),
                    None => println!("{a}: not found"),
                }
            }
        }
        Some("run") => {
            // run ENV CORPUS EXPORT OUT [--only RANGES] [--qlog DIR] [--module-env] [-Dname=value] [-v]: elaborate
            // the corpus and gate each declaration against stock's export EXPORT (run.rs, gate.rs); with
            // --module-env, each declaration sees its module's environment (its import closure and itself),
            // otherwise the whole snapshot's.
            run(elab::Elab::new(load(&args[2])), &args);
        }
        Some("corpus-dump") => {
            // corpus-dump ENV LINE.jsonl EXPORT OUT: replay one positioned corpus line and retain its terms.
            let mut m=load(&args[2]);
            m.modules=Some(modules::Modules::load(std::path::Path::new(&args[2]),&mut m.st.names,&m.env));
            let out=std::path::Path::new(&args[5]);
            let source=out.parent().unwrap().join("syntax.txt");
            let state:serde_json::Value=serde_json::from_slice(&std::fs::read(out.parent().unwrap().join("command.json")).unwrap()).unwrap();
            tactic_dump::init(&source,out,0,state["end"].as_u64().unwrap() as u32,&args[6..]);
            let options: Vec<_> = state["options"].as_object().expect("corpus options").iter()
                .map(|(name, value)| (name.clone(), value.to_string())).collect();
            for (name, value) in &options { m.project_opts.set(name, value); }
            let mut e=elab::Elab::new(m);
            e.project_options.extend(options);
            tactic_dump::options(&mut e);
            run::run(&mut e,&args[3],&args[4],&args[5],&run::Options {only:None,verbose:false,module_env:true});
        }
        Some("replay") => {
            // replay ENV LOGDIR [--only RANGES] [-v]: run the core over a query log.
            replay(elab::Elab::new(load(&args[2])), &args);
        }
        Some("type") => {
            let m = load(&args[2]);
            for a in &args[3..] {
                let mut m2 = m;
                let n = m2.st.names.of(a);
                let t = m2.env.get(n).map(|c| (c.ty, c.value()));
                match t {
                    Some((t, v)) => {
                        println!("{a} : {}", pp::pp(&m2, t, 20));
                        if let Some(v) = v {
                            println!("  := {}", pp::pp(&m2, v, 12));
                        }
                    }
                    None => println!("{a}: not found"),
                }
                return;
            }
        }
        Some("predef-lines") => {
            // predef-lines ENV OUT: the development corpus of the definition machinery (elab/src/elab/predef/dev.rs).
            let mut m = load(&args[2]);
            elab::predef::dev::lines(&mut m, &args[3]);
        }
        Some("match-eqs-check") => {
            // match-eqs-check ENV: the match equations leap-elab makes against the stock ones in the environment.
            let mut m = load(&args[2]);
            m.modules = Some(modules::Modules::load(std::path::Path::new(&args[2]), &mut m.st.names, &m.env));
            let mut e = elab::Elab::new(m);
            elab::predef::dev::match_eqs_check(&mut e);
        }
        Some("splitter-check") => {
            // splitter-check ENV: the splitters leap-elab makes against the stock ones in the environment.
            let m = load(&args[2]);
            let mut e = elab::Elab::new(m);
            elab::matcher::splitter_check(&mut e);
        }
        Some("rec-census") => {
            // rec-census ENV: the environment's theorems by structural recursion, over inductive predicates or not.
            let m = load(&args[2]);
            let mut e = elab::Elab::new(m);
            elab::predef::dev::rec_census(&mut e);
        }
        Some("match-congr-check") => {
            // match-congr-check ENV: the match congruence equations leap-elab makes against the stock ones.
            let mut m = load(&args[2]);
            m.modules = Some(modules::Modules::load(std::path::Path::new(&args[2]), &mut m.st.names, &m.env));
            let mut e = elab::Elab::new(m);
            elab::predef::dev::match_congr_check(&mut e);
        }
        Some("matcher-transform-check") => {
            // matcher-transform-check ENV: every matcher transformed onto its splitter, type-checked.
            let mut m = load(&args[2]);
            m.modules = Some(modules::Modules::load(std::path::Path::new(&args[2]), &mut m.st.names, &m.env));
            let mut e = elab::Elab::new(m);
            elab::predef::dev::matcher_transform_check(&mut e);
        }
        Some("eqns-check") => {
            // eqns-check ENV: the equation lemmas leap-elab makes against the stock ones in the environment.
            let mut m = load(&args[2]);
            m.modules = Some(modules::Modules::load(std::path::Path::new(&args[2]), &mut m.st.names, &m.env));
            let mut e = elab::Elab::new(m);
            elab::predef::dev::eqns_check(&mut e);
        }
        Some("constructions-check") => {
            // constructions-check ENV: casesOn and recOn made for every inductive type against the stock ones.
            let m = load(&args[2]);
            let mut e = elab::Elab::new(m);
            elab::constructions::constructions_check(&mut e);
        }
        Some("parse-diff") => {
            // parse-diff STOCK P=ROOT... [--stock-state-scaffold]: leap's parser against stock's trees (bench/file-build).
            parse::diff::main(&args[2..]);
        }
        Some("pretty-check") => {
            // pretty-check FORMATS: Std.Format layouts against Lean's (FormatCases.lean).
            pretty::check::main(&args[2..]);
        }
        Some("parse-stage") => {
            // parse-stage PROJECT DEPS EXPORT STOCK OUT: the parse stage of a file build over the dependency set DEPS,
            // against stock's trees.
            parse::stage::main(&args[2..]);
        }
        Some("syntax-check") => {
            // syntax-check STOCK P=ROOT=ENV...: the syntax-extending commands' constants and parser entries against stock's.
            elab::syntax_cmds::check::main(&args[2..]);
        }
        Some("probe") => {
            let mut m = load(&args[2]);
            probe::run(&mut m);
        }
        _ => {
            eprintln!("usage: leap-elab build-env MODULES META DIR");
            std::process::exit(2);
        }
    }
}

fn run(mut e: elab::Elab<meta::Meta>, args: &[String]) {
    let mut only = None;
    let mut verbose = false;
    let mut module_env = false;
    {
        let m = &mut e.m;
        m.modules = Some(modules::Modules::load(std::path::Path::new(&args[2]), &mut m.st.names, &m.env));
    }
    let mut i = 6;
    while i < args.len() {
        match args[i].as_str() {
            "--only" => {
                only = Some(parse_ranges(&args[i + 1]));
                i += 1;
            }
            "--qlog" => {
                let m = &mut e.m;
                m.qlog = Some(Box::new(qlog::QLog::new(&args[i + 1], m)));
                i += 1;
            }
            "-v" => verbose = true,
            "--module-env" => module_env = true,
            a if a.starts_with("-D") => {
                let (k, v) = a[2..].split_once('=').expect("-Dname=value");
                e.m.project_opts.set(k, v);
                e.project_options.push((k.to_owned(), v.to_owned()));
            }
            _ => {}
        }
        i += 1;
    }
    run::run(&mut e, &args[3], &args[4], &args[5], &run::Options { only, verbose, module_env });
    let x = &e.m.xcache;
    eprintln!("instance answers from earlier declarations: {} reused, {} not read for the hidden target, {} stored", x.hits, x.refused, x.stores);
    let x = &e.m.xcands;
    eprintln!("instance candidates from earlier declarations: {} reused, {} not read for the hidden target, {} stored", x.hits, x.refused, x.stores);
    let x = &e.m.lasting;
    eprintln!("instantiated constants from earlier declarations: {} reused, {} stored", x.hits.get(), x.stores);
    let st = &e.m.st;
    let (pl, pls) = st.lv.persisted_len();
    eprintln!("persistent segment: {} terms, {} levels, {} level lists", st.ex.persisted_len(), pl, pls);
    if let Some(q) = &e.m.qlog {
        eprintln!("query log: {} queries, {:.1} MB", q.queries, q.bytes as f64 / 1e6);
    }
    // The process ends here; tearing the environment down would only cost time.
    std::mem::forget(e);
}

fn replay(mut e: elab::Elab<meta::Meta>, args: &[String]) {
    let names = e.m.data_names;
    let only = args.iter().position(|a| a == "--only").map(|i| parse_ranges(&args[i + 1]));
    let verbose = args.iter().any(|a| a == "-v");
    let mut files: Vec<_> = std::fs::read_dir(&args[3]).expect("log dir").map(|f| f.unwrap().path()).filter(|p| p.extension().is_some_and(|x| x == "qlog")).collect();
    files.sort();
    let mut stats = qlog::Stats::default();
    if std::env::var_os("LEAP_REUSE").is_some() {
        let mut r = qlog::Reuse::default();
        // LEAP_REUSE=CORPUS counts only reuse within a module of the corpus.
        if let Some(path) = std::env::var_os("LEAP_REUSE").filter(|p| !p.is_empty()) {
            use std::hash::{Hash, Hasher};
            let text = std::fs::read_to_string(path).expect("corpus");
            r.modules = Some(
                text.lines()
                    .map(|l| {
                        let v: serde_json::Value = serde_json::from_str(l).unwrap_or_default();
                        let mut h = std::collections::hash_map::DefaultHasher::new();
                        v["module"].as_str().unwrap_or("").hash(&mut h);
                        h.finish()
                    })
                    .collect(),
            );
        }
        stats.reuse = Some(r);
    }
    for f in files {
        let idx: usize = f.file_stem().unwrap().to_str().unwrap().parse().unwrap();
        if only.as_ref().is_some_and(|o| !o.contains(&idx)) {
            continue;
        }
        let bytes = std::fs::read(&f).unwrap();
        let before: Vec<u64> = stats.kinds.iter().map(|k| k.instructions).collect();
        qlog::replay_file(&mut e.m, names, &bytes, &mut stats);
        if verbose {
            let d: Vec<String> = stats.kinds.iter().zip(&before).map(|(k, b)| format!("{:.1}", (k.instructions - b) as f64 / 1e6)).collect();
            eprintln!("decl {idx}: {} M", d.join(" "));
        }
    }
    qlog::print_stats(&stats);
    if let Some(r) = &stats.reuse {
        r.print();
    }
}

/// Load the environment snapshot and its elaboration data.
pub fn load(env_dir: &str) -> meta::Meta {
    let dir = std::path::Path::new(env_dir);
    let (st, env, stamp) = env::load(dir);
    let mut info = info::Info::read(dir, stamp);
    // Deserialized maps are at their exact capacity, where the misses most lookups are probe far: room for as
    // many entries again.
    macro_rules! reserve {
        ($($field:ident),*) => { $(let map = &mut *info.$field; map.reserve(map.len());)* };
    }
    reserve!(big_lits, aux_recursors, no_confusion,
        elab_as_elim, elab_without_expected_type, coe_decls, protected,
        defeq, wf_rec, partial_fixpoint);
    info.classes.reserve_imported();
    info.structures.reserve_imported();
    info.projections.reserve_imported();
    info.structural_rec.reserve_imported();
    info.no_index_keys.reserve_imported();
    let data_names = st.names.len() as u32;
    let mut m = meta::Meta::new(st, env, info);
    m.data_names = data_names;
    m.initialize_instance_view();
    m.st.lv.checkpoint();
    m.st.ex.set_checkpoint();
    m
}

/// `1,3,5-9` as a list of indices.
fn parse_ranges(s: &str) -> Vec<usize> {
    let mut v = Vec::new();
    for part in s.split(',') {
        if let Some((a, b)) = part.split_once('-') {
            v.extend(a.parse::<usize>().unwrap()..=b.parse::<usize>().unwrap());
        } else {
            v.push(part.parse().unwrap());
        }
    }
    v
}
