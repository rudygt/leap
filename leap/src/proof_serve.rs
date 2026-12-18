#![forbid(unsafe_code)]
//! `leap-elab proof-serve`: warm elaboration sessions over one header, for checking many proofs that share it (a
//! prover's or an RL verifier's stream, where every proof starts with the same imports).
//!
//! The front resolves the workspace for a document that is only the header, as a language server's file worker does
//! (`lsp::worker::run`), and starts `proof-serve-template` with the session's base. The template loads the base once
//! (`LspBase::load`, as `lsp-template` does), then forks `--workers` session workers. Each worker opens an
//! `LspSession` over the header and elaborates it once; then, for each connection to `--socket`, it reads one request
//! (a JSON object on one line: `{"text": "...", "id": ...}`), elaborates the request's text as the next version of
//! its document, so that only the commands after the header run, and answers with one JSON line: the outcome, the
//! diagnostics as the language server publishes them, and the time. Every request replaces the document after the
//! header, so requests do not see each other's declarations.
//!
//! The template prints `proof-serve: ready` on stdout once its first workers elaborated the header. A worker that
//! served `--max-requests` requests ends, and the template forks a fresh one, which inherits what the ended workers
//! learned (`LspBase::absorb_learned`). With `--workers 1`, the ready point is where a VM snapshot can be taken:
//! every clone restored from it answers its request without loading or elaborating the header.
use crate::build::lsp_env::{BaseSpec, ElaborateEvent, ElaborateOutcome, LspBase, LspSession, SessionConfig};
use crate::lsp::file_map::FileMap;
use crate::lsp::protocol::{DependencyBuildMode, LeanDiagnostic};
use std::io::{BufRead, BufReader, Read, Write};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::PathBuf;
use std::time::{Duration, Instant};

const USAGE: &str = "usage: leap-elab proof-serve --socket PATH --header-file FILE [--workers N] [--max-requests N] \
[--file PATH] [--build-mode always|once|never]  (in the workspace's directory)";

/// What the front hands the template: the base it loads, the session each worker opens, and how it serves.
#[derive(serde::Serialize, serde::Deserialize)]
struct Template {
    base: BaseSpec,
    /// The session's `SessionConfig`, as JSON: each worker reads its own.
    config: String,
    header: String,
    socket: PathBuf,
    workers: usize,
    max_requests: usize,
}

#[derive(serde::Deserialize)]
struct Request {
    text: String,
    #[serde(default)]
    id: serde_json::Value,
}

#[derive(serde::Serialize)]
struct Response {
    id: serde_json::Value,
    /// `done`, `cancelled`, `header_changed` (the request's imports are not the server's) or `fatal_header`.
    outcome: &'static str,
    errors: usize,
    diagnostics: Vec<LeanDiagnostic>,
    elab_ms: f64,
    worker: u32,
}

fn arg<'a>(args: &'a [String], name: &str) -> Option<&'a str> {
    args.iter().position(|a| a == name).and_then(|i| args.get(i + 1)).map(String::as_str)
}

/// `proof-serve`: resolve the workspace for the header and run the template over it until it ends.
pub fn front(args: &[String]) -> i32 {
    let (Some(socket), Some(header_file)) = (arg(args, "--socket"), arg(args, "--header-file")) else {
        eprintln!("{USAGE}");
        return 2;
    };
    let number = |name: &str, default: usize| match arg(args, name) {
        None => Ok(default),
        Some(v) => v.parse::<usize>().map_err(|e| format!("{name} {v}: {e}")),
    };
    let (workers, max_requests) = match (number("--workers", 1), number("--max-requests", 0)) {
        (Ok(w), Ok(m)) if w > 0 => (w, m),
        (Err(e), _) | (_, Err(e)) => {
            eprintln!("proof-serve: {e}\n{USAGE}");
            return 2;
        }
        _ => {
            eprintln!("proof-serve: --workers must be at least 1");
            return 2;
        }
    };
    let build_mode = match arg(args, "--build-mode").unwrap_or("once") {
        "always" => DependencyBuildMode::Always,
        "once" => DependencyBuildMode::Once,
        "never" => DependencyBuildMode::Never,
        other => {
            eprintln!("proof-serve: unknown --build-mode {other}\n{USAGE}");
            return 2;
        }
    };
    let header = match std::fs::read_to_string(header_file) {
        Ok(h) => h,
        Err(e) => {
            eprintln!("proof-serve: {header_file}: {e}");
            return 1;
        }
    };
    let workspace = match std::env::current_dir() {
        Ok(d) => d,
        Err(e) => {
            eprintln!("proof-serve: the current directory: {e}");
            return 1;
        }
    };
    let file = arg(args, "--file").map_or_else(|| workspace.join("ProofServe.lean"), PathBuf::from);
    let file = if file.is_absolute() { file } else { workspace.join(file) };
    let uri = format!("file://{}", file.display());
    let setup = crate::cli::resolve_lsp_document_with_progress(
        &uri,
        &header,
        &workspace,
        false,
        build_mode,
        &mut |line| eprintln!("proof-serve: {line}"),
        &|| false,
    );
    if let Some(err) = setup.startup_error {
        eprintln!("proof-serve: {err}");
        return 1;
    }
    let config = SessionConfig {
        set_dir: setup.set_dir,
        uri,
        file_path: setup.file_path,
        module_name: setup.module_name,
        settings: setup.module_settings,
        natives: setup.natives.iter().map(|(k, v)| (k.clone(), PathBuf::from(v))).collect(),
        precompiled: setup.precompiled,
        silent_diagnostic_support: false,
        init_params_json: String::new(),
        has_widgets: false,
    };
    let base = match LspSession::base_spec(&config, &header) {
        Ok(base) => base,
        Err((_, err)) => {
            eprintln!("proof-serve: {err}");
            return 1;
        }
    };
    let template = Template {
        base,
        config: serde_json::to_string(&config).expect("serialize the session's configuration"),
        header,
        socket: PathBuf::from(socket),
        workers,
        max_requests,
    };
    // The template runs in the workspace's toolchain, as a language server's template does (`lsp::template::ensure`).
    let exe = match std::env::current_exe() {
        Ok(exe) => exe,
        Err(e) => {
            eprintln!("proof-serve: {e}");
            return 1;
        }
    };
    let mut cmd = std::process::Command::new(exe);
    cmd.arg("proof-serve-template").stdin(std::process::Stdio::piped());
    if !setup.toolchain_dir.as_os_str().is_empty() {
        cmd.env("LEAP_TOOLCHAIN", &setup.toolchain_dir).env_remove("LEAP_LEAN_PATH");
    }
    if !setup.src_search_path.is_empty() {
        cmd.env("LEAN_SRC_PATH", &setup.src_search_path);
    }
    let mut child = match cmd.spawn() {
        Ok(child) => child,
        Err(e) => {
            eprintln!("proof-serve: start the template: {e}");
            return 1;
        }
    };
    let input = serde_json::to_vec(&template).expect("serialize the template");
    if let Err(e) = child.stdin.take().expect("the template's input").write_all(&input) {
        eprintln!("proof-serve: start the template: {e}");
        return 1;
    }
    match child.wait() {
        Ok(status) => status.code().unwrap_or(1),
        Err(e) => {
            eprintln!("proof-serve: wait for the template: {e}");
            1
        }
    }
}

/// `proof-serve-template`: load the base its input specifies, fork the session workers, keep `--workers` of them.
pub fn template() -> i32 {
    lean_rt::obj::prepare_file_build_allocator();
    let mut input = Vec::new();
    if let Err(e) = std::io::stdin().read_to_end(&mut input) {
        eprintln!("proof-serve: read the template: {e}");
        return 1;
    }
    let spec: Template = match serde_json::from_slice(&input) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("proof-serve: invalid template: {e}");
            return 1;
        }
    };
    drop(input);
    let _ = std::fs::remove_file(&spec.socket);
    let listener = match UnixListener::bind(&spec.socket) {
        Ok(l) => l,
        Err(e) => {
            eprintln!("proof-serve: listen at {}: {e}", spec.socket.display());
            return 1;
        }
    };
    let t0 = Instant::now();
    let mut base = match LspBase::load(spec.base.clone(), &mut |line| eprintln!("proof-serve: {line}")) {
        Ok(base) => base,
        Err((_, err)) => {
            eprintln!("proof-serve: load the base: {err}");
            return 1;
        }
    };
    base.prepare_forks();
    eprintln!("proof-serve: base loaded in {} ms", t0.elapsed().as_millis());
    // A worker writes one byte on this socket once its header is elaborated.
    let (mut ready_rx, ready_tx) = match UnixStream::pair() {
        Ok(p) => p,
        Err(e) => {
            eprintln!("proof-serve: a socket pair: {e}");
            return 1;
        }
    };
    ready_rx.set_nonblocking(true).expect("a nonblocking socket");
    let parent = std::process::id() as libc::pid_t;
    let mut workers: Vec<std::os::fd::OwnedFd> = Vec::new();
    let mut forks = 0usize;
    let mut ready = 0usize;
    loop {
        let announced = ready >= spec.workers;
        let before = workers.len();
        workers.retain(|w| !crate::build::recovery::exited(w));
        if workers.len() < before {
            if !announced {
                // Before the first workers are ready, an ended worker means the header failed: do not fork it again.
                eprintln!("proof-serve: a worker ended before it was ready");
                return 1;
            }
            // The ended workers saved what they learned: the next ones inherit it.
            base.absorb_learned();
        }
        while workers.len() < spec.workers && (announced || forks < spec.workers) {
            forks += 1;
            let kernel = format!("leap-proof-kernel-{parent}-{forks}");
            if let Err(e) = base.fork_kernel(&kernel) {
                eprintln!("proof-serve: open a kernel session: {e}");
                return 1;
            }
            match crate::build::recovery::fork_child("a proof worker") {
                crate::build::recovery::Forked::Child => {
                    crate::build::recovery::die_with_parent(parent);
                    drop(ready_rx);
                    let code = worker(base, &spec, &listener, &kernel, ready_tx);
                    std::process::exit(code);
                }
                crate::build::recovery::Forked::Parent(_, pidfd) => workers.push(pidfd),
            }
        }
        if !announced {
            let mut bytes = [0u8; 64];
            match ready_rx.read(&mut bytes) {
                Ok(n) => ready += n,
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {}
                Err(e) => {
                    eprintln!("proof-serve: read the workers' readiness: {e}");
                    return 1;
                }
            }
            if ready >= spec.workers {
                println!("proof-serve: ready ({} workers, {} ms)", spec.workers, t0.elapsed().as_millis());
                let _ = std::io::stdout().flush();
            }
        }
        std::thread::sleep(Duration::from_millis(if ready >= spec.workers { 20 } else { 2 }));
    }
}

/// A session worker: open the session over the header, elaborate it, tell the template, then serve requests.
fn worker(mut base: LspBase, spec: &Template, listener: &UnixListener, kernel: &str, mut ready: UnixStream) -> i32 {
    let id = std::process::id();
    if let Err(e) = base.after_fork(kernel) {
        eprintln!("proof-serve[{id}]: connect to the kernel: {e}");
        return 1;
    }
    let config: SessionConfig = serde_json::from_str(&spec.config).expect("the session's configuration");
    let t0 = Instant::now();
    let header_map = FileMap::new(&spec.header);
    let mut session = match LspSession::enter(base, config, &header_map) {
        Ok(s) => s,
        Err((_, err)) => {
            eprintln!("proof-serve[{id}]: open the session: {err}");
            return 1;
        }
    };
    let (outcome, diagnostics) = elaborate(&mut session, &header_map, 1, true);
    let errors = error_count(&diagnostics);
    if !matches!(outcome, ElaborateOutcome::Done { .. }) || errors > 0 {
        eprintln!("proof-serve[{id}]: the header did not elaborate ({outcome:?}, {errors} errors):");
        for d in diagnostics.iter().filter(|d| d.severity == Some(1)) {
            eprintln!("  {}", d.message);
        }
        return 1;
    }
    session.save_learned();
    crate::elab::lean_meta::finish_run::<crate::meta::Meta>();
    eprintln!("proof-serve[{id}]: header elaborated in {} ms", t0.elapsed().as_millis());
    if ready.write_all(b"1").is_err() {
        return 1;
    }
    drop(ready);
    let mut version = 1i64;
    let mut served = 0usize;
    loop {
        let stream = match listener.accept() {
            Ok((stream, _)) => stream,
            Err(e) => {
                eprintln!("proof-serve[{id}]: accept: {e}");
                return 1;
            }
        };
        version += 1;
        if let Err(e) = serve(&mut session, stream, version) {
            eprintln!("proof-serve[{id}]: a request: {e}");
        }
        lean_rt::obj::release_unused_small_objects();
        crate::elab::return_freed_memory();
        served += 1;
        if spec.max_requests > 0 && served >= spec.max_requests {
            session.save_learned();
            return 0;
        }
    }
}

/// One connection: read its request, elaborate it as the document's `version`, answer.
fn serve(session: &mut LspSession, stream: UnixStream, version: i64) -> std::io::Result<()> {
    let mut line = String::new();
    BufReader::new(&stream).read_line(&mut line)?;
    let request: Request = serde_json::from_str(&line).map_err(std::io::Error::other)?;
    let t0 = Instant::now();
    let map = FileMap::new(&request.text);
    let (outcome, diagnostics) = elaborate(session, &map, version, false);
    let response = Response {
        id: request.id,
        outcome: match outcome {
            ElaborateOutcome::Done { .. } => "done",
            ElaborateOutcome::Cancelled => "cancelled",
            ElaborateOutcome::HeaderChanged => "header_changed",
            ElaborateOutcome::FatalHeader => "fatal_header",
        },
        errors: error_count(&diagnostics),
        diagnostics,
        elab_ms: t0.elapsed().as_secs_f64() * 1000.0,
        worker: std::process::id(),
    };
    let mut out = serde_json::to_vec(&response).map_err(std::io::Error::other)?;
    out.push(b'\n');
    (&stream).write_all(&out)?;
    stream.shutdown(std::net::Shutdown::Write)
}

/// Elaborate `map` as `version` of the session's document; the diagnostics it ends with, as a language server's
/// client accumulates them (a full set replaces, an incremental one extends).
fn elaborate(session: &mut LspSession, map: &FileMap, version: i64, initial: bool) -> (ElaborateOutcome, Vec<LeanDiagnostic>) {
    crate::lsp::set_cancelled(false);
    let mut diagnostics: Vec<LeanDiagnostic> = Vec::new();
    let outcome = session.elaborate(
        map,
        version,
        initial,
        &|| false,
        |event| match event {
            ElaborateEvent::Progress { .. } => {}
            ElaborateEvent::Diagnostics { diagnostics: d, is_incremental } => {
                if !is_incremental {
                    diagnostics.clear();
                }
                diagnostics.extend(d);
            }
            ElaborateEvent::Fatal { diagnostics: d } => diagnostics = d,
        },
        |_| None,
        |_, _| {},
    );
    (outcome, diagnostics)
}

fn error_count(diagnostics: &[LeanDiagnostic]) -> usize {
    diagnostics.iter().filter(|d| d.severity == Some(1)).count()
}

