#[test]
fn wide_naturals_do_not_alias_expression_indices_or_parameter_counts() {
    check_project(&[("CompPoly", include_str!("../fixtures/wide_meta_nat.lean"))]);
}

#[test]
fn native_simp_preserves_callback_import_dependencies() {
    check_project(&[("CompPoly", include_str!("../fixtures/simp_callback_import_dependencies.lean"))]);
}

#[test]
fn runtime_pointer_sharing_references_floats_and_eval_errors() {
    for (module, source) in [
        ("CompPoly", include_str!("../fixtures/runtime_sharecommon_state.lean")),
        ("Aeneas", include_str!("../fixtures/runtime_sharecommon_mpz.lean")),
        ("CompPoly", include_str!("../fixtures/runtime_st_ref_identity.lean")),
        ("CompPoly", include_str!("../fixtures/runtime_float_nan_bits.lean")),
        ("Aeneas", include_str!("../fixtures/runtime_eval_const_sorry.lean")),
    ] {
        check_project(&[(module, source)]);
    }
}

/// `#eval` of a command action elaborating the commands it generates runs them in the environment it restored, and
/// the next `#eval` adds its own `_eval`.
#[test]
fn evaluated_command_actions_elaborate_in_the_restored_environment() {
    check_project(&[("CompPoly", include_str!("../fixtures/eval_generated_commands.lean"))]);
}

/// A forwarded declaration gives the module an epoch of its own before `include_str` evaluates a path in a
/// temporary environment.
#[test]
fn evaluated_file_paths_discard_their_records() {
    let modules = extra_mod_use_modules(include_str!("../fixtures/extra_mod_uses_include_str.lean"));
    assert!(!modules.iter().any(|module| module == "Init.System.FilePath"), "{modules:?}");
}

/// Proofs and definitions that run within about 15% of the heartbeats stock spends on them, the first of the module
/// to read the simp, grind and instance extensions among them.
#[test]
fn heartbeats_stay_within_stock_limits() {
    check_project(&[("CompPoly", include_str!("../fixtures/near_heartbeat_limit.lean"))]);
}

/// Attribute expansion and generated equations accept Lean's unbounded recursion-depth option.
#[test]
fn unbounded_recursion_depth_in_attributes() {
    check_project(&[("CompPoly", include_str!("../fixtures/unbounded_rec_depth_attributes.lean"))]);
}

/// Lean code that adds an extension entry and then runs native work adding another to the same extension, in one
/// frame, leaves both in the module, each once: an instance, a class and a matcher.
#[test]
fn frame_keeps_lean_and_native_records() {
    check_project(&[("CompPoly", include_str!("../fixtures/frame_mixed_records.lean"))]);
}

/// `#eval`'s Lean `elabTermForEval` reports the metavariables the native term elaborator left, with their argument
/// names, through the term state's error registry.
#[test]
fn eval_reports_unassigned_mvars() {
    check_project(&[("CompPoly", include_str!("../fixtures/eval_mvar_errors.lean"))]);
}

/// Lean code goes on after native work that dropped an alternative in which Lean code added a declaration.
#[test]
fn lean_code_goes_on_after_native_backtracking_drops_its_declarations() {
    check_project(&[("CompPoly", include_str!("../fixtures/epoch_restored_branch.lean"))]);
}

#[test]
fn declarations_compile_in_their_own_module() {
    let project = check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/compiler_producer.lean")),
        ("CompPoly", include_str!("../fixtures/compiler_importer.lean")),
    ]);
    let producer = ir_names(&project, "CompPoly.Bivariate.Bytes");
    let importer = ir_names(&project, "CompPoly");
    for name in ["compilerFixtureProducer", "compilerFixtureDirect", "compilerFixtureUnused"] {
        assert!(producer.iter().any(|n| n == name), "{name}: {producer:?}");
    }
    for name in ["compilerFixtureImporter", "compilerFixtureLocal", "compilerFixtureEvaluated", "compilerFixtureUnusedLean"] {
        assert!(importer.iter().any(|n| n == name), "{name}: {importer:?}");
    }
    assert!(!importer.iter().any(|name| name.starts_with("compilerFixtureProducer") || name.starts_with("compilerFixtureDirect")), "{importer:?}");
}

/// The formatter and parenthesizer the parser attribute hooks generate for a parser compile with the `where` helper
/// they call.
#[test]
fn parser_hooks_where_helper_compiles() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/parser_hooks_where_helper.lean"))]);
}

/// A module's initializers run from its IR when its importer imports only its IR: here the ref of a `meta section`
/// reached through a private import of a `meta import`ed module (Aesop's of Batteries' unreachable-tactic linter), which a
/// `meta initialize` of another import writes. Each lane imports the others' modules from their artifacts, so the
/// importer's lane runs the ref's initializer only as the importer's own imports reach it.
#[test]
fn initializers_of_imports_with_ir_alone_run_in_every_lane() {
    let project = fixture(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/meta_init_ref.lean")),
        ("CompPoly.Bivariate.CMvEquiv", include_str!("../fixtures/meta_init_private_import.lean")),
        ("CompPoly.Bivariate.GuruswamiSudan", include_str!("../fixtures/meta_init_meta_import.lean")),
        ("CompPoly.Bivariate.GuruswamiSudan.Interpolation", include_str!("../fixtures/meta_init_writer.lean")),
        ("CompPoly", include_str!("../fixtures/meta_init_importer.lean")),
    ]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "5".into())]);
    assert_eq!(statuses(&out, &stderr).len(), 5, "{stderr}");
}

/// A definition's compiler errors are logged at its declaration name, where Lean compiles it.
#[test]
fn compile_errors_at_the_declaration_reference() {
    check_project(&[("CompPoly", include_str!("../fixtures/compile_error_reference.lean"))]);
}

/// `interpreter.prefer_native` is a known option.
#[test]
fn interpreter_prefer_native_is_an_option() {
    check_project(&[("CompPoly", include_str!("../fixtures/interpreter_prefer_native_option.lean"))]);
}

/// `#guard_msgs` around an `#eval` that derives the instance it needs restores the scope state the deriving added.
#[test]
fn guard_msgs_eval_deriving() {
    check_project(&[("CompPoly", include_str!("../fixtures/guard_msgs_eval_deriving.lean"))]);
}

/// `#eval` of a term with `let rec`s: Lean code's `elabTerm` runs the native `let rec` elaborator, which registers
/// them in Lean code's term state for its `elabMutualDef` to lift.
#[test]
fn eval_let_rec() {
    check_project(&[("CompPoly", include_str!("../fixtures/eval_let_rec.lean"))]);
}

/// A discrimination key names its constant so that the name reads back, a name with macro scopes and a digit-only
/// component included: its instances are found.
#[test]
fn key_names_read_back() {
    check_project(&[("Aeneas", include_str!("../fixtures/key_name_escapes.lean"))]);
}

/// A native operation Lean code calls traces in Lean code's trace options, before Lean code's next own trace node.
#[test]
fn native_call_traces() {
    check_project(&[("Aeneas", include_str!("../fixtures/native_call_traces.lean"))]);
}

#[test]
fn native_binding_uses_the_core_name_generator() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/native_binding_mvar_names.lean"))]);
}

/// The code Lean compiles does not depend on the Lean runs before it in the module: code whose compilation follows the
/// hashes of the compiler's free variables compiles to the same IR after one, two or three extra runs.
#[test]
fn compiled_code_is_independent_of_earlier_runs() {
    let source = include_str!("../fixtures/join_point_context.lean");
    let (header, rest) = source.split_once('\n').unwrap();
    let ir = |runs: usize| {
        let project = check_project(&[("AeneasMeta", &format!("{header}\n{}{rest}", "run_cmd pure ()\n".repeat(runs)))]);
        ir_decls(&project, "AeneasMeta", |d| (d.field(0).downcast::<lean_rt::views::Name>().unwrap().to_string(), object_text(d)))
    };
    let plain = ir(0);
    assert!(plain.iter().any(|(n, _)| n == "postDefaultCopy"), "{plain:?}");
    for runs in 1..=3 {
        assert_eq!(ir(runs), plain, "after {runs} extra runs");
    }
}

/// Each command Lean code elaborates (`elabCommand`) runs its steps on a heartbeat budget of their own, as
/// `Command.liftCoreM` starts one: many small generated declarations within one command stay within `maxHeartbeats`.
#[test]
fn nested_commands_have_their_own_heartbeat_budget() {
    check_project(&[("CompPoly", include_str!("../fixtures/nested_command_heartbeats.lean"))]);
}

/// The zygote computes only the constants a module's process computed: a closed term of a function the process only
/// prepared (`pick`'s `loop ()`, which never terminates) stays uncomputed, as Lean's interpreter computes a constant at
/// its first use.
#[test]
fn zygote_leaves_constants_no_process_computed() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/uncomputed_constant_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/uncomputed_constant_b.lean")),
        ("CompPoly.Multilinear.Unique", include_str!("../fixtures/uncomputed_constant_c.lean")),
        ("CompPoly", include_str!("../fixtures/uncomputed_constant_root.lean")),
    ]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "2".into())]);
    assert_eq!(statuses(&out, &stderr).len(), 4, "{stderr}");
}

/// Closing a kernel worker's stdin at a request boundary (e.g. when a `--run-main` program exits)
/// ends the worker quietly without writing `kernel worker read: io error: failed to fill whole buffer`
/// to stderr.
#[test]
fn kernel_worker_clean_eof_produces_no_stderr() {
    use std::io::Read;
    use std::process::Stdio;

    let bin = env!("CARGO_BIN_EXE_leap-elab");
    for i in 0..40 {
        let mut child = Command::new(bin)
            .arg("kernel-worker")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn kernel-worker");
        let stdin = child.stdin.take().unwrap();
        let mut stdout = child.stdout.take().unwrap();
        // Wait for the worker's startup ready response so it is blocked reading its first request.
        let mut header = [0u8; 4];
        stdout.read_exact(&mut header).expect("worker ready response");
        // Drop stdin abruptly without sending `Quit`, simulating process exit.
        drop(stdin);
        let output = child.wait_with_output().expect("wait kernel-worker");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "iter {i}: status={:?} stderr={stderr}", output.status);
        assert!(stderr.is_empty(), "iter {i}: unexpected worker stderr: {stderr}");
    }
}

/// A `--run-main` program that opens an import root (`mkEmptyEnvironment`, as `docparse/run_test.lean`
/// does) shuts down its root kernel cleanly and never leaks kernel-worker diagnostics into `M.run`.
#[test]
fn run_main_import_root_clean_exit_repeated() {
    let source = r#"import Lean
open Lean

def main : List String → IO UInt32
  | ["exit"] => do
    let env ← mkEmptyEnvironment
    let ctx : Core.Context := { fileName := "<empty>", fileMap := default }
    let _ ← (addDecl (.axiomDecl { name := `leapP, levelParams := [], type := .sort 0, isUnsafe := false })).toIO ctx { env }
    IO.print "All input consumed."
    IO.Process.exit 0
  | _ => do
    let env ← mkEmptyEnvironment
    let ctx : Core.Context := { fileName := "<empty>", fileMap := default }
    let _ ← (addDecl (.axiomDecl { name := `leapP, levelParams := [], type := .sort 0, isUnsafe := false })).toIO ctx { env }
    IO.print "All input consumed."
    return 0
"#;
    let project = fixture(&[("AeneasMeta", source)]);
    let scratch = scratch();
    let dependencies = scratch.join(format!("verif-elab/{}-env", project.1));
    let lean_path = std::fs::read_to_string(dependencies.join("lean-path.txt"))
        .expect("file-build test data; run cargo test through bench/remote/remote-run");
    let meta = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lean-meta/.lake/build/lib/lean");
    let bin = env!("CARGO_BIN_EXE_leap-elab");

    for (i, arg) in (0..12).map(|i| (i, if i % 2 == 0 { "normal" } else { "exit" })) {
        let out = project.0.join(format!("out-{i}"));
        let mut command = Command::new(bin);
        command
            .arg("build")
            .arg(&project.0)
            .arg(scratch.join(format!("deps/{}", project.1)))
            .arg(project.0.join("export"))
            .arg(project.0.join("meta"))
            .arg(project.0.join("parse.jsonl"))
            .arg(&out)
            .arg("AeneasMeta")
            .arg("--run-main")
            .arg(arg)
            .env("LEAP_LEAN_PATH", format!("{}:{}", lean_path.trim(), meta.display()))
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LEAP_BUILD_LANES", "1");
        let output = run_fixture_command(&mut command);
        assert!(
            output.status.success(),
            "iter {i} ({arg}): build failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let run_out = std::fs::read_to_string(out.join("AeneasMeta.run")).expect("AeneasMeta.run");
        let run_exit = std::fs::read_to_string(out.join("AeneasMeta.run-exit")).expect("AeneasMeta.run-exit");
        assert_eq!(run_exit.trim(), "0", "iter {i} ({arg}): exit={run_exit}");
        assert_eq!(run_out, "All input consumed.", "iter {i} ({arg}): output={run_out:?}");
    }
}

/// Non-reducing `whnf` on stuck projections charges stock's light cost rather than a reducing step's, so `isDefEq` on
/// deep `PProdN.proj` chains stays within stock's heartbeat budget.
#[test]
fn non_reducing_whnf_stays_within_stock_heartbeats() {
    check_project(&[("AeneasMeta", include_str!("../fixtures/deep_proj_whnf_heartbeats.lean"))]);
}

/// A build's lanes hand the code they prepared to the zygote, which writes the prepared-code store at the build's end:
/// a lane build with the interpreter alone leaves the store holding code.
#[test]
fn a_lane_build_s_prepared_code_reaches_the_store() {
    let project = fixture(&[
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/uncomputed_constant_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", include_str!("../fixtures/uncomputed_constant_b.lean")),
        ("CompPoly.Multilinear.Unique", include_str!("../fixtures/uncomputed_constant_c.lean")),
        ("CompPoly", include_str!("../fixtures/uncomputed_constant_root.lean")),
    ]);
    let (out, home) = (project.0.join("out"), project.0.join("home"));
    let stderr = run_build(&project, &out, "CompPoly", &[("LEAP_BUILD_LANES", "2".into()), ("LEAP_NATIVE", "off".into()), ("HOME", home.clone())]);
    assert_eq!(statuses(&out, &stderr).len(), 4, "{stderr}");
    let store = home.join(".cache/leap/prepared");
    let bytes: u64 = std::fs::read_dir(&store).unwrap_or_else(|e| panic!("{}: {e}\n{stderr}", store.display()))
        .map(|f| f.unwrap().metadata().unwrap().len()).sum();
    assert!(bytes > 0, "an empty prepared-code store\n{stderr}");
}

/// Imported definition and theorem lazy value roots keep their pointer identity across `Expr.app`, `getAppFn`,
/// `find?`, and `grind`'s alpha-sharing pass.
#[test]
fn lazy_value_roots_preserve_identity_across_app_spine_and_grind() {
    check_project(&[
        ("CompPoly.Bivariate.Bytes", include_str!("../fixtures/lazy_value_identity_producer.lean")),
        ("CompPoly", include_str!("../fixtures/lazy_value_identity_consumer.lean")),
    ]);
}

/// A typeclass loop whose goals nest a type deeper at each step stops at `synthInstance.maxHeartbeats` with Lean's
/// error, its search within a bounded memory: each step's work, keys and restores cost what the step does, not the
/// depth reached.
#[test]
fn a_typeclass_loop_stops_at_its_budget_in_bounded_memory() {
    let module = "CompPoly.Data.Classes.LawfulBEq";
    let project = fixture_on_stock(&[(module, include_str!("../fixtures/typeclass_loop_stops_at_its_budget.lean"))], &[module]);
    let out = project.0.join("out");
    let stderr = run_build(&project, &out, module, &[]);
    let messages = std::fs::read_to_string(out.join(format!("{module}.messages"))).unwrap_or_default();
    assert!(messages.contains("(deterministic) timeout at `typeclass`, maximum number of heartbeats (20000) has been reached"),
        "{messages}\n{stderr}");
    let row = rows(&out).into_iter().find(|r| r["module"] == module).unwrap_or_else(|| panic!("no status row\n{stderr}"));
    let peak = row["memory"]["peakPrivate"].as_u64().unwrap_or_else(|| panic!("no peak memory: {row}"));
    assert!(peak < 1 << 30, "peak private memory {peak} bytes\n{row}");
}

#[test]
fn compiler_types_follow_the_saved_environment() {
    check_project(&[("CompPoly", include_str!("../fixtures/compiler_base_type_restore.lean"))]);
}

#[test]
fn lowering_inlines_a_matcher_lean_code_registers() {
    check_project(&[("CompPoly", include_str!("../fixtures/compiler_lean_matcher.lean"))]);
}

/// A build module's declarations reach the interpreter only of modules whose environment holds them, however many lanes
/// used them before. Module `A` declares `Shared.f`; its importer `L` runs it, so `A`'s IR is in the zygote's read-only
/// pack when it forks the rest, and the importer `I` runs it from there without mapping it itself. `O`, which imports
/// neither, declares a `Shared.f` of its own and runs it and a caller of it, and `N` finds no `Shared.f`; each as
/// stock, whose compile of each module holds only the modules it imports, as no one environment holds `A` and `O`. `L`
/// and `I` run first, so `O`'s process inherits what the zygote took from `I`'s: a zygote that bound `A`'s `Shared.f`
/// by name would run it in `O`. The functions are `noinline`, so their calls go by name.
#[test]
fn a_build_module_s_declarations_reach_only_its_importers() {
    // A lane takes the ready module that heads the most source: `L` and `I` before the others.
    let padded = |source: &str, n: usize| format!("{source}\n/-{}-/\n", " ".repeat(n));
    let (l, i) = (padded(include_str!("../fixtures/build_ir_owner_learner.lean"), 1 << 12), padded(include_str!("../fixtures/build_ir_owner_importer.lean"), 1 << 12));
    let mut files = vec![
        ("CompPoly.Data.Bytes.Bias", include_str!("../fixtures/build_ir_owner_a.lean")),
        ("CompPoly.Data.Classes.LawfulBEq", &l),
        ("CompPoly.Fields.BLS12_377", &i),
        ("CompPoly.Multivariate.Bytes", include_str!("../fixtures/build_ir_owner_own.lean")),
        ("CompPoly.Fields.BN254", include_str!("../fixtures/build_ir_owner_absent.lean")),
    ];
    // The zygote packs IR in a build of 16 modules or more (`is_multi_module_build`): empty ones make up the number.
    let fillers = ["CompPoly.Fields.BLS12_381", "CompPoly.Fields.BabyBear.InterpolateCoset", "CompPoly.Fields.Binary.AdditiveNTT.AdditiveNTT",
        "CompPoly.Fields.Binary.AdditiveNTT.CosetBridge", "CompPoly.Fields.Binary.Aes.Bytes", "CompPoly.Fields.Binary.Aes.Ghash",
        "CompPoly.Fields.Binary.BF64", "CompPoly.Fields.Binary.BF64.Bytes", "CompPoly.Fields.Binary.Tower.Basic", "CompPoly.Fields.Goldilocks",
        "CompPoly.Fields.Mersenne31"];
    files.extend(fillers.iter().map(|&m| (m, "")));
    // The pinned root imports the modules named here: its stand-in imports none.
    files.push(("CompPoly", ""));
    let project = fixture_of_closures(&files);
    let out = project.0.join("out");
    let mut targets = vec!["CompPoly.Fields.BLS12_377", "CompPoly.Multivariate.Bytes", "CompPoly.Fields.BN254"];
    targets.extend(fillers);
    let result = build_targets(&project, &out, &targets, &[("LEAP_PROFILE_BUILD", "1".into())]);
    let stderr = String::from_utf8_lossy(&result.stderr).into_owned();
    assert!(result.status.success(), "fixture build aborted: {stderr}");
    assert_eq!(statuses(&out, &stderr).len(), 16, "{stderr}");
    // `A`'s IR is in the zygote's pack when it forks `I`'s process (packed on a lane's report, or by the zygote's own use
    // of it), and `I` inherits it there: it maps none of it itself.
    let row = rows(&out).into_iter().find(|r| r["module"] == "CompPoly.Fields.BLS12_377").unwrap_or_else(|| panic!("no status row of I\n{stderr}"));
    let mapped = row["memory"]["meta"]["extensions"]["buildIrMapped"].as_array().unwrap_or_else(|| panic!("{row}"));
    assert!(!mapped.iter().any(|m| m == "CompPoly.Data.Bytes.Bias"), "{row}\n{stderr}");
    let messages = |m: &str| std::fs::read_to_string(out.join(format!("{m}.messages"))).unwrap_or_else(|e| panic!("{m}: {e}\n{stderr}"));
    let has = |m: &str, shown: &[&str], not: &[&str]| {
        let text = messages(m);
        for s in shown { assert!(text.contains(s), "{m} shows no {s}: {text}"); }
        for s in not { assert!(!text.contains(s), "{m} shows {s}: {text}"); }
    };
    has("CompPoly.Data.Classes.LawfulBEq", &["3008"], &[]);
    has("CompPoly.Fields.BLS12_377", &["4007", "4008"], &["4011", "4012"]);
    has("CompPoly.Multivariate.Bytes", &["4011", "4012"], &["4007", "4008"]);
    has("CompPoly.Fields.BN254", &["Shared.f"], &["4007", "4011"]);
}

/// The depth at which a non-tail recursion overflows, in the interpreter and in compiled code (`LEAP_JIT`, compiling
/// on the first call): both end as stock does ("Stack overflow detected"), at depths each tier's frames set. Reports
/// the deepest recursion each tier completes, found by bisection, for the JIT's depth account.
#[test]
#[ignore = "a measurement: bisects the overflow depth of each tier"]
fn deep_recursion_overflow_depth_in_each_tier() {
    let source = r#"def deep : Nat → Nat
  | 0 => 0
  | n+1 => deep n + 1

def main (args : List String) : IO UInt32 := do
  IO.print (deep args.head!.toNat!)
  return 0
"#;
    let project = fixture(&[("AeneasMeta", source)]);
    let scratch = scratch();
    let dependencies = scratch.join(format!("verif-elab/{}-env", project.1));
    let lean_path = std::fs::read_to_string(dependencies.join("lean-path.txt")).expect("file-build test data");
    let meta = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lean-meta/.lake/build/lib/lean");
    let completes = |depth: u64, jit: bool| -> bool {
        let out = project.0.join(format!("out-{depth}-{jit}"));
        let mut command = Command::new(env!("CARGO_BIN_EXE_leap-elab"));
        command.arg("build").arg(&project.0).arg(scratch.join(format!("deps/{}", project.1))).arg(project.0.join("export"))
            .arg(project.0.join("meta")).arg(project.0.join("parse.jsonl")).arg(&out).arg("AeneasMeta")
            .arg("--run-main").arg(depth.to_string())
            .env("LEAP_LEAN_PATH", format!("{}:{}", lean_path.trim(), meta.display()))
            .env("LEAP_BUILD_CACHE", run_cache())
            .env("LEAP_BUILD_LANES", "1");
        if jit { command.env("LEAP_JIT", "speed").env("LEAP_JIT_THRESHOLD", "1").env("RUST_BACKTRACE", "1"); }
        let output = run_fixture_command(&mut command);
        let run = std::fs::read_to_string(out.join("AeneasMeta.run")).unwrap_or_default();
        let _ = std::fs::remove_dir_all(&out);
        let ok = output.status.success() && run == depth.to_string();
        if !ok && depth == 1 << 10 {
            let stderr = String::from_utf8_lossy(&output.stderr);
            eprintln!("DEPTH {depth} jit={jit} failed: {:?}\n{run}\n{}", output.status, &stderr[stderr.len().saturating_sub(4000)..]);
        }
        ok
    };
    for jit in [true, false] {
        let (mut lo, mut hi) = (1u64 << 10, 1u64 << 28);
        assert!(completes(lo, jit), "depth {lo} fails (jit {jit})");
        while hi - lo > lo / 64 {
            let mid = lo + (hi - lo) / 2;
            if completes(mid, jit) { lo = mid } else { hi = mid }
        }
        eprintln!("DEPTH jit={jit}: completes {lo}, overflows by {hi}");
    }
}

/// The heartbeats each command charges, interpreted and with every interpreted function compiled on its first call
/// (`LEAP_JIT`), from the same prefix: one module of the pinned project, built alone, twice without compiled code and
/// once with. Reports the commands whose heartbeats differ between the tiers, and between the two interpreted runs.
#[test]
#[ignore = "a measurement: per-command heartbeats in each tier"]
fn heartbeats_per_command_in_each_tier() {
    let module = std::env::var("LEAP_TEST_TIER_MODULE").unwrap_or_else(|_| "CompPoly.Bivariate.Bytes".into());
    let path = scratch().join("projects/CompPoly").join(module.replace('.', "/")).with_extension("lean");
    let source = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let project = fixture_on_stock(&[(module.as_str(), source.as_str())], &[module.as_str()]);
    let beats = |name: &str, vars: &[(&str, PathBuf)]| -> std::collections::BTreeMap<String, u64> {
        let out = project.0.join(name);
        let mut all = vec![("LEAP_PROFILE_BUILD", PathBuf::from("1"))];
        all.extend(vars.iter().cloned());
        let stderr = run_build(&project, &out, &module, &all);
        let (mut begin, mut beats) = (std::collections::BTreeMap::new(), std::collections::BTreeMap::new());
        for line in stderr.lines() {
            let Some(rest) = line.strip_prefix("command profile: ") else { continue };
            let words: Vec<&str> = rest.split_whitespace().collect();
            let Some(h) = words.iter().position(|w| *w == "heartbeats").and_then(|i| words.get(i + 1)?.parse::<u64>().ok()) else { continue };
            match words.get(1) {
                Some(&"begin") => { begin.insert(words[2].to_string(), h); }
                Some(&"end") => if let Some(b) = begin.remove(words[2]) { beats.insert(words[2].to_string(), h - b); },
                _ => {}
            }
        }
        assert!(!beats.is_empty(), "no command profile\n{stderr}");
        beats
    };
    let a = beats("off-a", &[]);
    let b = beats("off-b", &[]);
    let jit = beats("jit", &[("LEAP_JIT", "speed".into()), ("LEAP_JIT_THRESHOLD", "1".into())]);
    let differ = |x: &std::collections::BTreeMap<String, u64>, y: &std::collections::BTreeMap<String, u64>| -> Vec<(String, u64, Option<u64>)> {
        x.iter().filter(|(k, v)| y.get(*k) != Some(v)).map(|(k, v)| (k.clone(), *v, y.get(k).copied())).collect()
    };
    let (repeat, tier) = (differ(&a, &b), differ(&a, &jit));
    eprintln!("TIERS {module}: {} commands; interpreted twice differ in {}; compiled differs in {}", a.len(), repeat.len(), tier.len());
    for d in tier.iter().take(20) { eprintln!("TIERS   {} interpreted {} compiled {:?}", d.0, d.1, d.2); }
}
