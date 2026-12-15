#!/usr/bin/env python3
"""verdict.py OUT: the gate's verdict on the shards' results in OUT (gate.sh's), into OUT/verdict.json and
OUT/verdict.txt, exit status 0 when the gate passes. The gate passes only when nothing in its scope fails: every module
of Lean core (OUT/core: Init and Std, then Lean and Lake) built, compatible with stock and IR-compatible; every module
of each Mathlib shard and project (OUT/NAME/build, OUT/NAME/comparison: the cold `leap build`'s status and the
comparison's with stock) built, compatible and with stock's messages; every test of the Lean test suite stock passes (OUT/tests) passing;
every case of stock .olean reuse (OUT/stock-olean, the checks shard's) passing; a language-server session surviving an edit (OUT/lsp, the same shard's). A shard whose results are missing or cover less than its plan fails the gate too. The only exceptions are the recorded
deviations: bench/lean-tests/deviations.tsv for the Lean tests, bench/file-build/ir-deviations.tsv for Lean core's IR, and
bench/leap-build/message-deviations.tsv for the projects' messages (applied by compare-messages.py, whose rows this reads).
A failing verdict ends with the commands that run exactly its failing items again in a built checkout (rerun.sh).
verdict.py --rerun OUT PART [ITEM...]: the same judgement of rerun.sh's results in OUT, for PART alone; exit status 0
when they pass."""
import json, os, shlex, statistics, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
sys.path.insert(0, str(REPO / 'bench/lean-tests'))


def rows(path):
    return [json.loads(line) for line in path.read_text().splitlines()] if path.is_file() else None


def first_line(text):
    return (text or '').strip().splitlines()[0][:240] if (text or '').strip() else ''


def core(out, failures, parts=('core', 'lean')):
    """Lean core: each part's statuses (shard-core-tests.sh's OUT/core/PART/status.jsonl) against its plan; an IR
    difference of a recorded IR deviation (bench/file-build/ir-deviations.tsv) is not a failure."""
    ir_deviations = dict(line.split('\t', 1) for line in (REPO / 'bench/file-build/ir-deviations.tsv').read_text().splitlines())
    for part in parts:
        d = out / 'core' / part
        status = rows(d / 'status.jsonl')
        summary = json.loads((d / 'summary.json').read_text()) if (d / 'summary.json').is_file() else {}
        if status is None or not summary.get('complete'):
            failures.append(('core', part, 'did not complete: ' + ('no statuses' if status is None else
                             f"{summary.get('recorded')}/{summary.get('expected')} modules recorded")))
            continue
        for r in status:
            if r.get('status') != 'built':
                failures.append(('core', r['module'], f"{r.get('status')}: {first_line(r.get('reason'))}"))
            elif r.get('compatible') is not True:
                failures.append(('core', r['module'], 'incompatible: ' + first_line(r.get('firstDifference'))))
            elif r.get('irCompatible') is False and r['module'] not in ir_deviations:
                failures.append(('core', r['module'], 'IR differs: ' + first_line(str(r.get('irDifference')))))
            if r.get('runtimeSwallowed'):
                failures.append(('core', r['module'], f"{r['runtimeSwallowed']} runtime exception(s) swallowed (runtimeSwallowed)"))


def cold(out, name, failures):
    """A cold `leap build` shard (Mathlib's or a project's): its build's audit (OUT/NAME/build/summary.json, its counts
    and coverage), its executables' checks against stock's outputs (OUT/NAME/build/exe-checks.jsonl), and its
    comparison with stock (OUT/NAME/comparison/status.jsonl, and messages.jsonl: each module's
    errors, warnings and infos)."""
    d = out / name
    summary = json.loads((d / 'build/summary.json').read_text()) if (d / 'build/summary.json').is_file() else None
    if summary is None:
        failures.append((name, '', 'no build summary'))
        return
    coverage = summary.get('coverage', {})
    if coverage.get('recorded') != coverage.get('planned') or coverage.get('missing_rows'):
        failures.append((name, '', f"{coverage.get('recorded')}/{coverage.get('planned')} modules recorded"))
    if summary.get('cached'):
        failures.append((name, '', f"{summary['cached']} modules came from a cache"))
    for root in summary.get('roots', []):
        failures.append((name, root['module'], f"failed ({root.get('stage')}), blocking {root.get('blocks')}: {first_line(root.get('reason'))}"))
    for r in rows(d / 'build/status.jsonl') or []:
        if r.get('runtimeSwallowed', 0) > 0:
            failures.append((name, r['module'], f"{r['runtimeSwallowed']} runtime exception(s) swallowed (runtimeSwallowed)"))
    for r in rows(d / 'build/exe-checks.jsonl') or []:
        if not r['same']:
            failures.append((name, f"{r['exe']} {r['input']}", f"leap exe printed {r['actual']!r}, stock {r['expected']!r}"))
    compared = rows(d / 'comparison/status.jsonl')
    if compared is None:
        failures.append((name, '', 'no comparison with stock'))
        return
    for r in compared:
        if r.get('compatible') is not True:
            failures.append((name, r['module'], 'incompatible: ' + first_line(r.get('firstDifference'))))
    messages = rows(d / 'comparison/messages.jsonl')
    if messages is None:
        failures.append((name, '', 'no comparison of messages with stock'))
        return
    for r in messages:
        if r.get('messagesCompatible') is not True:
            failures.append((name, r['module'], 'messages differ: ' + first_line(str(r.get('firstMessageDifference')))))


STOCK_OLEAN_CASES = ['convert', 'edit', 'no-olean', 'mix-taken', 'mix-run', 'mix-redarg', 'mix-io', 'mix-closure', 'mix-module', 'mix-specialised', 'mix-chain', 'mix-hygienic', 'mix-hygienic-extern', 'mix-aux-other', 'mix-undefined', 'mix-again', 'dep-set', 'overwritten', 'truncated', 'foreign', 'fault-read', 'fault-decode', 'fault-records',
                     'fault-install', 'mathlib', 'lsp-never', 'lsp-always', 'path-olean', 'path-source', 'path-symlink',
                     'native-olean-only', 'lsp-native-never-always', 'concurrent-plans', 'lean-dash-d', 'lake-lean-args',
                     'lake-config-coexistence', 'dep-warning-replay']


def stock_olean(out, failures):
    """The cases of stock .olean reuse (bench/gate/stock-olean.sh's OUT/stock-olean/results.jsonl): each present and
    passing."""
    results = {r['case']: r for r in rows(out / 'stock-olean/results.jsonl') or []}
    for case in STOCK_OLEAN_CASES:
        r = results.get(case)
        if r is None:
            failures.append(('stock-olean', case, 'no result (see stock-olean.log)'))
        elif not r['pass']:
            failures.append(('stock-olean', case, first_line(r.get('detail'))))


def checkpoints(out, failures):
    """The elaborator's checkpoints test binary (bench/gate/checkpoints.sh's OUT/checkpoints/result.json):
    must build and run to completion without crashing."""
    path = out / 'checkpoints/result.json'
    if not path.is_file():
        failures.append(('checkpoints', '', 'no result (see checkpoints.log)'))
        return
    r = json.loads(path.read_text())
    if not r.get('completed') or r.get('passed', 0) == 0:
        failures.append(('checkpoints', '', first_line(r.get('detail')) or 'did not complete'))


def unit(out, failures):
    """The unit tests (unit-tests.sh's OUT/unit/result.jsonl): each crate's cargo ran test binaries and failed only
    through failing tests, every test binary reached libtest's summary, and every test in it passed."""
    path = out / 'unit/result.jsonl'
    rows = [json.loads(l) for l in path.read_text().splitlines()] if path.is_file() else []
    crates = [r for r in rows if 'exit' in r]
    if not crates:
        failures.append(('unit', '', 'no crate ran (see unit/)'))
    for c in crates:
        name = c['crate'].rsplit('/', 1)[-1]
        failing = any(r['failedTests'] or not r['completed'] for r in rows if r.get('crate') == c['crate'] and 'binary' in r)
        if c['binaries'] == 0:
            failures.append(('unit', c['crate'], f"ran no test binary, cargo exited {c['exit']} (see unit/unit-{name}.log)"))
        elif c['exit'] != 0 and not failing:
            failures.append(('unit', c['crate'], f"cargo exited {c['exit']} with no failing test (see unit/unit-{name}.log)"))
    for r in rows:
        if 'binary' not in r:
            continue
        log = f"unit/unit-{r['crate'].rsplit('/', 1)[-1]}.log"
        if not r['completed']:
            failures.append(('unit', r['binary'], f"exited after {r['passed']} passing tests without its test summary: "
                             f"{first_line(r['detail']) or 'no exit status'} (see {log})"))
        for t in r['failedTests']:
            failures.append(('unit', t, f"failed in {r['binary']} (see {log})"))


def ignored(out, failures):
    """The elaborator's ignored tests (rerun.sh's OUT/ignored/ignored.jsonl, bench/ignored-tests.sh's): some ran, and each passed."""
    path = out / 'ignored/ignored.jsonl'
    rows = [json.loads(l) for l in path.read_text().splitlines()] if path.is_file() else []
    if not rows:
        failures.append(('ignored', '', 'no tests ran (see ignored.log and ignored/ignored-build.log)'))
    for r in rows:
        if not r['pass']:
            failures.append(('ignored', r['test'], 'failed (see ignored/ignored/' + r['test'] + '.log)'))


def projects(out, failures, items=None):
    """The projects' guard modules (shard-projects.sh's OUT/files/P, as guard-results.py judges a guard run): each one
    built, and it and each project module of its import closure compatible with stock on own imports."""
    sys.path.insert(0, str(REPO / 'bench'))
    from performance import files, own
    built = files(out)
    want = set(items) if items else None
    listed = {}
    for line in (REPO / 'bench/file-build/guards.txt').read_text().splitlines():
        if line.strip() and not line.startswith('#'):
            project, module = line.split()
            listed[module] = project
            if (want is None or module in want) and module not in built.get(project, {}):
                failures.append(('projects', module, 'not built'))
    if want is not None:
        all_built = {m for rows in built.values() for m in rows}
        for module in sorted(want - set(listed)):
            if module not in all_built:
                failures.append(('projects', module, 'not built'))
    for project, rows in built.items():
        for module, row in sorted(rows.items()):
            if not own(row):
                reason = 'on stand-ins' if row.get('onStandIns') else (row.get('reason') or row.get('firstDifference') or row.get('status'))
                failures.append(('projects', module, first_line(str(reason))))


def lsp(out, failures):
    """The language-server session (bench/lsp/session.py's OUT/lsp/lsp.json): present and passing."""
    path = out / 'lsp/lsp.json'
    if not path.is_file():
        failures.append(('lsp', 'session', 'no result (see lsp.log)'))
        return
    r = json.loads(path.read_text())
    if not r.get('pass'):
        failures.append(('lsp', 'session', first_line(r.get('detail'))))


def tests(out, failures):
    """The CI's Lean tests (tests.txt): each one's row (run.py's OUT/tests/ours-K.jsonl), all of them present."""
    import run
    deviations = dict(line.split('\t', 1) for line in (REPO / 'bench/lean-tests/deviations.tsv').read_text().splitlines())
    # The tests the run was asked to run: the nightly's (OUT/tests.txt), or the CI's selection.
    files = ((out / 'tests.txt') if (out / 'tests.txt').is_file() else HERE / 'tests.txt').read_text().split()
    targets = {run.target_rel(t) for k in (0, 1) for t in run.shard_targets(run.PREP, k, 2, files)}
    if len(targets) != len(set(files)):
        failures.append(('tests', '', f"{len(set(files)) - len(targets)} of the {len(set(files))} listed tests are no test stock passes"))
    for k in (0, 1):
        ours = rows(out / 'tests' / f'ours-{k}.jsonl')
        expected = len(run.shard_targets(run.PREP, k, 2, files))
        if ours is None or len(ours) != expected:
            failures.append(('tests', f'shard {k}', f"{0 if ours is None else len(ours)}/{expected} tests recorded"))
            continue
        for r in ours:
            test = run.test_rel(r['dir'], r['name'])
            if not r['pass'] and test not in deviations:
                failures.append(('tests', test, f"{r.get('status')}: {first_line(r.get('reason'))}"))


# Shards that measure rather than check (nightly.sh's): the memory milestone's leap builds and G3's one-lane build. A shard
# of them that exits nonzero is named, not failed; the milestone's measurements are judged (milestone).
MEASUREMENTS = {'memory-milestone', 'memory-milestone-user', 'heartbeat-lanes'}
# The memory milestone's shards (bench/memory-milestone/run.sh leap, OUT/NAME/result.json), each measure's name and the
# increase over the previous night's that fails the nightly, in percent: the peak's anonymous memory and the process
# tree's Pss at it by 5%, the cold build's wall time by 10%, in units of the VM's speed at the time (run.sh's
# calibrationSeconds, their mean): a slower VM or a busier host is not a slower build. A wall time is judged only
# against a night that has a calibration too, and every measure only against a night on the same Mathlib pin, Lean
# version and running kernel release (a cutover's or kernel upgrade's first night has none). Above all, the peak's
# anonymous memory and the Pss at it are at most stock's for the same pin, Lean version, shape and running kernel
# release (the median of stock's matched runs, memory-milestone/stock/PIN-LEAN[-user]); cached stock runs with a
# different or unknown kernel are excluded, and fewer than MIN_STOCK_SAMPLES matched samples mark the check incomplete,
# never pass.
MILESTONE = ('memory-milestone', 'memory-milestone-user')
MILESTONE_MEMORY = ('peakCgroup', 'peakPss')
MILESTONE_LIMITS = {'peakCgroup': ('anon', 5), 'peakPss': ('pss', 5), 'wallSeconds': ('wall', 10)}
MIN_STOCK_SAMPLES = 1


def kernel_release(result):
    """The running VM kernel release recorded in RESULT (machine.kernel), or None when unknown."""
    k = (result.get('machine') or {}).get('kernel')
    return k.strip() if isinstance(k, str) and k.strip() else None


def milestone_regressions(before, after):
    """{measure name: description} of AFTER's milestone measures (result.json's) over BEFORE's by more than their
    limits (MILESTONE_LIMITS)."""
    found = {}
    for key, (label, percent) in MILESTONE_LIMITS.items():
        a, b = before.get(key), after.get(key)
        if not (a and b):
            continue
        if key == 'wallSeconds':
            ca, cb = (sum(r['calibrationSeconds']) / 2 if r.get('calibrationSeconds') else None for r in (before, after))
            if not (ca and cb):
                continue
            if 100 * (b / cb - a / ca) > percent * (a / ca):
                found[label] = (f'{label} {a} s -> {b} s, at the VM\'s speed (calibration {ca:.2f} s -> {cb:.2f} s, steal '
                                f'{after.get("stealPercent")}%) +{100 * (b / cb - a / ca) / (a / ca):.0f}%, over its {percent}%')
        elif 100 * (b - a) > percent * a:
            found[label] = f'{label} {a / 2**30:.2f} GiB -> {b / 2**30:.2f} GiB (+{100 * (b - a) / a:.0f}%, over its {percent}%)'
    return found


def lean_version(revision):
    """The Lean version leap's REVISION targets (elab/lean-meta/lean-toolchain)."""
    toolchain = subprocess.run(['git', '-C', str(Path(__file__).resolve().parents[2]), 'show', f'{revision}:elab/lean-meta/lean-toolchain'],
                               capture_output=True, text=True).stdout.strip()
    return toolchain.removeprefix('leanprover/lean4:v')


def previous_milestone(out, name, result, lean_of=lean_version):
    """(directory, result) of the newest nightly before OUT (beside it, by name) whose milestone shard NAME passed on
    RESULT's Mathlib pin, Lean version and running kernel release (None when RESULT's kernel is unknown or unmatched)."""
    kernel = kernel_release(result)
    if kernel is None:
        return None
    lean = lean_of(result['revision'])
    for d in sorted((d for d in out.parent.iterdir() if d.is_dir() and d.name < out.name), reverse=True):
        r = json.loads((d / name / 'result.json').read_text()) if (d / name / 'result.json').is_file() else None
        if (r and r.get('exit') == 0 and r.get('mathlib') == result['mathlib']
                and lean_of(r['revision']) == lean and kernel_release(r) == kernel):
            return d, r
    return None


def stock_lean_version(result):
    """The Lean version of a stock result.json (revision like 'leanprover/lean4:v4.36.0')."""
    rev = result.get('revision')
    return rev.strip().removeprefix('leanprover/lean4:v') if isinstance(rev, str) and rev.strip() else None


def stock_milestone(result, stock_root=None, lean_of=lean_version):
    """Stock's matched runs for RESULT's exact Mathlib pin, Lean version, shape and running kernel release. Cached
    stock runs with a different pin, Lean version, shape, or a different or unknown kernel are excluded."""
    shape = result.get('shape', 'root')
    pin = result.get('mathlib') or ''
    lean = lean_of(result['revision']) if result.get('revision') else ''
    suffix = '' if shape == 'root' else f'-{shape}'
    root = (Path(stock_root) if stock_root is not None
            else Path(os.environ['LEAP_MILESTONE_STOCK_ROOT']) if os.environ.get('LEAP_MILESTONE_STOCK_ROOT')
            else Path.home() / 'code/leap-scratch/memory-milestone/stock')
    d = root / f'{pin[:12]}-{lean}{suffix}' if pin and lean else None
    ok_runs = [r for p in (sorted(d.glob('*/result.json')) if d is not None else [])
               if (r := json.loads(p.read_text())).get('exit') == 0]
    kernel = kernel_release(result)
    matched = [r for r in ok_runs
               if kernel is not None
               and r.get('mathlib') == pin
               and stock_lean_version(r) == lean
               and r.get('shape', 'root') == shape
               and kernel_release(r) == kernel]
    excluded = len(ok_runs) - len(matched)
    metrics = {}
    for k in MILESTONE_MEMORY:
        vals = [r[k] for r in matched if r.get(k)]
        if vals:
            metrics[k] = {'median': statistics.median(vals), 'runs': len(vals)}
    return {'kernel': kernel, 'matched': len(matched), 'excluded': excluded, 'metrics': metrics}


def milestone(out, name, failures, stock_root=None, lean_of=lean_version):
    """Judge memory milestone shard NAME and return its structured summary (stock + previous comparable Leap for both
    memory metrics), or None when NAME has no passing result.json."""
    path = out / name / 'result.json'
    result = json.loads(path.read_text()) if path.is_file() else None
    if not result or result.get('exit') != 0:
        return None
    kernel = kernel_release(result)
    stock = stock_milestone(result, stock_root=stock_root, lean_of=lean_of)
    previous = previous_milestone(out, name, result, lean_of=lean_of)
    regs = milestone_regressions(previous[1], result) if previous else {}
    report = {
        'shard': name,
        'shape': result.get('shape', 'root' if name == 'memory-milestone' else 'user'),
        'revision': result.get('revision', ''),
        'mathlib': result.get('mathlib', ''),
        'kernel': kernel,
        'stockMatched': stock['matched'],
        'stockExcluded': stock['excluded'],
        'previousRun': previous[0].name if previous else None,
        'metrics': {},
    }
    for key in MILESTONE_MEMORY:
        label = MILESTONE_LIMITS[key][0]
        val = result.get(key)
        sm = stock['metrics'].get(key)
        if kernel is None:
            stock_info = {'status': 'incomplete', 'runs': 0, 'excluded': stock['excluded'],
                          'reason': 'unknown kernel release'}
            failures.append((name, f'{label} stock baseline incomplete',
                             f'incomplete: measurement has unknown kernel release (excluded {stock["excluded"]} cached stock sample(s))'))
        elif not sm or sm['runs'] < MIN_STOCK_SAMPLES:
            runs = sm['runs'] if sm else 0
            stock_info = {'status': 'incomplete', 'runs': runs, 'excluded': stock['excluded'],
                          'reason': f'{runs} matched stock sample(s) for kernel {kernel} (need >= {MIN_STOCK_SAMPLES})'}
            failures.append((name, f'{label} stock baseline incomplete',
                             f'incomplete: {runs} matched stock sample(s) for kernel {kernel} '
                             f'(need >= {MIN_STOCK_SAMPLES}; excluded {stock["excluded"]} with different or unknown kernel)'))
        else:
            median = sm['median']
            over = bool(val and val > median)
            stock_info = {
                'status': 'fail' if over else 'pass',
                'medianBytes': median,
                'runs': sm['runs'],
                'excluded': stock['excluded'],
                'ratio': round(val / median, 4) if val else None,
                'deltaBytes': (val - median) if val else None,
                'deltaPct': round(100 * (val - median) / median, 2) if val else None,
            }
            if over:
                failures.append((name, f'{label} over stock', f'{label} {val / 2**30:.2f} GiB, over stock\'s '
                                 f'{median / 2**30:.2f} GiB (median of {sm["runs"]} runs on the same pin, Lean version and kernel {kernel})'))
        if previous and previous[1].get(key) and val:
            prev_val = previous[1][key]
            delta_b = val - prev_val
            prev_info = {
                'status': 'comparable',
                'run': previous[0].name,
                'revision': previous[1].get('revision', ''),
                'bytes': prev_val,
                'deltaBytes': delta_b,
                'deltaPct': round(100 * delta_b / prev_val, 2),
                'regression': label in regs,
            }
        else:
            why = 'unknown kernel release' if kernel is None else f'no earlier passing run on same pin, Lean version and kernel {kernel}'
            prev_info = {'status': 'unavailable', 'reason': why}
        report['metrics'][label] = {'bytes': val, 'stock': stock_info, 'previousLeap': prev_info}
    if previous:
        for label, text in regs.items():
            failures.append((name, label, f'{text} against {previous[0].name}'))
    return report


def format_milestone_summary(reports):
    """Human-readable lines for each milestone shard: both memory metrics vs matched stock and vs previous comparable Leap."""
    lines = []
    for name in MILESTONE:
        rep = reports.get(name)
        if not rep:
            continue
        k = rep['kernel'] or 'unknown'
        lines.append(f'milestone {name} ({rep["shape"]}, kernel {k}):')
        for label in ('anon', 'pss'):
            m = rep['metrics'].get(label, {})
            val = m.get('bytes')
            cur = f'{val / 2**30:.2f} GiB' if val else 'missing'
            st = m.get('stock', {})
            if st.get('status') == 'incomplete':
                st_str = f'stock INCOMPLETE ({st.get("reason", "insufficient matched samples")}, excl={st.get("excluded", 0)})'
            else:
                st_str = (f'stock {st["medianBytes"] / 2**30:.2f} GiB ({st["ratio"]:.2f}x, n={st["runs"]}, '
                          f'excl={st["excluded"]}, {st["status"].upper()})')
            pv = m.get('previousLeap', {})
            if pv.get('status') == 'comparable':
                pv_str = (f'prev {pv["run"]}: {pv["bytes"] / 2**30:.2f} -> {val / 2**30:.2f} GiB '
                          f'({pv["deltaBytes"] / 2**20:+.1f} MiB, {pv["deltaPct"]:+.1f}%)')
            else:
                pv_str = f'prev comparable Leap: unavailable ({pv.get("reason", "unmatched")})'
            lines.append(f'  {label:4s} {cur} | {st_str} | {pv_str}')
    return lines


# The parts rerun.sh runs again item by item, and the items of a failure that name none of them (a whole part's).
ITEMIZED = ('core', 'tests', 'ignored', 'projects')
WHOLE = {'', 'core', 'lean', 'session'}


def reruns(failures):
    """The commands that run the failures' items again (rerun.sh PART [ITEM...]), a part's items, or the whole
    part when a failure of it names no item (a shard that did not complete); none for the gate's own failures."""
    parts = {}
    for part, item, _ in failures:
        if part == 'gate':
            continue
        whole = item in WHOLE or item.startswith('shard ') or ' ' in item or not (part in ITEMIZED or part.startswith('mathlib'))
        parts.setdefault(part, set())
        parts[part] = None if whole or parts[part] is None else parts[part] | {item}
    return [' '.join(['bench/gate/rerun.sh', part] + [shlex.quote(i) for i in sorted(items or [])])
            for part, items in parts.items()]


def rerun(out, part, items):
    """rerun.sh's results for PART (its ITEMs, or the whole part) judged as the gate judges them."""
    failures = []
    if part.startswith('mathlib'):
        cold(out, part, failures)
    elif part == 'core':
        core(out, failures, [p for p in ('core', 'lean') if (out / 'core' / p).is_dir()])
    elif part == 'core-tests':
        core(out, failures)
        tests(out, failures)
        unit(out, failures)
    elif part == 'checks':
        for check in (stock_olean, checkpoints, lsp):
            check(out, failures)
    elif part == 'projects':
        projects(out, failures, items)
    else:
        {'tests': tests, 'unit': unit, 'ignored': ignored, 'stock-olean': stock_olean, 'checkpoints': checkpoints, 'lsp': lsp}[part](out, failures)
    print('\n'.join([f"rerun {'PASSES' if not failures else 'FAILS'}: {part} {' '.join(items)}"] +
                     [f'  {p} {i}: {f}' for p, i, f in failures]))
    sys.exit(0 if not failures else 1)


# A shard's phases that fail through the runner (stateless-run.sh's meta-NAME.json phase), not through the candidate:
# its VM, the checkout's sync, the data pull, the native link, a connection dropped under the command, the copy-back.
RUNNER_PHASES = {'vm', 'sync', 'data', 'native', 'command-connection', 'copy-back'}
# The verdict's parts each shard's results make: a shard that failed through the runner takes its parts' failures along.
SHARD_PARTS = {'core-tests': {'core', 'tests', 'unit'}, 'checks': {'stock-olean', 'checkpoints', 'lsp'}}


def runner_shards(out, shards):
    """{shard name: phase} of the shards that failed in a runner phase."""
    failed = {}
    for name, status, *_ in shards:
        meta = out / f'meta-{name}.json'
        phase = json.loads(meta.read_text()).get('phase') if meta.is_file() else None
        if status != '0' and phase in RUNNER_PHASES:
            failed[name] = phase
    return failed


def main():
    if sys.argv[1] == '--rerun':
        rerun(Path(sys.argv[2]), sys.argv[3], sys.argv[4:])
    out = Path(sys.argv[1])
    failures = []
    # The shards the run started (gate.sh's or nightly.sh's OUT/shards.txt: name, exit status, seconds, cold or warm), each judged
    # whatever it left: one that ended with no results, or not at all, fails.
    shards = [line.split() for line in (out / 'shards.txt').read_text().splitlines()] if (out / 'shards.txt').is_file() else []
    if not shards:
        failures.append(('gate', '', 'no shard ended (shards.txt)'))
    # Each shard the run planned (OUT/planned.txt) has exactly one row: a wrapper that died wrote none.
    planned = (out / 'planned.txt').read_text().split() if (out / 'planned.txt').is_file() else None
    if planned is None:
        failures.append(('gate', '', 'no shard plan (planned.txt)'))
    else:
        for name in planned:
            n = sum(row[0] == name for row in shards)
            if n != 1:
                failures.append((name, '', f'{n} result rows in shards.txt for a planned shard'))
    # The measurement shards (the memory milestone's builds, the heartbeat report's one-lane build) are reported, not
    # judged: one that did not finish is named in the verdict without failing it.
    measured = [(name, status) for name, status, *_ in shards if name in MEASUREMENTS and status != '0']
    runner = runner_shards(out, shards)
    milestone_reports = {}
    for name, status, *_ in shards:
        if status != '0' and name not in MEASUREMENTS:
            why = f' in its {runner[name]} step, through the runner' if name in runner else ''
            failures.append((name, '', f'the shard exited {status}{why} (see {name}.log)'))
        if name.startswith('mathlib'):
            cold(out, name, failures)
        if name in MILESTONE:
            rep = milestone(out, name, failures)
            if rep is not None:
                milestone_reports[name] = rep
    core(out, failures)
    tests(out, failures)
    if any(name == 'core-tests' for name, *_ in shards):
        unit(out, failures)
    if any(name == 'projects' for name, *_ in shards):
        projects(out, failures)
    if any(name == 'ignored' for name, *_ in shards):
        ignored(out, failures)
    if any(name == 'checks' for name, *_ in shards):
        stock_olean(out, failures)
        checkpoints(out, failures)
        lsp(out, failures)
    runner_parts = set(runner) | {p for n in runner for p in SHARD_PARTS.get(n, ())}
    kind = lambda part, item='': 'runner' if part in runner_parts or part == 'gate' or item.endswith('incomplete') else 'candidate'
    verdict = {'pass': not failures, 'revision': (out / 'revision').read_text().strip(),
               'failures': [{'part': p, 'item': i, 'first': f, 'class': kind(p, i)} for p, i, f in failures]}
    if milestone_reports:
        verdict['milestone'] = milestone_reports
    (out / 'verdict.json').write_text(json.dumps(verdict, indent=1) + '\n')
    through = sum(kind(p, i) == 'runner' for p, i, *_ in failures)
    only_incomplete = bool(failures) and all(i.endswith('incomplete') for _, i, _ in failures)
    state = 'PASSES' if not failures else ('INCOMPLETE' if only_incomplete else 'FAILS')
    lines = [f"gate {state} at {verdict['revision'][:12]}: {len(failures)} failures"
             + (f', {through} of them through the runner (not the candidate; infra is told)' if through else '')]
    lines += [f"  {'runner: ' if kind(p, i) == 'runner' else ''}{p} {i}: {f}" for p, i, f in failures]
    lines += format_milestone_summary(milestone_reports)
    lines += [f'measurement {name} exited {status} (see {name}.log); not part of the verdict' for name, status in measured]
    commands = reruns(failures)
    if commands:
        lines += ['To run the failing items again in a built checkout (on your VM or with REMOTE_TYPE=xlarge remote-run COMMAND):']
        lines += [f'  {c}' for c in commands]
    (out / 'verdict.txt').write_text('\n'.join(lines) + '\n')
    print('\n'.join(lines[:60]))
    # 0: passes; 1: the candidate fails; 3: only the runner failed.
    sys.exit(0 if not failures else 1 if through < len(failures) else 3)


if __name__ == '__main__':
    main()
