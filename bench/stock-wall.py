#!/usr/bin/env python3
"""stock-wall.py P OUT.json [COLD]: stock's wall time for a build of project P's own modules on this machine's CPUs 0-7 (the
8-core build validation measures ours on, validate-part.sh's files-P): a `lake build` of the modules ours builds (the
baseline's, baseline-run/out/P/files.txt; no executable is linked) of the pinned project against its built
dependencies, from a fresh copy, timed from after the page cache drop as file_build times ours (bench/window.py's build window): COLD times (three
by default) from a dropped page cache (cold, their median `wall`) and once more from the page cache the last left
(warm), into OUT.json (each run's wall seconds and window, with the CPU, cpu-id.sh's). P is one of the projects validation builds (aeneas, comppoly,
compstark) or the verification suite's other two (strata, veil).
Stock's time changes only with its inputs (the toolchain and the project's manifest), so validation measures it once
per CPU (cpu-id.sh: VMs of one type run on different chips, up to 2x apart in speed) and VM type (validate.sh's stock baseline)."""
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile

scratch = Path(os.environ.get('SCRATCH', Path.home() / 'code/leap-scratch'))
projects = {'comppoly': scratch / 'projects/CompPoly', 'compstark': scratch / 'projects/CompStark',
            'aeneas': scratch / 'aeneas-lib/backends/lean',
            # Strata's and Veil's packages are built in this VM's stock copies (stock-deps.sh), not in the shared data.
            'strata': Path.home() / 'stock-builds/strata', 'veil': Path.home() / 'stock-builds/veil'}
p, out = sys.argv[1], Path(sys.argv[2])
runs = int(sys.argv[3]) if len(sys.argv) > 3 else 3
project = projects[p]
modules = [f'+{f.removesuffix(".lean").replace("/", ".")}' for f in (scratch / f'baseline-run/out/{p}/files.txt').read_text().split()]
env = {k: v for k, v in os.environ.items() if k not in ('LEAN_PATH', 'LEAN_NUM_THREADS')}
env.update(LAKE_ARTIFACT_CACHE='false', LAKE_RESTORE_ARTIFACTS='false', LAKE_NO_CACHE='true')
def build(cold):
    """One build of P's own modules from a fresh copy; the page cache dropped first when COLD."""
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run(['rsync', '-a', '--exclude=/.git', '--exclude=/.lake', f'{project}/', f'{tmp}/'], check=True)
        os.mkdir(f'{tmp}/.lake')
        os.symlink(project / '.lake/packages', f'{tmp}/.lake/packages')
        if cold:
            subprocess.run(['bash', '-c', 'sync && echo 3 | sudo -n tee /proc/sys/vm/drop_caches > /dev/null'], check=True)
        window = Path(tmp) / 'window.json'
        subprocess.run(['python3', '-B', str(Path(__file__).parent / 'window.py'), str(window),
                        'taskset', '-c', '0-7', str(Path.home() / '.elan/bin/lake'), '--old', '--no-cache', 'build', *modules],
                       cwd=tmp, env=env, check=True)
        return json.loads(window.read_text())


windows = []
for n in range(runs):
    windows.append(build(True))
    print(f'stock {p} cold run {n}: {windows[-1]["wallSeconds"]:.1f} s', flush=True)
warm = build(False)
print(f'stock {p} warm run: {warm["wallSeconds"]:.1f} s', flush=True)
cpu = subprocess.run([Path(__file__).parent / 'cpu-id.sh'], capture_output=True, text=True, check=True).stdout.strip()
walls = [w['wallSeconds'] for w in windows]
out.write_text(json.dumps({'project': p, 'cpu': cpu, 'walls': walls, 'wall': statistics.median(walls), 'warm': warm['wallSeconds'],
                           'windows': windows, 'warmWindow': warm}) + '\n')
