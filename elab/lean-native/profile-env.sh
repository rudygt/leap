#!/bin/bash
# profile-env.sh PROJECT MODULE...: add to hot.txt the native functions that run in PROJECT's verification lines and in
# file builds of MODULE... (with PROJECT mathlib, in the term-elab corpus), with LEAP_NATIVE=profile (each function of
# the environment's library marks that it ran). The default library places the functions hot.txt names together, so
# that a run's code fills few pages. Run it on a VM (bench/remote/remote-run), which copies hot.txt back.
set -euo pipefail
P=$1; shift
tree=$(cd "$(dirname "$0")/../.." && pwd)
S=$HOME/code/leap-scratch
work=$HOME/.cache/leap/profile-$P
mkdir -p "$work"
case $P in
  mathlib) paths=$S/pgo/mathlib-lean-path.txt imports=$S/term-elab/mathlib-modules/modules.txt;;
  *) paths=$S/verif-elab/$P-env/lean-path.txt imports=$S/verif-elab/$P/imports.txt;;
esac
export LEAP_LEAN_PATH=$(cat "$paths"):$tree/elab/lean-meta/.lake/build/lib/lean
export PATH="$(cd "$tree/elab/lean-meta" && elan which lean | xargs dirname):$PATH"
export LEAP_NATIVE=profile LEAP_NATIVE_HOT_OUT=$tree/elab/lean-native/hot.txt
bin=$tree/elab/target/release/leap-elab
rm -rf "$work/run" "$work/build"
if [ "$P" = mathlib ]; then
  # As the validation runs the term-elab corpus.
  LEAP_LEAN_IMPORTS=$imports KERNEL_THREADS=8 "$bin" run "$S/snap/mathlib" "$S/term-elab/run2/corpus.jsonl" "$S/term-elab/mathlib-binders.ndjson" "$work/run" \
    -DmaxSynthPendingDepth=3 -DautoImplicit=false --module-env > "$work/run.log" 2>&1
else
  python3 -c "
import json, sys
for l in open('$S/verif-elab/corpus.jsonl'):
    if json.loads(l)['project'] == '$P': sys.stdout.write(l)" > "$work/lines.jsonl"
  LEAP_LEAN_IMPORTS=$imports "$bin" run "$S/snap/$P" "$work/lines.jsonl" "$S/verif-elab/$P-env/export.ndjson" "$work/run" --module-env > "$work/run.log" 2>&1
fi
case $P in aeneas) src=$S/aeneas-lib/backends/lean;; comppoly) src=$S/projects/CompPoly;; compstark) src=$S/projects/CompStark;; esac
if [ $# -gt 0 ]; then
  "$bin" build "$src" "$S/deps/$P" "$S/verif-elab/$P-env/modules" "$S/verif-elab/$P-env/meta" "$S/parse/stock/$P/export.jsonl" "$work/build" "$@" > "$work/build.log" 2>&1
fi
echo "$(wc -l < "$LEAP_NATIVE_HOT_OUT") functions ran"
