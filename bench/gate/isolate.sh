#!/usr/bin/env bash
# bench/gate/isolate.sh BATCH: for the merge queue's owner, which candidate of the failed batch BATCH failed which tests.
# Each candidate (BATCH's candidates file) runs the batch's failing items again on its own (its commit, in a checkout of
# its own under ~/code/leap-wt, on a gate VM: verdict.py's rerun commands, bench/gate/rerun.sh), all at once; each
# rerun's log and status go to BATCH's isolate/, and a table of the results, a line per candidate and part, to standard
# output. bench/gate/decide.sh then records the decision the batch waits for.
set -uo pipefail
batch=$1
repo=$HOME/code/leap
bdir=$HOME/code/leap-scratch/remote/gate-queue/batches/$batch
[ -s "$bdir/candidates" ] && [ -s "$bdir/run/verdict.json" ] || { echo "isolate: no failed run in $bdir" >&2; exit 2; }
mapfile -t commands < <(cd "$repo/bench/gate" && python3 -B -c '
import json, sys, verdict
for c in verdict.reruns([(f["part"], f["item"], f["first"]) for f in json.load(open(sys.argv[1]))["failures"]]): print(c)' "$bdir/run/verdict.json")
[ ${#commands[@]} -gt 0 ] || { echo "isolate: the failures name nothing to run again (see $bdir/run/verdict.txt)" >&2; exit 2; }
mkdir -p "$bdir/isolate"
git -C "$repo" fetch -q origin
trees=()
for c in $(cat "$bdir/candidates"); do
  wt=$HOME/code/leap-wt/isolate-$batch-${c:0:12}
  [ -d "$wt" ] || git -C "$repo" worktree add -q --detach "$wt" "$c" || { echo "isolate: no checkout of $c" >&2; exit 1; }
  trees+=("$wt")
  for k in "${!commands[@]}"; do
    log=$bdir/isolate/${c:0:12}-$k
    (cd "$wt" && env -u REMOTE_VM REMOTE_TYPE=xlarge "$repo/bench/remote/remote-run" ${commands[$k]} > "$log.log" 2>&1; echo $? > "$log.status") &
  done
done
wait
for c in $(cat "$bdir/candidates"); do
  for k in "${!commands[@]}"; do
    log=$bdir/isolate/${c:0:12}-$k
    echo "${c:0:12} $([ "$(cat "$log.status")" = 0 ] && echo PASS || echo FAIL) ${commands[$k]}"
    grep -A20 '^rerun \(PASSES\|FAILS\)' "$log.log" | sed -n '2,6p'
  done
done
for wt in "${trees[@]}"; do git -C "$repo" worktree remove --force "$wt"; done
