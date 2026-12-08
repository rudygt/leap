#!/usr/bin/env bash
# bench/gate/decide.sh BATCH pass SHA... | fail SHA FILE | done: the merge queue owner's decision on the failed batch
# BATCH, which holds its candidates until it is done (queue.sh). `pass` lets candidates land: their change did not fail
# the batch. `fail` refuses one with FILE as its verdict: the failures its own change causes, as isolate.sh found them,
# and how to run them again. `done` hands the decision to the batch once every candidate has one. SHAs may be
# abbreviated.
set -euo pipefail
batch=$1 what=$2
shift 2
bdir=$HOME/code/leap-scratch/remote/gate-queue/batches/$batch
[ -s "$bdir/candidates" ] || { echo "decide: no batch $batch" >&2; exit 2; }
full() { grep -m1 "^$1" "$bdir/candidates" || { echo "decide: $1 is no candidate of batch $batch" >&2; exit 2; }; }
case $what in
  pass)
    for c in "$@"; do
      c=$(full "$c")
      printf 'gate PASSES for %s: batch %s failed, and its failing tests pass on this candidate on its own (bench/gate/isolate.sh)\n' "${c:0:12}" "$batch" > "$bdir/verdict-$c.txt"
      echo "$c pass" >> "$bdir/decision.pending"
    done ;;
  fail)
    c=$(full "$1")
    { printf 'gate FAILS at %s: its change fails these tests of batch %s (the batch'"'"'s other candidates pass them)\n' "${c:0:12}" "$batch"
      cat "$2"; } > "$bdir/verdict-$c.txt"
    echo "$c fail" >> "$bdir/decision.pending" ;;
  done)
    for c in $(cat "$bdir/candidates"); do
      grep -q "^$c " "$bdir/decision.pending" || { echo "decide: no decision for ${c:0:12} yet" >&2; exit 1; }
    done
    mv "$bdir/decision.pending" "$bdir/decision" ;;
  *) echo "usage: decide.sh BATCH pass SHA... | fail SHA FILE | done" >&2; exit 2 ;;
esac
