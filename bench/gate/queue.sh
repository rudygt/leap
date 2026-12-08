#!/usr/bin/env bash
# bench/gate/queue.sh GATE SHA OUT: the merge queue, which a candidate's bench/gate/gate.sh runs through the host's main
# checkout (~/code/leap), so that a change of it applies to every waiting landing at once. Each waiting candidate holds a
# ticket in $R/gate-queue (its name the asking time; it names SHA and OUT).
# Batches are stacked in queue order. The candidate whose ticket is the oldest of a live process's that no batch has
# taken leads a batch at once: it takes every waiting ticket and merges their candidates one after another onto the head
# of the newest batch ahead of it still in flight ($Q/batches/ID: its base, head, state and the failures of its failing
# run), or onto origin/main when none is, and runs one CI on that head with its own bench/gate/gate.sh (the merged gate).
# A candidate that conflicts with those before it, or whose artifact toolchain set with theirs is not in the shared data,
# leaves the batch and leads one of its own at once; one that conflicts with the base alone is refused, with a verdict
# saying so.
# A batch delivers once its base is on main, so that its head is a fast-forward of main: when it passed, each of its
# candidates passes with the head (OUT/head), which their landings push. When a batch ahead fails meanwhile, the batch is
# merged again onto the corrected base, and only the failing items of the batches that dropped out run again on it
# (bench/gate/rerun.sh, verdict.py's commands, on gate VMs): its own CI's results stand for everything else, and a
# failure of its own beyond those items stays its own. A batch ahead that drops out with no failure recorded (its
# leader died) leaves nothing to rerun selectively: the CI runs again.
# A failure the batch's base fails alone too (its items run again there) is not the batch's. A failing batch of one
# refuses its candidate with the verdict. A failing batch of several decides nothing itself: it
# wakes the queue's owner (the infra agent, whose T3 thread $R/queue-owner names) with an event of kind `batch` and holds
# its candidates until the owner's decision, $BDIR/decision (bench/gate/decide.sh, after bench/gate/isolate.sh): which
# candidate's change failed which tests (refused, its verdict naming only its own failures) and which pass; the batch's
# head becomes its base with the candidates that pass, which land.
# Each candidate's OUT holds its verdict (verdict.txt names the batch) and its exit status: land reads it as from a CI of
# its own. Its progress goes to standard error (land's log): the batch it rides and its runs (the leader writes them to
# the batch's progress.log, which riders follow). Batches are lines of $R/batches.jsonl.
set -euo pipefail
gate=$1 sha=$2 out=$(realpath -m "$3")
R=$HOME/code/leap-scratch/remote
repo=$HOME/code/leap
Q=$R/gate-queue
B=$Q/batches
mkdir -p "$Q" "$B" "$out"
ticket=$Q/$(date +%s%N).$$
printf '%s %s %s\n' "$sha" "$out" "$(date +%s)" > "$ticket"
trap 'rm -f "$ticket" "$ticket".*' EXIT
# The tickets of live processes, oldest first (a dead one's is dropped).
live() {
  local t pid
  for t in $(ls "$Q" | grep -E '^[0-9]+\.[0-9]+$' | sort -n); do
    pid=${t##*.}
    if kill -0 "$pid" 2> /dev/null; then echo "$Q/$t"; else rm -f "$Q/$t" "$Q/$t".*; fi
  done
}
# A rider's wait: done when the leader wrote its status; a leader that died takes its batch with it, so the rider
# leads or rides a batch again.
taken() {
  [ -e "$ticket.batch" ] || return 1
  local leader
  leader=$(cut -d' ' -f2 "$ticket.batch")
  kill -0 "$leader" 2> /dev/null && return 0
  rm -f "$ticket.batch"
  return 1
}
# The queue's lock ($Q/lock) makes choosing the leader, claiming its riders and placing its batch in the stack one step.
exec {qlock}>> "$Q/lock"
said= shown=0
while :; do
  if [ -e "$ticket.batch" ]; then
    rider_dir=$B/$(cut -d' ' -f1 "$ticket.batch")
    [ "$said" = "batch" ] || { echo "ci: in batch $(cut -d' ' -f1 "$ticket.batch") (its runs in $rider_dir)" >&2; said=batch; }
    if [ -f "$rider_dir/progress.log" ]; then
      tail -n +$((shown + 1)) "$rider_dir/progress.log" >&2
      shown=$(wc -l < "$rider_dir/progress.log")
    fi
  fi
  if [ -e "$ticket.status" ]; then
    cat "$out/verdict.txt" 2> /dev/null || true
    exit "$(cat "$ticket.status")"
  fi
  flock "$qlock"
  if ! taken && [ "$(live | while read -r t; do [ -e "$t.batch" ] || { echo "$t"; break; }; done)" = "$ticket" ]; then break; fi
  flock -u "$qlock"
  sleep 10
done
# The leader: every waiting ticket rides this batch, its own first. Batches of two days ago go.
find "$B" -mindepth 1 -maxdepth 1 -mtime +2 -exec rm -rf {} + 2> /dev/null || true
batch=$(date +%s%N)-$$
bdir=$B/$batch
mkdir -p "$bdir"
riders=()
declare -A SHA OUT ASKED
while read -r t; do
  [ -e "$t.batch" ] && continue
  read -r SHA[$t] OUT[$t] ASKED[$t] < "$t" || continue
  echo "$batch $$" > "$t.batch"
  riders+=("$t")
done < <(live)
echo "$$" > "$bdir/leader"
printf '%s\n' "${riders[@]}" > "$bdir/riders"
started=$(date +%s)
asked=$(for t in "${riders[@]}"; do echo "${ASKED[$t]}"; done | sort -n | head -1)
# progress MESSAGE: a line of the batch's progress, to this CI's log and the batch's progress.log for its riders.
progress() { echo "ci: $*" | tee -a "$bdir/progress.log" >&2; }
progress "batch $batch leads ${#riders[@]} candidates: its runs in $bdir"
tree=$(mktemp -d /tmp/batch.XXXXXX)
git -C "$repo" worktree add -q --detach "$tree" origin/main
ci=
trap 'git -C "$repo" worktree remove --force "$tree"; [ ! -d "$tree.base" ] || git -C "$repo" worktree remove --force "$tree.base"; rm -f "$ticket" "$ticket".*' EXIT
# in_flight BATCH: whether batch BATCH's head is still to land: not on main, and its leader running, or its candidates
# passed and still pushing.
in_flight() {
  local b=$B/$1 head t
  head=$(cat "$b/head" 2> /dev/null) || return 1
  ! git -C "$repo" merge-base --is-ancestor "$head" origin/main || return 1
  kill -0 "$(cat "$b/leader")" 2> /dev/null && return 0
  [ "$(cat "$b/state" 2> /dev/null)" = pass ] || return 1
  for t in $(cat "$b/riders"); do [ -e "$t" ] && return 0; done
  return 1
}
# ahead: the batches ahead of this one still in flight, newest first, a line each: its ID and head.
ahead() {
  local b
  for b in $(ls "$B" | sort -r); do
    [[ $b < $batch ]] || continue
    ! in_flight "$b" || echo "$b $(cat "$B/$b/head")"
  done
}
# stack_base: the head of the newest batch ahead of this one still in flight, or origin/main.
stack_base() {
  local first
  first=$(ahead | sed -n 1p)
  if [ -n "$first" ]; then echo "${first#* }"; else git -C "$repo" rev-parse --verify origin/main^{commit}; fi
}
# finish T STATUS [VERDICT]: rider T's results are the last run's (DIR), its verdict VERDICT (a file) when given, the
# run's otherwise (or, for a refused one, its own OUT's already), its head OUT/head, and its status STATUS.
finish() {
  local t=$1 status=$2 rout=${OUT[$1]}
  [ "$status" = refused ] || { [ "$dir" = "$rout" ] || cp -a "$dir/." "$rout/"; }
  [ -z "${3:-}" ] || cp "$3" "$rout/verdict.txt"
  [ "$status" != refused ] || status=1
  [ "$status" != 0 ] || echo "$head" > "$rout/head"
  # A rider that ended meanwhile reads no status.
  [ -e "$t" ] || return 0
  echo "$status" > "$t.status.tmp" && mv "$t.status.tmp" "$t.status"
}
# shape REV: what of the shared data REV reads that a candidate stages and its landing installs (land's fingerprint but
# the artifact toolchain set, which land publishes before the CI): the module exports' format, the snapshot schema, the
# module artifacts' format.
shape() {
  echo "$(python3 -B "$repo/bench/remote/export-format.py" rev "$1") $(python3 -B "$repo/bench/remote/snap-schema.py" rev "$1") $(python3 -B "$repo/bench/remote/artifact-format.py" key "$1")"
}
# build T...: the candidates T merged one after another onto $base in $tree: MERGING the ones that merge, and the
# batch's head, recorded with its base for the batches behind. A candidate that conflicts with those before it, whose
# merge with them has no artifact toolchain set in the shared data, or that changes what of the shared data its landing
# installs (shape) beside others, leaves the batch: its ticket is free again, and it leads a batch of its own. One that
# conflicts with the base alone is refused.
build() {
  local t c why base_shape
  merging=()
  git -C "$tree" checkout -q -f --detach "$base"
  base_shape=$(shape "$base")
  for t in "$@"; do
    c=${SHA[$t]}
    if git -C "$tree" merge -q --no-edit -m "batch $batch: $c" "$c" > /dev/null 2>&1; then
      why=
      if [ ${#merging[@]} != 0 ] &&
          [ ! -s "$HOME/code/leap-scratch/deps/leap/$(python3 -B "$repo/bench/remote/leapmeta-key.py" dir "$(git -C "$tree" rev-parse HEAD)")/format" ]; then
        why="no artifact toolchain set for it with the candidates before it"
      elif [ ${#merging[@]} != 0 ] && [ "$(shape "$(git -C "$tree" rev-parse HEAD)")" != "$(shape "$(git -C "$tree" rev-parse HEAD^)")" ]; then
        why="it changes what of the shared data its landing installs"
      elif [ ${#merging[@]} = 1 ] && [ "$(shape "$(git -C "$tree" rev-parse HEAD^)")" != "$base_shape" ]; then
        why="the candidate before it changes what of the shared data its landing installs"
      fi
      if [ -z "$why" ]; then
        merging+=("$t")
        continue
      fi
      git -C "$tree" reset -q --hard HEAD^
      progress "${c:0:12} leaves the batch: $why; it leads a batch of its own"
    else
      git -C "$tree" merge --abort
      if [ ${#merging[@]} = 0 ]; then
        printf 'gate FAILS at %s: it conflicts with main and the batches ahead of it at %s in: %s\n' "${c:0:12}" "${base:0:12}" \
          "$(git -C "$repo" merge-tree --write-tree --name-only --no-messages "$base" "$c" | tail -n +2 | paste -sd' ')" > "${OUT[$t]}/verdict.txt"
        finish "$t" refused
        continue
      fi
      progress "${c:0:12} leaves the batch: it conflicts with the candidates before it; it leads a batch of its own"
    fi
    rm -f "$t.batch"
  done
  head=$(git -C "$tree" rev-parse --verify HEAD)
  echo "$base" > "$bdir/base"
  echo "$head" > "$bdir/head"
  ahead > "$bdir/ahead"
}
runs=0
newdir() { runs=$((runs + 1)); dir=$bdir/run-$runs; mkdir -p "$dir"; echo "$head" > "$dir/head"; }
# ci: the CI on $head into a new run directory (DIR); its status.
ci() {
  local why= status=0
  newdir
  # The checks a batch's merge alone can fail, before any CI: its generated call stubs match their list
  # (calls-check.py: two candidates' added calls merge as text into stubs that point at other rows) and its heartbeat
  # sites are bench/gate/heartbeats.tsv's (heartbeat-check.py).
  if [ ${#merging[@]} != 1 ] && ! (cd "$repo" && python3 -B bench/gate/calls-check.py "$head") > "$dir/calls-check.txt"; then
    why="merges calls.rs into stubs that do not match calls.list (calls-check.txt)"
  elif ! (cd "$repo" && python3 -B bench/gate/heartbeat-check.py check "$base" "$head") > "$dir/heartbeat-check.txt"; then
    why="changes heartbeat sites against bench/gate/heartbeats.tsv (heartbeat-check.txt)"
  fi
  progress "run-$runs: the CI on ${#merging[@]} candidates ($(for t in "${merging[@]}"; do echo "${SHA[$t]:0:12}"; done | paste -sd' ')) at ${head:0:12} on ${base:0:12}, its shards' logs in $dir"
  if [ -n "$why" ]; then
    printf 'gate FAILS: the merge queue batch %s %s\n' "$batch" "$why" > "$dir/verdict.txt"
    echo '{"pass": false, "failures": []}' > "$dir/verdict.json"
    return 1
  fi
  GATE_SLOT=$batch GATE_ASKED=$asked GATE_STARTED=$(date +%s) bash "$tree/bench/gate/gate.sh" "$head" "$dir" > "$dir.log" 2>&1 || status=$?
  return "$status"
}
# rerun FAILURES [REV]: the items of FAILURES (a file of a verdict.json's failures) run again on $head, or on REV (the
# base alone, in a checkout of its own), with bench/gate/rerun.sh on gate VMs, all at once, into a new run directory
# (DIR), whose verdict.json gets the items that failed again; its status.
rerun() {
  local commands k status=0 at=$tree rev=${2:-$head}
  newdir
  if [ -n "${2:-}" ]; then
    at=$tree.base
    [ -d "$at" ] || git -C "$repo" worktree add -q --detach "$at" "$rev"
    git -C "$at" checkout -q -f --detach "$rev"
  fi
  mapfile -t commands < <(cd "$repo/bench/gate" && python3 -B -c '
import json, sys, verdict
for c in verdict.reruns([(f["part"], f["item"], f["first"]) for f in json.load(open(sys.argv[1]))]): print(c)' "$1")
  progress "run-$runs: failing items (${#commands[@]} reruns) at ${rev:0:12}$([ "$rev" != "$head" ] || echo ", ${#merging[@]} candidates on ${base:0:12}"), in $dir"
  # On the gate VMs whoever submitted the landing that leads the batch (its REMOTE_VM is the landing's).
  for k in "${!commands[@]}"; do
    (cd "$at" && env -u REMOTE_VM REMOTE_TYPE=xlarge "$repo/bench/remote/remote-run" ${commands[$k]} > "$dir/rerun-$k.log" 2>&1; echo $? > "$dir/rerun-$k.status") &
  done
  wait
  for k in "${!commands[@]}"; do [ "$(cat "$dir/rerun-$k.status")" = 0 ] || status=1; done
  { printf 'gate %s at %s: failing items run again\n' "$([ "$status" = 0 ] && echo PASSES || echo FAILS)" "${rev:0:12}"
    for k in "${!commands[@]}"; do echo "  ${commands[$k]}"; grep -A30 '^rerun \(PASSES\|FAILS\)' "$dir/rerun-$k.log" | sed 's/^/  /'; done; } > "$dir/verdict.txt"
  python3 - "$dir" "${#commands[@]}" <<'PY'
import json, re, sys
from pathlib import Path
d, n = Path(sys.argv[1]), int(sys.argv[2])
failures = []
for k in range(n):
    for line in (d / f'rerun-{k}.log').read_text(errors='replace').splitlines():
        m = re.match(r'  (\S+) (.*?): (.*)$', line)
        if m:
            failures.append({'part': m[1], 'item': m[2], 'first': m[3]})
(d / 'verdict.json').write_text(json.dumps({'pass': not failures, 'failures': failures}) + '\n')
PY
  return "$status"
}
# dropped AHEAD: the failures of the batches of AHEAD (the batches ahead this batch was built on, `ahead`'s lines) that
# dropped out or changed their head since without landing ($B/ID/failures.json, and rerun-items.json: the items a batch
# runs again for those ahead of it), as one list; `none` when one of them has neither (its leader died, or it ran its
# CI again).
dropped() {
  python3 - "$B" "$1" "$(ahead)" "$(git -C "$repo" rev-parse origin/main)" "$repo" <<'PY'
import json, subprocess, sys
from pathlib import Path
b, before, now, main, repo = Path(sys.argv[1]), sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5]
now = dict(l.split() for l in now.splitlines() if l)
failures = []
for line in before.splitlines():
    if not line:
        continue
    batch, head = line.split()
    landed = subprocess.run(['git', '-C', repo, 'merge-base', '--is-ancestor', head, main]).returncode == 0
    if landed or now.get(batch) == head:
        continue
    # Its own failures, or the items it runs again for the batches that dropped out ahead of it.
    paths = [p for p in (b / batch / 'failures.json', b / batch / 'rerun-items.json') if p.is_file()]
    if not paths:
        print('none')
        sys.exit()
    for p in paths:
        failures += json.loads(p.read_text())
print(json.dumps(failures))
PY
}
# deliverable: wait until the base is on main (the batches ahead landed: this head is a fast-forward of main), or until
# the stack base moved (a batch ahead failed or changed its head): 0 or 1.
deliverable() {
  while :; do
    git -C "$repo" fetch -q origin || { sleep 30; continue; }
    git -C "$repo" merge-base --is-ancestor "$base" origin/main && return 0
    [ "$(stack_base)" = "$base" ] || return 1
    sleep 30
  done
}
# own FAILURES: whether the last run failed beyond FAILURES (a file: the dropped batches' items): a failure of its own.
own() {
  python3 - "$dir/verdict.json" "$1" <<'PY'
import json, sys
ran = json.load(open(sys.argv[1]))
ahead = {(f['part'], f['item']) for f in json.load(open(sys.argv[2]))}
sys.exit(0 if not ran.get('pass') and any((f['part'], f['item']) not in ahead for f in ran['failures']) else 1)
PY
}
# decide: a failed run's verdict for the batch: a batch of one refuses its candidate; one of several waits for the
# owner's decision, then goes on with the candidates that pass. Returns 1 when no candidate remains.
decide() {
  # Failures the base fails alone are not the batch's: its failing items run again on the base, and those that fail
  # there too go from its verdict. A batch left with none passes.
  local failed=$dir
  python3 -c 'import json,sys; print(json.dumps(json.load(open(sys.argv[1]))["failures"]))' "$failed/verdict.json" > "$bdir/check.json"
  if [ "$(cat "$bdir/check.json")" != "[]" ]; then
    rerun "$bdir/check.json" "$base" || true
    left=$(python3 - "$failed" "$dir/verdict.json" "${base:0:12}" <<'PY'
import json, sys
from pathlib import Path
failed, base, rev = Path(sys.argv[1]), json.load(open(sys.argv[2])), sys.argv[3]
fails = {(f['part'], f['item']) for f in base['failures']} | {(f['part'], '') for f in base['failures']}
ran = json.loads((failed / 'verdict.json').read_text())
own = [f for f in ran['failures'] if (f['part'], f['item']) not in fails and (f['part'], '') not in fails]
if len(own) < len(ran['failures']):
    (failed / 'verdict.json').write_text(json.dumps({'pass': not own, 'failures': own}) + '\n')
    text = (failed / 'verdict.txt').read_text().splitlines()
    (failed / 'verdict.txt').write_text('\n'.join([f"gate {'PASSES' if not own else 'FAILS'}: {len(own)} failures of its own; "
        f"{len(ran['failures']) - len(own)} more fail on its base {rev} alone too"] + [f"  {f['part']} {f['item']}: {f['first']}" for f in own]
        + [l for l in text if l.startswith(('To run', '  bench/gate/rerun.sh'))]) + '\n')
print(len(own))
PY
)
    dir=$failed
    if [ "$left" = 0 ]; then
      progress "its failures fail on its base alone too: none is its own"
      status=0
      return 0
    fi
  fi
  cp "$dir/verdict.json" "$bdir/failures.json.tmp" 2> /dev/null && python3 -c 'import json,sys; print(json.dumps(json.load(open(sys.argv[1]))["failures"]))' "$bdir/failures.json.tmp" > "$bdir/failures.json"
  rm -f "$bdir/failures.json.tmp"
  if [ ${#merging[@]} = 1 ]; then
    finish "${merging[0]}" 1
    merging=()
  else
    for t in "${merging[@]}"; do echo "${SHA[$t]}"; done > "$bdir/candidates"
    ln -sfn "$dir" "$bdir/run"
    rm -f "$bdir/decision"
    echo held > "$bdir/state"
    progress "the batch's candidates wait for the merge queue's owner to find whose change failed which tests"
    (source "$repo/bench/remote/lib.sh" && thread_event "$(cat "$R/queue-owner")" "batch-$batch-$runs" "$(jq -nc --arg batch "$batch" \
      --arg dir "$dir" --arg verdict "$(head -c 6000 "$dir/verdict.txt")" --args \
      '{kind: "batch", batch: $batch, directory: $dir, candidates: $ARGS.positional, ciVerdict: $verdict}' \
      $(for t in "${merging[@]}"; do echo "${SHA[$t]}"; done))") || progress "could not wake the merge queue's owner"
    until [ -s "$bdir/decision" ]; do sleep 30; done
    passing=()
    for t in "${merging[@]}"; do
      if [ "$(awk -v c="${SHA[$t]}" '$1 == c {print $2}' "$bdir/decision")" = pass ]; then passing+=("$t")
      else progress "${SHA[$t]:0:12} is refused"; finish "$t" 1 "$bdir/verdict-${SHA[$t]}.txt"; fi
    done
    flock "$qlock"
    build "${passing[@]}"
    flock -u "$qlock"
  fi
  echo running > "$bdir/state"
  [ ${#merging[@]} != 0 ] || { echo fail > "$bdir/state"; head=$base; echo "$head" > "$bdir/head"; return 1; }
  progress "the batch goes on with ${#merging[@]} candidates at ${head:0:12}"
  status=0
}
git -C "$repo" fetch -q origin
flock "$qlock"
base=$(stack_base)
build "${riders[@]}"
echo running > "$bdir/state"
flock -u "$qlock"
if [ ${#merging[@]} != 0 ]; then
  status=0
  ci || status=$?
  while :; do
    if deliverable; then
      # The base is on main: this batch's failures are its own.
      if [ "$status" = 0 ]; then
        echo pass > "$bdir/state"
        progress "the batch passes: its candidates land at ${head:0:12}"
        for t in "${merging[@]}"; do finish "$t" 0 $([ ! -e "$bdir/verdict-${SHA[$t]}.txt" ] || echo "$bdir/verdict-${SHA[$t]}.txt"); done
        break
      fi
      progress "run-$runs fails: $(head -1 "$dir/verdict.txt")"
      decide || break
      continue
    fi
    # A batch ahead failed or changed its head: this batch merged again onto the corrected base, and only the failing
    # items of the batches that dropped out run again on it; a failure of its own beyond them stays.
    # The items, recorded before the new head, which the batches behind read as this batch's (dropped).
    flock "$qlock"
    items=$(dropped "$(cat "$bdir/ahead")")
    rm -f "$bdir/rerun-items.json"
    [ "$items" = none ] || echo "$items" > "$bdir/rerun-items.json"
    base=$(stack_base)
    build "${merging[@]}"
    flock -u "$qlock"
    [ ${#merging[@]} != 0 ] || { echo fail > "$bdir/state"; break; }
    progress "a batch ahead dropped out: on the corrected base ${base:0:12}"
    if [ "$items" = none ]; then
      status=0
      ci || status=$?
    elif [ "$status" = 0 ] || ! own "$bdir/rerun-items.json"; then
      status=0
      rerun "$bdir/rerun-items.json" || status=$?
    fi
  done
fi
jq -nc --arg batch "$batch" --argjson asked "$asked" --argjson started "$started" --argjson ended "$(date +%s)" \
  --arg state "$(cat "$bdir/state" 2> /dev/null)" --arg head "${head:-}" --argjson runs "$runs" --args \
  '{batch: $batch, asked: $asked, started: $started, ended: $ended, state: $state, head: $head, runs: $runs, candidates: $ARGS.positional}' \
  $(for t in "${riders[@]}"; do echo "${SHA[$t]}"; done) >> "$R/batches.jsonl"
cat "$out/verdict.txt"
exit "$(cat "$ticket.status")"
