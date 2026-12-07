#!/usr/bin/env bash
# bench/gate/queue.sh GATE SHA OUT: the CI's merge queue, which a candidate's bench/gate/gate.sh runs through the host's
# main checkout (~/code/leap), so that a change of it applies to every waiting CI at once. Each waiting CI holds a ticket
# in $R/gate-queue (its name the asking time; it names SHA and OUT). The CI whose ticket is the oldest of a live process's
# that no batch has taken leads a batch at once, beside any batch already running: it takes every waiting ticket, merges
# their candidates one after another onto origin/main as it is, and runs one CI on that merge with the batch's own
# bench/gate/gate.sh (the merged gate); a batch of one runs the CI on its candidate as is. A candidate that conflicts with
# those before it, or whose artifact toolchain set with theirs is not in the shared data, leaves the batch and leads one
# of its own at once; one that conflicts with main is refused, with a verdict saying so.
# When the CI passes, each candidate passes (land merges a main that moved meanwhile and checks again that it compiles);
# when it fails, a batch of one refuses its candidate with the CI's verdict. A failing batch of several decides nothing
# itself: it wakes the queue's owner (the infra agent, whose T3 thread $R/queue-owner names) with an event of kind
# `batch` and holds its candidates until the owner's decision, $BDIR/decision (bench/gate/decide.sh): which candidate's
# change failed which tests (refused, its verdict naming only its own failures) and which pass (they land).
# Each candidate's OUT holds the batch's verdict (verdict.txt names the batch) and its exit status is the CI's: land
# reads it as from a CI of its own. Its progress goes to standard error (land's log): the batch it rides and the CI's
# start and end (the leader writes them to the batch's progress.log, which riders follow). Batches are lines of
# $R/batches.jsonl: the candidates, the run (its candidates, merge, pass) and when.
set -euo pipefail
gate=$1 sha=$2 out=$(realpath -m "$3")
R=$HOME/code/leap-scratch/remote
repo=$HOME/code/leap
Q=$R/gate-queue
mkdir -p "$Q" "$out"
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
# The queue's lock ($Q/lock) makes choosing the leader and claiming its riders one step: without it a second ticket
# could see itself first while the leader claims, lead a batch of its own and claim the same riders.
exec {qlock}>> "$Q/lock"
said= shown=0
while :; do
  if [ -e "$ticket.batch" ]; then
    rider_dir=$HOME/code/leap-scratch/gates/batch-$(cut -d' ' -f1 "$ticket.batch")
    [ "$said" = "batch" ] || { echo "ci: in batch $(cut -d' ' -f1 "$ticket.batch") (its run in $rider_dir)" >&2; said=batch; }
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
  # The leader keeps the queue's lock until it has claimed its riders.
  if ! taken && [ "$(live | while read -r t; do [ -e "$t.batch" ] || { echo "$t"; break; }; done)" = "$ticket" ]; then break; fi
  flock -u "$qlock"
  sleep 10
done
# The leader: every waiting ticket rides this batch, its own first.
batch=$(date -u +%m%d-%H%M%S)-$$
# Each rider's SHA, OUT and asking time, read once: a rider whose process ends meanwhile (its land cancelled) takes its
# ticket with it.
riders=()
declare -A SHA OUT ASKED
while read -r t; do
  [ -e "$t.batch" ] && continue
  read -r SHA[$t] OUT[$t] ASKED[$t] < "$t" || continue
  echo "$batch $$" > "$t.batch"
  riders+=("$t")
done < <(live)
flock -u "$qlock"
exec {qlock}>&-
started=$(date +%s)
asked=$(for t in "${riders[@]}"; do echo "${ASKED[$t]}"; done | sort -n | head -1)
bdir=$HOME/code/leap-scratch/gates/batch-$batch
dir=$bdir/run
mkdir -p "$dir"
# progress MESSAGE: a line of the batch's progress, to this CI's log and the batch's progress.log for its riders.
progress() { echo "ci: $*" | tee -a "$bdir/progress.log" >&2; }
progress "batch $batch leads ${#riders[@]} candidates: its run in $dir"
tree=$(mktemp -d /tmp/batch.XXXXXX)
git -C "$repo" fetch -q origin
# The batch's base, resolved once: origin/main moves under other fetches of this repository meanwhile.
base=$(git -C "$repo" rev-parse --verify origin/main^{commit})
git -C "$repo" worktree add -q --detach "$tree" "$base"
trap 'git -C "$repo" worktree remove --force "$tree"; rm -f "$ticket" "$ticket".*' EXIT
# finish T STATUS [VERDICT]: rider T's results are the run's, its verdict VERDICT (a file) when given, the run's
# otherwise (or, for a refused one, its own OUT's already), and its status STATUS.
finish() {
  local t=$1 status=$2 rout=${OUT[$1]}
  [ "$status" = refused ] || { [ "$dir" = "$rout" ] || cp -a "$dir/." "$rout/"; }
  [ -z "${3:-}" ] || cp "$3" "$rout/verdict.txt"
  [ "$status" != refused ] || status=1
  # A rider that ended meanwhile reads no status.
  [ -e "$t" ] || return 0
  echo "$status" > "$t.status.tmp" && mv "$t.status.tmp" "$t.status"
}
# The candidates that merge onto the base together, in arrival order. One that conflicts with main is refused, its
# verdict saying so. One that conflicts with the candidates before it, or whose merge with them has no artifact toolchain
# set in the shared data (two candidates that each change LeapMeta: the CI's language-server check reads the set), leaves
# the batch: its ticket is free again, and it leads a batch of its own at once.
merging=()
for t in "${riders[@]}"; do
  c=${SHA[$t]}
  if git -C "$tree" merge -q --no-edit -m "batch $batch: $c" "$c" > /dev/null 2>&1; then
    if [ ${#merging[@]} = 0 ] ||
        [ -s "$HOME/code/leap-scratch/deps/leap/$(python3 -B "$repo/bench/remote/leapmeta-key.py" dir "$(git -C "$tree" rev-parse HEAD)")/format" ]; then
      merging+=("$t")
      continue
    fi
    git -C "$tree" reset -q --hard HEAD^
    progress "${c:0:12} leaves the batch: no artifact toolchain set for it with the candidates before it; it leads a batch of its own"
  else
    git -C "$tree" merge --abort
    if [ ${#merging[@]} = 0 ]; then
      printf 'gate FAILS at %s: it conflicts with main at %s in: %s\n' "${c:0:12}" "${base:0:12}" \
        "$(git -C "$repo" merge-tree --write-tree --name-only --no-messages "$base" "$c" | tail -n +2 | paste -sd' ')" > "${OUT[$t]}/verdict.txt"
      finish "$t" refused
      continue
    fi
    progress "${c:0:12} leaves the batch: it conflicts with the candidates before it; it leads a batch of its own"
  fi
  rm -f "$t.batch"
done
status=0
if [ ${#merging[@]} != 0 ]; then
  if [ ${#merging[@]} = 1 ]; then
    head=${SHA[${merging[0]}]}
    git -C "$tree" checkout -q -f --detach "$head"
  else
    head=$(git -C "$tree" rev-parse --verify HEAD)
  fi
  # The checks a batch's merge alone can fail, before any CI: its generated call stubs match their list
  # (calls-check.py: two candidates' added calls merge as text into stubs that point at other rows) and its heartbeat
  # sites are bench/gate/heartbeats.tsv's (heartbeat-check.py).
  why=
  if [ ${#merging[@]} != 1 ] && ! (cd "$repo" && python3 -B bench/gate/calls-check.py "$head") > "$dir/calls-check.txt"; then
    why="merges calls.rs into stubs that do not match calls.list (calls-check.txt)"
  elif ! (cd "$repo" && python3 -B bench/gate/heartbeat-check.py check "$base" "$head") > "$dir/heartbeat-check.txt"; then
    why="changes heartbeat sites against bench/gate/heartbeats.tsv (heartbeat-check.txt)"
  fi
  for t in "${merging[@]}"; do echo "${SHA[$t]}"; done > "$bdir/candidates"
  progress "run: ${#merging[@]} candidates ($(for t in "${merging[@]}"; do echo "${SHA[$t]:0:12}"; done | paste -sd' ')) at ${head:0:12}, its shards' logs in $dir"
  if [ -z "$why" ]; then
    GATE_SLOT=$batch GATE_ASKED=$asked GATE_STARTED=$(date +%s) bash "$tree/bench/gate/gate.sh" "$head" "$dir" > "$dir.log" 2>&1 || status=$?
  else
    status=1
    printf 'gate FAILS: the merge queue batch %s %s\n' "$batch" "$why" > "$dir/verdict.txt"
  fi
  printf 'batch %s: %s candidates (%s)\n' "$batch" "${#merging[@]}" "$(for t in "${merging[@]}"; do echo "${SHA[$t]:0:12}"; done | paste -sd' ')" >> "$dir/verdict.txt"
  progress "run $([ "$status" = 0 ] && echo passes || echo "fails: $(head -1 "$dir/verdict.txt")")"
  if [ "$status" = 0 ] || [ ${#merging[@]} = 1 ]; then
    for t in "${merging[@]}"; do finish "$t" "$status"; done
  else
    # The owner's decision: a line per candidate, its SHA and pass or fail, and its verdict in verdict-SHA.txt.
    progress "the batch's candidates wait for the merge queue's owner to find whose change failed which tests"
    (source "$repo/bench/remote/lib.sh" && thread_event "$(cat "$R/queue-owner")" "batch-$batch" "$(jq -nc --arg batch "$batch" \
      --arg dir "$dir" --arg verdict "$(head -c 6000 "$dir/verdict.txt")" --args \
      '{kind: "batch", batch: $batch, directory: $dir, candidates: $ARGS.positional, ciVerdict: $verdict}' \
      $(for t in "${merging[@]}"; do echo "${SHA[$t]}"; done))") || progress "could not wake the merge queue's owner"
    until [ -s "$bdir/decision" ]; do sleep 30; done
    for t in "${merging[@]}"; do
      decided=$(awk -v c="${SHA[$t]}" '$1 == c {print $2}' "$bdir/decision")
      case $decided in
        pass) progress "${SHA[$t]:0:12} passes: its change did not fail the batch"; finish "$t" 0 "$bdir/verdict-${SHA[$t]}.txt" ;;
        *) progress "${SHA[$t]:0:12} is refused"; finish "$t" 1 "$bdir/verdict-${SHA[$t]}.txt" ;;
      esac
    done
  fi
  jq -nc --arg batch "$batch" --argjson asked "$asked" --argjson started "$started" --argjson ended "$(date +%s)" \
    --arg dir "$dir" --arg head "$head" --argjson pass "$([ "$status" = 0 ] && echo true || echo false)" --args \
    '{batch: $batch, asked: $asked, started: $started, ended: $ended, candidates: $ARGS.positional,
      runs: [{dir: $dir, head: $head, pass: $pass, candidates: $ARGS.positional}]}' \
    $(for t in "${merging[@]}"; do echo "${SHA[$t]}"; done) >> "$R/batches.jsonl"
fi
cat "$out/verdict.txt"
exit "$(cat "$ticket.status")"
