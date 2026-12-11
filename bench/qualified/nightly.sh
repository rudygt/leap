#!/usr/bin/env bash
# bench/qualified/nightly.sh: the night's qualified session (run.sh), started by qualified.timer: the oldest milestone
# request first (a file in ~/code/leap-scratch/qualified/queue/ whose first line is the candidate revision, written by
# whoever asks for a milestone's confirmation; it goes once its session ran), otherwise the headline. Infra gets an event
# with the session's score.
# One compound command, read in full before it runs: the shared checkout fast-forwards under a session of hours.
{
set -euo pipefail
source "$(dirname "$(readlink -f "$0")")/../remote/lib.sh"
budget_check || exit 0
queue=$HOME/code/leap-scratch/qualified/queue
mkdir -p "$queue"
request=$(ls -tr "$queue" | head -1)
status=0
if [ -n "$request" ]; then
  "$REMOTE_DIR/../qualified/run.sh" milestone "$(head -1 "$queue/$request")" || status=$?
  rm -f "$queue/$request"
else
  "$REMOTE_DIR/../qualified/run.sh" headline || status=$?
fi
record=$(ls -td "$HOME"/code/leap-scratch/qualified/*-*/ | head -1)
thread_event "$(cat "$R/kernel-audit/infra")" "qualified-$(date +%s)" "$(jq -nc --arg record "$record" --argjson status "$status" \
  --arg score "$(cat "$record/score.md" 2> /dev/null)" '{event: "qualified session ended", record: $record, exit: $status, score: $score}')"
exit "$status"
exit
}
