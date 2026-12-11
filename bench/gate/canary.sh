#!/usr/bin/env bash
# canary.sh: the runner alone, every few hours (canary.timer): one shard per stateless profile at main's head, its
# command `true`, through stateless-run.sh as the CI and the nightlies run theirs (VM, sync, build, data pull, the
# inputs check, copy-back). The mathlib profile runs for a workspace on CompPoly's Mathlib pin and for one with a stock
# reference of its own. Each one's result is ~/code/leap-scratch/remote/canary/NAME.result (exit status, phase, when);
# a profile that fails sends infra an event naming it and its log.
set -uo pipefail
here=$(cd "$(dirname "$(readlink -f "$0")")" && pwd)
source "$here/../remote/lib.sh"
sha=$(git -C "$HOME/code/leap" rev-parse --verify origin/main)
shared_series "$HOME/code/leap" "$sha"
REMOTE_SHARED_GENERATION=$(shared_newest_for "$sha")
shared_pin > /dev/null
gen=$SHARED_PINNED
trap shared_unpin EXIT
out=$R/canary
mkdir -p "$out"
"$here/stateless-archives.sh" "$sha" "$gen" > "$out/archives.log" 2>&1 ||
  thread_event "$(cat "$R/kernel-audit/infra")" "canary-archives-$(date +%s)" \
    "$(jq -nc --arg log "$out/archives.log" '{event: "canary: the stateless archives did not pack", log: $log}')"
while read -r name profile; do
  (
    status=0
    "$here/stateless-run.sh" --name "canary-$name" --profile "$profile" --sha "$sha" --out "$out/$name" --gen "$gen" \
      --meta "$out/$name.meta.json" -- true > "$out/$name.log" 2>&1 || status=$?
    phase=$(jq -r '.phase // "none"' "$out/$name.meta.json" 2> /dev/null)
    echo "$status ${phase:-none} $(date -Is) ${sha:0:12}" > "$out/$name.result"
    [ "$status" = 0 ] || thread_event "$(cat "$R/kernel-audit/infra")" "canary-$name-$(date +%s)" \
      "$(jq -nc --arg profile "$profile" --arg status "$status" --arg phase "$phase" --arg log "$out/$name.log" \
        '{event: "canary: a stateless profile failed", profile: $profile, status: $status, phase: $phase, log: $log}')"
  ) &
done <<'PROFILES'
core-tests core-tests
projects projects
checks checks
milestone milestone
snap-rebuild snap-rebuild
mathlib-shared mathlib:projects/Clean
mathlib-own mathlib:projects/kernel-aeneas/kernel/verification/aeneas/lean
PROFILES
wait
