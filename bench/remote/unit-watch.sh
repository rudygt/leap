#!/usr/bin/env bash
# unit-watch.sh: wakes a worker's thread when a unit it started on its own VM ends, as remote-run does for a submitted
# job, and tells the stall watcher which threads have work pending. Run every minute by unit-watch.timer.
# The units: the transient services of the VM's user manager (`systemd-run --user …`) on each VM of $VMS with a thread,
# while Boat runs the VM (a stopped VM is not resumed for it). A unit seen running that has ended since (gone, or
# failed) becomes an event in its thread's inbox, unit-VM-UNIT-INVOCATION.json, with a wake-up through the thread's
# webhook (thread_event): kind `unit`, the VM, the unit, its state (done, or failed with systemd's result and exit
# status) and the last lines of its journal. $R/units/VM keeps the units last seen running ("INVOCATION UNIT").
# The pending work, for the stall watcher (~/code/leap-scratch/stallwatch/pending, a thread a line, rewritten each
# run): the threads of VMs with a unit running, and of submitted remote-run jobs that have not ended.
set -uo pipefail
source "$(dirname "$(readlink -f "$0")")/lib.sh"
mkdir -p "$R/units"
exec 8>> "$R/lock/unit-watch"
flock -n 8 || exit 0
states=$(boat list --all --json | jq -r '.sandboxes[] | "\(.id) \(.state)"') || { say "unit-watch: no VM states from Boat"; exit 1; }
pending=$(mktemp)
trap 'rm -f "$pending"' EXIT

# units ID: the VM's running transient user services, "INVOCATION UNIT" a line.
units() {
  vm_ssh_for 30 "$1" 'systemctl --user list-units --type=service --state=active,activating,deactivating --plain --no-legend | awk "{print \$1}" |
    while read -r u; do
      eval "$(systemctl --user show -p Transient,InvocationID "$u")"
      if [ "$Transient" = yes ]; then echo "$InvocationID $u"; fi
    done'
}

# ended ID UNIT: the JSON fields of UNIT's end on VM ID: its state and its journal's last lines.
ended() {
  vm_ssh_for 30 "$1" "systemctl --user show -p LoadState,ActiveState,Result,ExecMainStatus '$2'; echo ---; journalctl --user -u '$2' -n 15 --no-pager -o cat" |
    python3 -c '
import json, sys
show, _, tail = sys.stdin.read().partition("---\n")
p = dict(l.split("=", 1) for l in show.splitlines() if "=" in l)
failed = p.get("ActiveState") == "failed"
print(json.dumps({"state": "failed" if failed else "done", "result": p.get("Result") if failed else "success",
                  "exit": int(p.get("ExecMainStatus") or 0) if failed else 0, "journalTail": tail.rstrip()}))'
}

# The loops read their lists on descriptors of their own: ssh would read standard input.
while IFS=$'\t' read -r id owner thread <&3; do
  [ -n "${thread:-}" ] || continue
  case $(awk -v id="$id" '$1 == id {print $2}' <<< "$states") in running|ready|idle) ;; *) continue ;; esac
  # A VM resumed outside remote-run (the worker's own `boat ssh`) may run on another machine: its ssh_config is made
  # again once.
  now=$(units "$id") || { vm_ssh_config "$id" && now=$(units "$id"); } || continue
  [ -z "$now" ] || echo "$thread" >> "$pending"
  # A unit whose end could not be read stays recorded, for the next run.
  keep=$now
  [ -f "$R/units/$id" ] && while read -r inv unit <&4; do
    grep -q "^$inv " <<< "$now" && continue
    if fields=$(ended "$id" "$unit"); then
      thread_event "$thread" "unit-$id-${unit%.service}-${inv:0:8}" "$(jq -c --arg vm "$id" --arg owner "$owner" --arg unit "$unit" \
        --arg at "$(date -u +%FT%TZ)" '{kind: "unit", vm: $vm, owner: $owner, unit: $unit, seenEndedAt: $at} + .' <<< "$fields")"
    else
      keep+=$'\n'"$inv $unit"
    fi
  done 4< "$R/units/$id"
  printf '%s\n' "$keep" | sed '/^$/d' > "$R/units/$id.tmp" && mv "$R/units/$id.tmp" "$R/units/$id"
done 3< "$VMS"

for J in "$R"/jobs/*/; do
  [ -f "$J/thread" ] && [ -f "$J/state" ] || continue
  case $(cat "$J/state") in done|failed|cancelled) ;; *) cat "$J/thread" >> "$pending" ;; esac
done
sort -u "$pending" > "$HOME/code/leap-scratch/stallwatch/pending.tmp" && mv "$HOME/code/leap-scratch/stallwatch/pending.tmp" "$HOME/code/leap-scratch/stallwatch/pending"
