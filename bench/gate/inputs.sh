#!/usr/bin/env bash
# inputs.sh PROFILE [KEY=VALUE]...: the paths a stateless shard of PROFILE reads (inputs.txt), one per line, each
# placeholder {KEY} replaced by VALUE. inputs.sh --static: every path of every profile without a placeholder.
set -euo pipefail
manifest=$(dirname "$(readlink -f "$0")")/inputs.txt
if [ "$1" = --static ]; then
  grep -v '^#' "$manifest" | awk 'NF == 2 && $2 !~ /\{/ {print $2}' | sort -u
  exit 0
fi
profile=$1
shift
grep -v '^#' "$manifest" | awk -v p="$profile" 'NF == 2 && $1 == p {print $2}' | while read -r path; do
  for kv in "$@"; do path=${path//"{${kv%%=*}}"/${kv#*=}}; done
  case $path in *{*}*) echo "inputs.sh: $path has a placeholder no KEY=VALUE gave" >&2; exit 1 ;; esac
  echo "$path"
done
