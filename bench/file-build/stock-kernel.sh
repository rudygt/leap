#!/usr/bin/env bash
# stock-kernel.sh OUT P...: stock Lean's kernel on every module of each built project P (comppoly, compstark, aeneas),
# StockKernel.lean per module (four at a time): OUT/P.jsonl, one line per module of stock's baseline
# (baseline-run/out/P/baseline.jsonl) with
# the instructions of its replay, and OUT/P.key, the measurement's key (`stock-kernel.sh key P`: the project's
# revision, toolchain and manifest, and this script and StockKernel.lean), which says when it is stale. A project none
# of whose modules was accepted keeps its earlier P.jsonl and P.key (the modules' logs in OUT/P.failed/) and the run
# exits 1: such a replay measured nothing.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/../lean-version.sh"
s=${SCRATCH:-$HOME/code/leap-scratch}
declare -A checkout=([comppoly]=$s/projects/CompPoly [compstark]=$s/projects/CompStark [aeneas]=$s/aeneas-lib/backends/lean)
key() {
  local project=${checkout[$1]}
  { git -C "$project" rev-parse HEAD; cat "$project/lean-toolchain" "$project/lake-manifest.json" "$here/stock-kernel.sh" "$here/StockKernel.lean"; } | sha256sum | cut -d' ' -f1
}
if [ "$1" = key ]; then key "$2"; exit; fi
mkdir -p "$1"
out=$(cd "$1" && pwd)
shift
lean=$HOME/.elan/toolchains/$LEAN_ELAN/bin/lean
lib=$(mktemp -d)
trap 'rm -rf "$lib"' EXIT
cc -O2 -shared -fPIC -I"$(dirname "$(dirname "$lean")")/include" -o "$lib/libinstructions.so" "$here/../term-elab/instructions.c"
status=0
for p in "$@"; do
  stat=$out/$p.stat
  rm -rf "$stat"
  mkdir -p "$stat"
  export LEAN_PATH=$(cd "${checkout[$p]}" && lake env printenv LEAN_PATH) lean lib stat here
  jq -r .module "$s/baseline-run/out/$p/baseline.jsonl" > "$out/$p.modules"
  # From the project's directory, where elan's `lean` (StockKernel.lean's sysroot) is the project's toolchain; a module
  # whose run fails keeps its log in OUT/P.failed/.
  (cd "${checkout[$p]}" && xargs -P4 -I{} bash -c '"$lean" --load-dynlib="$lib/libinstructions.so" --run "$here/StockKernel.lean" "$1" "$stat/$1.json" \
    > "$stat/$1.log" 2>&1 || echo "{\"module\": \"$1\", \"ok\": false, \"constants\": 0, \"instructions\": 0}" > "$stat/$1.json"' _ {} \
    < "$out/$p.modules")
  while read -r m; do cat "$stat/$m.json"; done < "$out/$p.modules" > "$out/$p.jsonl.tmp"
  rm -rf "${out:?}/${p:?}.failed" "${out:?}/${p:?}.modules"
  mkdir -p "$out/$p.failed"
  for f in "$stat"/*.json; do ! grep -q '"ok":\s*false' "$f" || cp "${f%.json}.log" "$out/$p.failed/"; done
  rmdir "$out/$p.failed" 2>/dev/null || true
  rm -rf "${stat:?}"
  accepted=$(python3 - "$out/$p.jsonl.tmp" "$out/$p.jsonl" <<'PY'
import json, sys
rows = [json.loads(l) for l in open(sys.argv[1])]
ok = [r for r in rows if r['ok']]
print(f"{sys.argv[2]}: {len(ok)} of {len(rows)} modules accepted; {sum(r['instructions'] for r in ok) / 1e9:.1f} G instructions", file=sys.stderr)
print(len(ok))
PY
)
  if [ "$accepted" = 0 ]; then
    rm -f "$out/$p.jsonl.tmp"
    echo "stock-kernel.sh: no module of $p accepted (logs in $out/$p.failed/); its earlier measurement stays" >&2
    status=1
    continue
  fi
  mv "$out/$p.jsonl.tmp" "$out/$p.jsonl"
  key "$p" > "$out/$p.key"
done
exit "$status"
