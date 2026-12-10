#!/usr/bin/env bash
# bench/gate/stateless-archives.sh SHA GEN | native: pre-pack zstd tar archives of each CI shard's minimal data slice
# from generation GEN of the shared-data series revision SHA reads (lib.sh's shared_series), with SHA's artifact
# toolchain set, and pack ~/.cache/leap/native/objects when updated. Stored under the series' state directory,
# $SR/stateless/gen-GEN/{core-tests,projects}.tar.zst, and main's $R/stateless/native-objects.tar.zst.
{
set -euo pipefail

HERE=$(cd "$(dirname "$(readlink -f "$0")")" && pwd)
REPO=${STATELESS_REPO:-$HOME/code/leap}
source "$HERE/../remote/lib.sh"
NATIVE_STATE=$R/stateless
NATIVE_OBJECTS=$HOME/.cache/leap/native/objects
mkdir -p "$NATIVE_STATE" "$NATIVE_OBJECTS"

pack_native() {
  exec {nfd}>> "$NATIVE_STATE/native.lock"
  flock "$nfd"
  local sig
  sig="$(find "$NATIVE_OBJECTS" -maxdepth 1 -name '*.o' -printf '%T@\n' 2>/dev/null | awk 'END {print NR, m} $1 > m {m = $1}')"
  if [ "$(cat "$NATIVE_STATE/native-objects.sig" 2>/dev/null || true)" = "$sig" ] && [ -s "$NATIVE_STATE/native-objects.tar.zst" ]; then
    exec {nfd}>&-
    return 0
  fi
  # Every writer holds the lock while it packs, so a temporary file found now is a killed writer's.
  rm -f "$NATIVE_STATE"/native-objects.tar.zst.tmp.*
  local tmp="$NATIVE_STATE/native-objects.tar.zst.tmp.$$"
  # VMs' objects arrive while it packs: their temporary files are left out, and tar's status 1 (a file changed or went
  # while it was read) still leaves a whole archive of the objects it took.
  { tar -C / --exclude='*.tmp*' --warning=no-file-changed --warning=no-file-removed -cf - home/agent/.cache/leap/native/objects ||
      [ $? = 1 ]; } | zstd -T4 -1 -q -o "$tmp"
  mv "$tmp" "$NATIVE_STATE/native-objects.tar.zst"
  printf '%s\n' "$sig" > "$NATIVE_STATE/native-objects.sig"
  echo "stateless-archives: packed native-objects.tar.zst ($(ls -lh "$NATIVE_STATE/native-objects.tar.zst" | awk '{print $5}'))" >&2
  exec {nfd}>&-
}

if [ "${1:-}" = "native" ]; then
  pack_native
  exit 0
fi

[ $# = 2 ] || { echo "usage: stateless-archives.sh SHA GEN | native" >&2; exit 2; }
shared_series "$REPO" "$1"
head_sha=$SHARED_REV gen=$2
STATE=$SR/stateless
mkdir -p "$STATE"
[ -d "$GENERATIONS/$gen" ] || { echo "stateless-archives: generation $gen not found in $GENERATIONS" >&2; exit 1; }

pack_native

dir=$STATE/gen-$gen
exec {gfd}>> "$STATE/gen-$gen.lock"
flock "$gfd"

if [ -f "$dir/.ready" ]; then
  exec {gfd}>&-
  exit 0
fi

src=$GENERATIONS/$gen
lmkey=$(python3 -B "$HERE/../remote/leapmeta-key.py" dir "$head_sha")
if [ ! -s "$src/deps/leap/$lmkey/format" ]; then
  # Fall back to the newest complete leapmeta set in this generation.
  lmkey=$(ls -td "$src"/deps/leap/*/ 2>/dev/null | while read -r d; do [ -s "$d/format" ] && { basename "${d%/}"; break; }; done)
fi
[ -n "$lmkey" ] && [ -d "$src/deps/leap/$lmkey" ] || { echo "stateless-archives: no deps/leap set in generation $gen" >&2; exit 1; }

# A temporary directory found while holding the generation's lock is a killed packer's.
rm -rf "$STATE"/gen-"$gen".tmp.*
tmp=$STATE/gen-$gen.tmp.$$
mkdir -p "$tmp"
trap 'rm -rf "$tmp"' EXIT

echo "stateless-archives: packing generation $gen (lmkey=${lmkey:0:12})..." >&2
t0=$SECONDS

# Shard 1: core-tests (paths relative to /home/agent/code/leap-scratch)
tar -C "$src" -cf - \
  projects/lean4-core \
  deps/ours \
  deps/lean \
  "deps/leap/$lmkey" \
  lean4-src/tests \
  lean4-src/doc/examples \
  lean-tests/inputs \
  verif-elab/comppoly-env/lean-path.txt \
  baseline-run/out \
  | zstd -T4 -1 -q -o "$tmp/core-tests.tar.zst"

# Shard 2: projects (excluding .lake and .git from project checkouts: 30 GB -> 22 MB)
tar -C "$src" --exclude='.lake' --exclude='.git' -cf - \
  "deps/leap/$lmkey" \
  deps/comppoly \
  deps/compstark \
  deps/aeneas \
  verif-elab/comppoly-env \
  verif-elab/compstark-env \
  verif-elab/aeneas-env \
  parse/stock/comppoly/export.jsonl \
  parse/stock/compstark/export.jsonl \
  parse/stock/aeneas/export.jsonl \
  projects/CompPoly \
  projects/CompStark \
  aeneas-lib/backends/lean \
  | zstd -T4 -1 -q -o "$tmp/projects.tar.zst"

printf '%s\n' "$lmkey" > "$tmp/lmkey"
touch "$tmp/.ready"

rm -rf "$dir"
mv "$tmp" "$dir"
trap - EXIT
echo "stateless-archives: gen-$gen ready in $((SECONDS - t0))s (core-tests=$(ls -lh "$dir/core-tests.tar.zst" | awk '{print $5}'), projects=$(ls -lh "$dir/projects.tar.zst" | awk '{print $5}'))" >&2

# Prune archive directories older than gen - 1, and killed packers' temporary ones of those (keep at most 2
# generations on host disk).
for old in "$STATE"/gen-[0-9]*; do
  [ -d "$old" ] || continue
  n=${old##*gen-}
  n=${n%%.tmp.*}
  [[ $n =~ ^[0-9]+$ ]] && [ "$n" -lt $((gen - 1)) ] || continue
  rm -rf "$old" "$STATE/gen-$n.lock"
done

exec {gfd}>&-
exit $?
}
