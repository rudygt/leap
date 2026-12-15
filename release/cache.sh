#!/usr/bin/env bash
# release/cache.sh DIST: the binary cache of the release that release/build.sh made in DIST, into DIST/cache: each
# workspace of release/cache-workspaces.txt built cold with the release, in a HOME of its own (an empty ~/.cache/leap),
# then its dependency modules' cache entries packed (`leap cache pack`) as DIST/cache/FORMAT/KEY.tar.zst with its
# .sha256. A key serves this release's binary only. Needs network (the workspaces' packages are cloned) and room for
# the builds. The extracted release passes release/smoke.sh first, or nothing is built and the release stops there.
set -euo pipefail
dist=$(realpath "$1")
here=$(cd "$(dirname "$0")" && pwd)
tag=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["tag"])' "$dist/metadata.json")
name=leap-$tag-linux-x86_64
# The release's Lean version, from its metadata.
toolchain=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["toolchain"].replace("/", "--").replace(":", "---"))' "$dist/metadata.json")
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
tar -C "$work" -xzf "$dist/$name.tar.gz"
# The extracted release compiles and loads native code on its own tools before anything is built with it.
bash "$here/smoke.sh" "$work/$name"
leap=$work/$name/bin/leap
export HOME=$work/home
mkdir -p "$HOME/.cache/leap/toolchains" "$dist/cache"
ln -s "$work/$name/toolchain" "$HOME/.cache/leap/toolchains/$toolchain"
grep -v '^#' "$here/cache-workspaces.txt" | while read -r workspace source; do
  [ -n "$workspace" ] || continue
  dir=$work/workspaces/$workspace
  case $source in
    *@*) git clone -q "${source%@*}" "$dir" && git -C "$dir" checkout -q --detach "${source##*@}" ;;
    *) mkdir -p "$dir" && cp -r "$here/$source/." "$dir/" ;;
  esac
  start=$SECONDS
  # A workspace that does not build has no cache in this release (its users build its dependencies themselves).
  if ! (cd "$dir" && "$leap" build) > "$dist/cache-$workspace.log" 2>&1; then
    echo "release/cache.sh: $workspace did not build, no cache for it (see cache-$workspace.log)" >&2
    rm -rf "$dir"
    continue
  fi
  # A binary without `leap cache` (before the binary cache) packs nothing: its release has no cache.
  if ! (cd "$dir" && "$leap" cache pack "$dist/cache") >> "$dist/cache-$workspace.log" 2>&1; then
    echo "release/cache.sh: packing $workspace failed, no cache for it (see cache-$workspace.log)" >&2
    rm -rf "$dir"
    continue
  fi
  echo "release/cache.sh: $workspace built in $((SECONDS - start)) s, packed: $(cd "$dir" && "$leap" cache key)"
  rm -rf "$dir"
done
du -sh "$dist/cache"/*/ 2>/dev/null
