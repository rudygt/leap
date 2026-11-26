#!/bin/bash
# Reuse the compiled host between edit-loop runs. Metal loads the current shader at execution.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cache=${LEAP_METAL_CACHE:-"$here/../../../.port-build/metal"}
mkdir -p "$cache"
clang=$(xcrun --find clang)
sdk=$(xcrun --show-sdk-path)
key=$({
  shasum -a 256 "$here/main.m" "$here/run.sh"
  "$clang" --version
  xcrun --show-sdk-version
  printf '%s\n' "$clang" "$sdk" "${MACOSX_DEPLOYMENT_TARGET:-default}"
  uname -m
} | shasum -a 256 | cut -d ' ' -f 1)
probe="$cache/probe-$key"
if [[ ! -x "$probe" ]]; then
  build=$(mktemp -d "$cache/build.XXXXXXXX")
  trap 'rm -rf "$build"' EXIT
  "$clang" -isysroot "$sdk" -O3 -fobjc-arc -fblocks -Wall -Wextra -Werror \
    "$here/main.m" -framework Foundation -framework Metal -o "$build/probe"
  mv -f "$build/probe" "$probe"
  rmdir "$build"
  trap - EXIT
fi
exec "$probe" "$here/sha256.metal" "$@"
