#!/usr/bin/env bash
# Check the Apple Silicon IR interpreter against a fresh stock compilation.
set -euo pipefail
port=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$port/../.." && pwd)
if [[ $(uname -sm) != "Darwin arm64" ]]; then
  echo "validate-mac-runtime requires macOS on Apple Silicon" >&2
  exit 2
fi
pin=$(cat "$root/elab/lean-meta/lean-toolchain")
lean=(elan run "$pin" lean)
target=${CARGO_TARGET_DIR:-"$root/.port-build/mac"}
mkdir -p "$target"
target=$(cd "$target" && pwd)
cargo build --locked --manifest-path "$root/elab/lean-rt/Cargo.toml" --bin lean-rt --target-dir "$target"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$port/smoke/MacIRSmoke.lean" "$work/"
cd "$work"
"${lean[@]}" -o MacIRSmoke.olean MacIRSmoke.lean
lib=$("${lean[@]}" --print-libdir)
for pair in '0 17' '5 14'; do
  read -r input expected <<< "$pair"
  actual=$("$target/debug/lean-rt" run "$PWD:$lib" MacIRSmoke -- portArithmetic "$input")
  if [[ $actual != "$expected" ]]; then
    echo "portArithmetic $input returned $actual, expected $expected" >&2
    exit 1
  fi
  echo "portArithmetic $input = $actual"
done
