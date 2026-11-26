#!/usr/bin/env bash
# Run on a worker VM, following its WORKER-RULES.md. No host compilation.
set -euo pipefail
if [ "${LEAP_PORT_REMOTE:-}" != 1 ]; then
  echo 'Run on the designated worker VM with LEAP_PORT_REMOTE=1.' >&2
  exit 2
fi
root=$(cd "$(dirname "$0")/../.." && pwd)
toolchain=$(cat "$root/elab/lean-meta/lean-toolchain")
export CARGO_TARGET_DIR="$root/.port-build/4.37.0-rc1"
export CARGO_INCREMENTAL=1
cd "$root/elab"
# The worker must already have the pinned toolchain installed.
elan run "$toolchain" lean --version
cargo build --release --locked
(cd lean-meta && elan run "$toolchain" lake build)
elan run "$toolchain" bash ./native.sh "$CARGO_TARGET_DIR/release/leap-elab"
cargo test --release --locked --manifest-path lean-rt/Cargo.toml region::tests
cargo test --release --locked artifact::tests
python3 "$root/ports/lean-4.37-rc1/iterate.py" build \
  --project "$root/ports/lean-4.37-rc1/smoke" --timeout 1800
printf 'Build and stock smoke completed; next validate Leap on freshly exported 4.37 inputs.\n'
