#!/usr/bin/env bash
# stateless-run builds the merge in /home/agent/land. Build its first parent on the same VM.
set -euo pipefail
out=$1
tmp=$(mktemp -d)
base=$(git rev-parse HEAD^1)
git worktree add --quiet --detach "$tmp/base" "$base"
toolchain=$(bench/leap-toolchain.sh .)
[[ $toolchain == "$(bench/leap-toolchain.sh "$tmp/base")" ]] || {
  echo "The two revisions require different toolchain data" >&2
  exit 1
}
export LEAP_TOOLCHAIN="$toolchain"
RUSTUP_TOOLCHAIN=$(cd elab && rustup show active-toolchain | cut -d' ' -f1)
export RUSTUP_TOOLCHAIN
(
  cd "$tmp/base/elab"
  cargo build --locked --release -q
  ./native.sh
)
for tree in "$tmp/base" "$PWD"; do
  ln -sf leap-elab "$tree/elab/target/release/leap"
done
# Record CLI smoke and early-cutoff results independently so a failure still gives the contributor measurements.
smoke_ok=0
if bash bench/leap-build/smoke.sh; then
  smoke_ok=1
fi
python3 -B bench/gate/pr-performance.py "$tmp" "$out"
cutoff_ok=0
if bash bench/leap-build/early-cutoff.sh; then
  cutoff_ok=1
fi
if [ "$smoke_ok" = 1 ] && [ "$cutoff_ok" = 1 ]; then
  touch "$out/smoke-passed"
fi
test -f "$out/smoke-passed"
