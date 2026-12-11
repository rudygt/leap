#!/usr/bin/env bash
# stock-deps.sh P: stock's build of project P (strata, veil) on this VM, in /home/agent/stock-builds/P: a writable copy
# of its checkout in the shared data (~/code/leap-scratch/projects/…, with its git directory, without build directories, which the shared data
# does not carry: those projects' builds are in no cache Lake fetches, as Mathlib's are), built with the pinned
# toolchain's `lake build`: its packages and its own modules, where its stock environment (verif-elab/P-env/lean-path.txt)
# reads them. Outside the shared data, so a sync of a new generation keeps it; a build already there is kept and only
# what changed is built again. Run before a part that reads stock's outputs of P (the dependency lane's P-deps,
# validation's files-P).
set -euo pipefail
s=$HOME/code/leap-scratch
case $1 in
  strata) src=$s/projects/Strata ;;
  veil) src=$s/projects/veil ;;
  *) echo "stock-deps.sh strata|veil" >&2; exit 2 ;;
esac
dir=$HOME/stock-builds/$1
mkdir -p "$dir"
rsync -a --delete --chmod=u+w --exclude=.lake/build --exclude='*/.lake/build' "$src/" "$dir/"
cd "$dir"
env -u LEAN_PATH -u LEAN_NUM_THREADS LAKE_ARTIFACT_CACHE=false PATH="$HOME/.elan/bin:$PATH" lake build -q
