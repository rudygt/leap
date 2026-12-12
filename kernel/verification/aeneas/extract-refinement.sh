#!/usr/bin/env bash
# Reproduce the Lean 4.36.0-rc2 refinement workspace (`kernel/verification/refinement/`)
# from a stated `kernel/src` commit in one command:
#   1. Populate & patch `kernel/verification/refinement/.lake/aeneas` from
#      `zksecurity/aeneas-pp@2b744668` + `patches/03-aeneas-pp-lean436.patch`.
#   2. Extract the stated `kernel/src` commit with Charon + Aeneas + `normalize-image.py`
#      into `kernel/verification/refinement/generated/Kernel/` and write `Generated.stamp`.
#
# Run on a Boat VM (never on the host). Requires ~7 GB RAM (run one aeneas at a time).
#
# Usage:
#   extract-refinement.sh [--commit=<sha>] [--mode=whole|slice|run3] [--apply-probe-patches] [--setup-only]
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
refinement="$here/../refinement"
gen_dir="$refinement/generated/Kernel"

commit=fd7185ea7f627c08c4ea1aaaf748914cfb017492
mode=whole
apply_probe_patches=0
setup_only=0
aeneas_pp_rev=2b7446685e2406e4b67bd3b9d0e42f3e4ed345cd

while [[ $# -gt 0 ]]; do
  case "$1" in
    --commit=*) commit="${1#--commit=}"; shift ;;
    --commit) commit="$2"; shift 2 ;;
    --mode=*) mode="${1#--mode=}"; shift ;;
    --mode) mode="$2"; shift 2 ;;
    --apply-probe-patches) apply_probe_patches=1; shift ;;
    --setup-only) setup_only=1; shift ;;
    *) echo "extract-refinement.sh: unknown option '$1'" >&2; exit 1 ;;
  esac
done

# 1. Setup patched Aeneas Lean backend (4.36.0-rc2) inside refinement/.lake/aeneas.
aeneas_dst="$refinement/.lake/aeneas"
setup_aeneas_backend() {
  local sentinel="$aeneas_pp_rev + 03-aeneas-pp-lean436.patch + 08-aeneas-pp-chars-next.patch"
  if [[ -f "$aeneas_dst/.patched-436" ]] && [[ "$(cat "$aeneas_dst/.patched-436")" == "$sentinel" ]]; then
    echo "Aeneas 4.36 backend ($aeneas_pp_rev) already present at $aeneas_dst"
    return
  fi
  local prev_build=""
  if [[ -d "$aeneas_dst/.lake/build" ]]; then
    prev_build=$(mktemp -d /tmp/aeneas-prev-build-XXXXXX)
    mv "$aeneas_dst/.lake/build" "$prev_build/build"
  fi
  mkdir -p "$refinement/.lake"
  rm -rf "$aeneas_dst"
  mkdir -p "$aeneas_dst"
  if [[ -d "${AENEAS_BACKEND_SRC:-/home/agent/aeneas-probe/aeneas-backend/backends/lean}" ]]; then
    tar -C "${AENEAS_BACKEND_SRC:-/home/agent/aeneas-probe/aeneas-backend/backends/lean}" --exclude=.lake --exclude=.git -cf - . | tar -C "$aeneas_dst" -xf -
  else
    tmp_clone=$(mktemp -d)
    trap 'rm -rf "$tmp_clone"' RETURN
    git clone --no-checkout https://github.com/zksecurity/aeneas-pp "$tmp_clone"
    git -C "$tmp_clone" checkout "$aeneas_pp_rev"
    tar -C "$tmp_clone/backends/lean" --exclude=.lake --exclude=.git -cf - . | tar -C "$aeneas_dst" -xf -
  fi
  rm -rf "$aeneas_dst/.lake"
  # Apply 5-line Lean 4.36.0-rc2 compatibility patch if not already applied.
  if grep -q 'enumToBitVecSuffix' "$aeneas_dst/AeneasMeta/BvEnumToBitVec.lean"; then
    (cd "$aeneas_dst" && git apply -p3 "$here/patches/03-aeneas-pp-lean436.patch")
  fi
  if grep -q 'opaque core.str.iter.IteratorChars.next' "$aeneas_dst/Aeneas/Std/StringIter.lean"; then
    (cd "$aeneas_dst" && git apply -p3 "$here/patches/08-aeneas-pp-chars-next.patch")
  elif ! grep -q 'def core.str.iter.IteratorChars.next' "$aeneas_dst/Aeneas/Std/StringIter.lean"; then
    echo "extract-refinement.sh: neither the opaque nor the patched Chars::next is in the Aeneas backend" >&2
    exit 1
  fi
  # Align Aeneas's Mathlib/toolchain requirement with Metalean (v4.36.0-rc2).
  sed -i 's|"https://github.com/leanprover-community/mathlib4.git" @ "v4.35.0"|"https://github.com/leanprover-community/mathlib4" @ "v4.36.0-rc2"|' "$aeneas_dst/lakefile.lean"
  printf 'leanprover/lean4:v4.36.0-rc2\n' > "$aeneas_dst/lean-toolchain"
  rm -f "$aeneas_dst/lake-manifest.json"
  # Reuse prebuilt Aeneas 4.36 build cache if present.
  if [[ -n "$prev_build" && -d "$prev_build/build" ]]; then
    mkdir -p "$aeneas_dst/.lake"
    mv "$prev_build/build" "$aeneas_dst/.lake/build"
    rm -rf "$prev_build"
  elif [[ -d "/home/agent/aeneas-probe/lean436-q3/.lake/packages/aeneas/.lake/build" ]]; then
    mkdir -p "$aeneas_dst/.lake"
    cp -a "/home/agent/aeneas-probe/lean436-q3/.lake/packages/aeneas/.lake/build" "$aeneas_dst/.lake/build"
  fi
  echo "$sentinel" > "$aeneas_dst/.patched-436"
  echo "Prepared Aeneas 4.36 backend at $aeneas_dst"
}

setup_aeneas_backend
if [[ "$setup_only" -eq 1 ]]; then
  exit 0
fi

# 2. Locate Charon, Aeneas, and nightly-2026-09-17 toolchain.
export CHARON="${CHARON:-/home/agent/aeneas-probe/bin/charon/bin/charon}"
export AENEAS="${AENEAS:-/home/agent/aeneas-probe/bin/bin/aeneas}"
if [[ -z "${RUST_NIGHTLY_BIN:-}" && -d "/home/agent/aeneas-probe/.rustup/toolchains/nightly-2026-09-17-x86_64-unknown-linux-gnu/bin" ]]; then
  RUST_NIGHTLY_ROOT="/home/agent/aeneas-probe/.rustup/toolchains/nightly-2026-09-17-x86_64-unknown-linux-gnu"
  export PATH="$RUST_NIGHTLY_ROOT/bin:$PATH"
  export LD_LIBRARY_PATH="$RUST_NIGHTLY_ROOT/lib:${LD_LIBRARY_PATH:-}"
  export RUSTUP_HOME="/home/agent/aeneas-probe/.rustup"
  export CARGO_HOME="/home/agent/aeneas-probe/.cargo"
fi

resolved_commit=$(git -C "$repo" rev-parse "$commit")
work=$(mktemp -d /tmp/leap-extract-XXXXXX)
trap 'rm -rf "$work"' EXIT

git -C "$repo" archive "$resolved_commit" kernel | tar -x -C "$work"
patches_desc="none"
if [[ "$apply_probe_patches" -eq 1 ]]; then
  (cd "$work" && git apply "$here/patches/01-rust-unblocking-rewrites.patch")
  (cd "$work" && git apply "$here/patches/02-parse-worker-factoring.patch")
  p1=$(sha256sum "$here/patches/01-rust-unblocking-rewrites.patch" | awk '{print $1}')
  p2=$(sha256sum "$here/patches/02-parse-worker-factoring.patch" | awk '{print $1}')
  patches_desc="01-rust-unblocking-rewrites.patch:${p1} 02-parse-worker-factoring.patch:${p2}"
fi

# Compute source digest of the extracted kernel tree + translation scripts.
src_digest=$(
  cd "$work/kernel"
  {
    find src -name '*.rs' | LC_ALL=C sort | xargs sha256sum
    sha256sum Cargo.toml Cargo.lock
    (cd "$here" && sha256sum translate.sh normalize-image.py)
  } | sha256sum | cut -d' ' -f1
)

export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-/tmp/leap-extract-target}"
out="$work/out"
llbc="$CARGO_TARGET_DIR/kernel-${mode}.llbc"

# Required two-read control: confirm repeated calls (direct opaque and through a transparent wrapper) are preserved.
"$here/check-two-read-control.sh"

KERNEL_DIR="$work/kernel" DEST="$out" LLBC="$llbc" \
  "$here/translate.sh" --mode="$mode" --fix-codegen --keep-templates

mkdir -p "$gen_dir"
cp "$out/Kernel/Types.lean" "$gen_dir/Types.lean"
cp "$out/Kernel/Funs.lean" "$gen_dir/Funs.lean"
# Host-site stand-ins generated from the kernel sources are sealed like the model ones in FunsExternal.lean.
python3 "$here/seal-stand-ins.py" "$gen_dir/Funs.lean" \
  snapshot.pages.decoded_bytes nbe.Store.size storage.page_cache.unlock
cp "$out/Kernel/TypesExternal_Template.lean" "$gen_dir/TypesExternal_Template.lean"
cp "$out/Kernel/FunsExternal_Template.lean" "$gen_dir/FunsExternal_Template.lean"
cp "$here/lean/Kernel/Monotonicity.lean" "$gen_dir/Monotonicity.lean"

# Verify reviewed external interfaces (`TypesExternal.lean`, `FunsExternal.lean`, `models/KernelModel/*`)
# cover every symbol in the fresh raw templates.
python3 "$refinement/scripts/check_external_templates.py"

gen_digest=$("$here/generated-digest.sh" "$gen_dir")
charon_ver=$("$CHARON" version)
aeneas_rev=$("$AENEAS" -version | awk '{print $2}')
lean_tc=$(cat "$refinement/lean-toolchain")

{
  echo "commit $resolved_commit"
  echo "patches $patches_desc"
  echo "mode $mode"
  echo "sources $src_digest"
  echo "translate $(cd "$here" && sha256sum translate.sh | cut -d' ' -f1)"
  echo "generated $gen_digest"
  echo "charon $charon_ver"
  echo "aeneas $aeneas_rev"
  echo "lean $lean_tc"
} > "$gen_dir/Generated.stamp"

echo "Extraction complete:"
cat "$gen_dir/Generated.stamp"
python3 - "$gen_dir" <<'PY'
import pathlib, re, sys
g = pathlib.Path(sys.argv[1])
for name in ("TypesExternal.lean", "FunsExternal.lean"):
    n = len(re.findall(r"(?m)^axiom\b", (g / name).read_text()))
    print(f"external_axioms {name} {n}")
PY

if [[ "$mode" == whole && "$apply_probe_patches" -eq 0 ]]; then
  python3 "$refinement/scripts/check_external_values.py" "$refinement/.lake/build/external-values"
fi
