#!/usr/bin/env bash
# The negative controls of check-opaque-mapped.py: each mutation of the stamped kernel's `flat::mapped` must be refused.
# Usage: check-opaque-mapped-control.sh KERNEL_DIR
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kernel=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/src"
python3 "$here/check-opaque-mapped.py" "$kernel"
for mutation in \
  's/(\*self\.0)\.as_ref()/self.0.as_ref().to_vec().leak()/' \
  's/% 8 == 0/% 8 != 1/' \
  's/^\(    pub(crate) fn aligned\)/    pub(crate) fn extra() {}\n\1/'; do
  sed "$mutation" "$kernel/src/flat.rs" > "$work/src/flat.rs"
  if python3 "$here/check-opaque-mapped.py" "$work" >/dev/null 2>&1; then
    echo "check-opaque-mapped accepted a mutated flat::mapped ($mutation)" >&2
    exit 1
  fi
done
echo "check-opaque-mapped-control: 3 mutations of flat::mapped refused"
