#!/usr/bin/env bash
# Required extraction control: verify that the pinned Aeneas binary preserves
# repeated calls both directly to an opaque function and through a transparent
# wrapper (catches regressions like simplify_duplicate_calls).
set -euo pipefail

: "${CHARON:?CHARON must point to the pinned charon binary}"
: "${AENEAS:?AENEAS must point to the pinned aeneas binary}"

work=$(mktemp -d /tmp/leap-two-read-control-XXXXXX)
trap 'rm -rf "$work"' EXIT

mkdir -p "$work/crate/src" "$work/out"
cat > "$work/crate/Cargo.toml" <<'EOF'
[package]
name = "two_read_control"
version = "0.1.0"
edition = "2021"

[lib]
path = "src/lib.rs"
EOF

cat > "$work/crate/src/lib.rs" <<'EOF'
#[inline(never)]
pub fn opaque_read(x: u32) -> u32 {
    x
}

#[inline(never)]
pub fn wrap_read(x: u32) -> u32 {
    opaque_read(x)
}

pub fn two_opaque_reads(x: u32) -> (u32, u32) {
    let a = opaque_read(x);
    let b = opaque_read(x);
    (a, b)
}

pub fn two_wrapped_reads(x: u32) -> (u32, u32) {
    let a = wrap_read(x);
    let b = wrap_read(x);
    (a, b)
}
EOF

llbc="$work/two_read_control.llbc"
(
  cd "$work/crate"
  "$CHARON" cargo --preset=aeneas --no-code-duplication --monomorphize-mut=except-types \
    --rustc-arg=-Cdebug-assertions=no --rustc-arg=-Coverflow-checks=no \
    --opaque=two_read_control::opaque_read \
    --dest-file "$llbc"
)
"$AENEAS" -backend lean -split-files -strict-joins -loops-to-rec -filter-trait-methods -sequential \
  -subdir Control -namespace Control -dest "$work/out" "$llbc"

python3 - "$work/out/Control/Funs.lean" <<'PY'
import pathlib, re, sys

text = pathlib.Path(sys.argv[1]).read_text()
defs = {}
for m in re.finditer(r"(?m)^def\s+([A-Za-z0-9_.]+)\b", text):
    start = m.start()
    name = m.group(1)
    defs[name] = start

ordered = sorted(defs.items(), key=lambda kv: kv[1])
bodies = {}
for idx, (name, start) in enumerate(ordered):
    end = ordered[idx + 1][1] if idx + 1 < len(ordered) else len(text)
    bodies[name] = text[start:end]

errors = []
for fn_name, callee in [
    ("two_opaque_reads", "opaque_read"),
    ("two_wrapped_reads", "wrap_read"),
]:
    if fn_name not in bodies:
        errors.append(f"missing definition {fn_name} in Control/Funs.lean")
        continue
    calls = re.findall(rf"←\s+{re.escape(callee)}\b", bodies[fn_name])
    if len(calls) != 2:
        errors.append(
            f"two-read control failed for {fn_name}: expected 2 monadic calls to {callee}, found {len(calls)}\n"
            + bodies[fn_name].strip()
        )

if errors:
    for err in errors:
        print(err, file=sys.stderr)
    sys.exit(1)

print("Two-read control passed: two_opaque_reads (2 opaque_read calls) and two_wrapped_reads (2 wrap_read calls)")
PY
