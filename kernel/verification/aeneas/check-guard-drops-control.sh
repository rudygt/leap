#!/usr/bin/env bash
# The controls of check-guard-drops.py on a crate in the kernel's shape, through Charon as translate.sh runs it: the
# base crate passes, and each mutation is refused with its own reason.
# Usage: check-guard-drops-control.sh, with CHARON set as for translate.sh.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/crate/src"
cat > "$work/crate/Cargo.toml" <<'EOF'
[package]
name = "leap_kernel"
version = "0.0.0"
edition = "2021"

[lib]
path = "src/lib.rs"
EOF
cat > "$work/base.rs" <<'EOF'
use std::sync::{Mutex, MutexGuard};

pub mod storage {
    pub mod page_cache {
        pub fn unlock<T>(guard: std::sync::MutexGuard<'_, T>) {
            drop(guard)
        }
    }
}

pub mod parse {
    pub fn claim_range(queues: &[std::sync::Mutex<(usize, usize)>], worker: usize) -> Option<(usize, usize)> {
        let mut own = queues[worker].lock().unwrap();
        if own.0 < own.1 {
            let s = own.0;
            own.0 += 1;
            return Some((s, s + 1));
        }
        None
    }

    pub fn queues(total: usize) -> Vec<std::sync::Mutex<(usize, usize)>> {
        vec![std::sync::Mutex::new((0, total))]
    }
}

pub fn handed(m: &Mutex<u32>) -> u32 {
    let g = m.lock().unwrap();
    let v = *g;
    storage::page_cache::unlock(g);
    v
}

pub fn poisoned(m: &Mutex<u32>) -> u32 {
    let g = m.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    let v = *g;
    storage::page_cache::unlock(g);
    v
}
EOF

# Run Charon on the crate with `extra` appended to the base (`opaque` = whether the translation keeps claim_range
# opaque), then the gate; its output goes to "$work/out".
gate() {
  local extra=$1 opaque=$2
  { cat "$work/base.rs"; printf '%s\n' "$extra"; } > "$work/crate/src/lib.rs"
  rm -f "$work/main.llbc" "$work/elaborated.llbc"
  local flags=()
  [[ "$opaque" == yes ]] && flags+=(--opaque=leap_kernel::parse::claim_range)
  # A crate Charon cannot translate is an error of the control, never a refusal.
  (cd "$work/crate" && export CARGO_TARGET_DIR="$work/target" &&
    "${CHARON:?}" cargo --preset=aeneas --rustc-arg=-Cdebug-assertions=no --rustc-arg=-Coverflow-checks=no \
      "${flags[@]}" --dest-file "$work/main.llbc" &&
    "$CHARON" cargo --mir elaborated --rustc-arg=-Cdebug-assertions=no --rustc-arg=-Coverflow-checks=no \
      --dest-file "$work/elaborated.llbc") >"$work/charon.log" 2>&1 \
    || { cat "$work/charon.log" >&2; echo "charon failed on the control crate ($extra)" >&2; exit 2; }
  python3 "$here/check-guard-drops.py" "$work/elaborated.llbc" "$work/main.llbc" >"$work/out" 2>&1
}

# A mutation must make the gate fail with `reason` in its output.
refused() {
  local reason=$1 extra=$2 opaque=${3:-yes}
  if gate "$extra" "$opaque"; then
    echo "check-guard-drops accepted a mutated crate: $extra" >&2
    exit 1
  fi
  if ! grep -qF "$reason" "$work/out"; then
    cat "$work/out" >&2
    echo "check-guard-drops refused a mutated crate without '$reason': $extra" >&2
    exit 1
  fi
  echo "refused ($reason): ${extra:-the base crate, claim_range transparent}"
}

gate "" yes || { cat "$work/out" >&2; echo "check-guard-drops refused the base crate" >&2; exit 1; }
refused "scoped: drop of a place that owns a MutexGuard" \
  'pub fn scoped(m: &Mutex<u32>) -> u32 { *m.lock().unwrap() }'
refused "dropped: core::mem::drop of a MutexGuard" \
  'pub fn dropped(m: &Mutex<u32>) { let g = m.lock().unwrap(); drop(g); }'
refused "paired: drop of a place that owns a MutexGuard" \
  'pub fn paired(m: &Mutex<u32>) -> u32 { let pair = (m.lock().unwrap(), 1u32); pair.1 }'
refused "declared types own a MutexGuard: ['leap_kernel::Held']" \
  'pub struct Held<'"'"'a>(pub MutexGuard<'"'"'a, u32>, pub u32); pub fn held(m: &Mutex<u32>) -> u32 { let h = Held(m.lock().unwrap(), 1); h.1 }'
refused "a MutexGuard passed to leap_kernel::consume" \
  'fn consume<T>(_value: T) {} pub fn generic(m: &Mutex<u32>) { consume(m.lock().unwrap()) }'
refused "that ['leap_kernel::peek'] may also call one at" \
  'pub fn peek(q: &Mutex<(usize, usize)>) -> usize { let g = q.lock().unwrap(); let v = g.0; storage::page_cache::unlock(g); v }'
refused "that ['leap_kernel::take'] may also call one at" \
  'pub fn take(q: Mutex<(usize, usize)>) -> usize { q.into_inner().unwrap().0 }'
refused "that ['leap_kernel::reset'] may also call one at" \
  'pub fn reset(q: &mut Mutex<(usize, usize)>) { q.get_mut().unwrap().0 = 0; }'
refused "that ['leap_kernel::poisoned_at'] may also call one at" \
  'fn poisoned_at<T>(m: &Mutex<T>) -> bool { m.is_poisoned() } pub fn poke(q: &Mutex<(usize, usize)>) -> bool { poisoned_at(q) }'
refused "declared types own a MutexGuard: ['leap_kernel::Inner', 'leap_kernel::Outer']" \
  'pub enum Outer<'"'"'a> { Leaf, Node(Box<Inner<'"'"'a>>) } pub enum Inner<'"'"'a> { Guard(MutexGuard<'"'"'a, u32>), Next(Outer<'"'"'a>) } pub fn mutual(m: &Mutex<u32>) -> bool { let o = Outer::Node(Box::new(Inner::Guard(m.lock().unwrap()))); matches!(o, Outer::Leaf) }'
refused "indirect: a MutexGuard passed to an indirect callee" \
  'pub fn indirect(m: &Mutex<u32>, f: fn(MutexGuard<'"'"'_, u32>)) { f(m.lock().unwrap()) }'
refused "other_callback: a MutexGuard passed to core::result::{impl}::unwrap_or_else" \
  'fn relock(e: std::sync::PoisonError<MutexGuard<'"'"'_, u32>>) -> MutexGuard<'"'"'_, u32> { e.into_inner() } pub fn other_callback(m: &Mutex<u32>) -> u32 { let g = m.lock().unwrap_or_else(relock); let v = *g; storage::page_cache::unlock(g); v }'
refused "nested: a MutexGuard passed to core::result::{impl}::unwrap_or_else" \
  'pub fn nested(m: &Mutex<u32>) -> u32 { let f = std::sync::PoisonError::into_inner; let g = m.lock().unwrap_or_else(move |e| f(e)); let v = *g; storage::page_cache::unlock(g); v }'
refused "boxed: a MutexGuard held in a" \
  'pub fn boxed(m: &Mutex<u32>) -> u32 { let b: Box<dyn std::ops::Deref<Target = u32> + '"'"'_> = Box::new(m.lock().unwrap()); **b }'
refused "is not one declaration without a body" "" no
echo "check-guard-drops-control: the base crate passes and 15 mutations are refused with their reasons"
