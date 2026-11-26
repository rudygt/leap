# Lean 4.37.0-rc1 port with incremental fallback

Implementation lives on `port/lean-4.37-rc1`, based on main `3a52be9dd`. See [the port guide](../ports/lean-4.37-rc1/README.md) for the exact status, interface and remaining validation.

The goal is a Mathlib/GRH edit loop that can use Leap where it works and keep moving through stock Lean where it does not. Con-ron and nanoda are separate exported-proof verification options, not source compilers. A checker rejection stops the chain; unsupported input can fall through.

Initial changes pin 4.37rc1, isolate artifact identities, start the new `.olean` v4 framing port, remove the runtime's hardcoded 4.35 libuv path, and add a logged fallback runner. Native closure relocation and the broader runtime/compiler/meta-layer compatibility remain unvalidated. Adapters stay disabled until validated; stock Lake is the initial source-build path.

Coordinate follow-up work around four boundaries: runtime/IR port, LeapMeta API port, regenerated Mathlib inputs, and pinned independent checker adapters. Preserve separate caches and record which modules used stock stand-ins. Do not merge the toolchain bump onto main until remote compile and runtime checks pass.

The user has also requested native Mac iteration with elastic RAM and Metal support. See [the memory design](../ports/lean-4.37-rc1/mac-memory.md) and [Metal plan](../ports/lean-4.37-rc1/metal.md). These additions are designs, not implemented platform/backend support. Metal experiments must use the shared memory budget, preserve CPU fallback and validate the proof trust boundary.
