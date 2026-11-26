# Lean 4.37.0-rc1 port with incremental fallback

Implementation lives on `port/lean-4.37-rc1`, based on main `3a52be9dd`. See [the port guide](../ports/lean-4.37-rc1/README.md) for the exact status, interface and remaining validation.

The goal is a Mathlib/GRH edit loop that can use Leap where it works and keep moving through stock Lean where it does not. Con-ron and nanoda are separate exported-proof verification options, not source compilers. A checker rejection stops the chain; unsupported input can fall through.

The port pins the runtime and versioned artifacts to 4.37rc1. Source builds use stock Lake by default. The smoke configuration exercises all three proof checkers and falls through to con-ron when Leap is unavailable. Open work includes serialized native closures, direct Leap source builds over fresh Mathlib inputs, and warm-edit measurements.

The Mac branch now builds LeapMeta and the Rust binaries on Apple Silicon. Stock Lake builds the smoke development under a configurable thread limit, and the native kernel replays its exported theorem closures. An experimental Metal shader reproduces CPU artifact fingerprints. Parallel CPU hashing was faster for this operation on the M4 Pro. See the [port guide](../ports/lean-4.37-rc1/README.md) and [Metal measurements](../ports/lean-4.37-rc1/metal-probe/README.md).
