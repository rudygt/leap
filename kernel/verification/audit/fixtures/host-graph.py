#!/usr/bin/env python3
"""Check that the host graph finds external calls within their declaring body."""
from pathlib import Path
import runpy

aeneas = Path(__file__).resolve().parents[2] / "aeneas"
external_models = runpy.run_path(str(aeneas / "gen-host-graph.py"))["external_models"]

models = external_models("""\
/-- The modeled I/O error constructor. -/
axiom snapshot.thaw.otherError : Str → core.io.error.Error

noncomputable def snapshot.thaw.refused (message : Str) : Result core.io.error.Error :=
  ok (snapshot.thaw.otherError message)

axiom alloc.sync.Arc.ptr_eq {T A : Type} : alloc.sync.Arc T → alloc.sync.Arc T → Result Bool

def plain : Bool := true

noncomputable def compareImages (a b : alloc.sync.Arc flat.Image) : Result Bool :=
  alloc.sync.Arc.ptr_eq alloc.alloc.Global a b
""")
if set(models) != {"compareImages"}:
    raise SystemExit(f"expected only the definition that calls the host operation, found {sorted(models)}")
print("external model edges stay within their declarations")

gen = runpy.run_path(str(aeneas / "gen-host-graph.py"))
bodies = gen["declarations"]()
gen["check_site_functions"](bodies)

def expect_refused(label, mutated):
    try:
        gen["check_site_functions"](mutated)
    except ValueError:
        return
    raise SystemExit(f"check_site_functions accepted {label}")

# Extra idle Mutex::new creation site must be refused.
extra_idle = dict(bodies)
extra_idle["parse.checkers.extra_pool"] = (
    "noncomputable def parse.checkers.extra_pool : Result Unit := "
    "do let _ ← std.sync.poison.mutex.Mutex.new (alloc.vec.Vec.new parse.checkers.Thread); ok ()"
)
expect_refused("extra idle Mutex::new site", extra_idle)

# Extra caller of parse.checkers.Pool.new outside CHECKERS must be refused.
extra_caller = dict(bodies)
extra_caller["parse.checkers.other_static"] = (
    "noncomputable def parse.checkers.other_static : Result parse.checkers.Pool := "
    "parse.checkers.Pool.new"
)
expect_refused("second parse.checkers.Pool.new caller", extra_caller)

# Altered CHECKERS static body must be refused.
bad_static = dict(bodies)
bad_static["parse.checkers.CHECKERS"] = "def parse.checkers.CHECKERS : Result Unit := ok ()"
expect_refused("altered parse.checkers.CHECKERS body", bad_static)

print("Mutex::new and CHECKERS site checks fail closed on extra creations")
