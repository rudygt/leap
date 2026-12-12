"""Run each mutation in isolation against the same audited interface baseline."""

import os
import subprocess
import sys
import tempfile
from pathlib import Path

fixtures = Path(__file__).resolve().parent
logs = Path(sys.argv[1])


def check(name, file, expected=()):
    result = subprocess.run(
        ["lean", f"--root={file.parent}", file],
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    (logs / f"{name}.log").write_text(result.stdout)
    errors = [line for line in result.stdout.splitlines() if ": error:" in line]
    if (result.returncode != 0) != bool(expected) or len(errors) != len(expected):
        raise SystemExit(f"{name}: unexpected exit {result.returncode} or errors {errors}")
    for message in expected:
        if not any(message in line for line in errors):
            raise SystemExit(f"{name}: missing expected diagnostic '{message}'")


logs.mkdir(parents=True, exist_ok=True)
original = (fixtures / "AuditFixture.lean").read_text()
manifest_error = "contract manifest changed"
mutations = [
    ("conditional-registry", "#audit_conditional conditionalResult", "#audit_export conditionalResult", manifest_error),
    ("nested-field", "(hRead : Required p)", "(hRead : Required p) (hNatStep : True)", manifest_error),
    ("higher-order-field", "(hChecked : p)", "(hChecked : p) (hExtra : True)", manifest_error),
    ("new-constructor", ": Receipt\n\nstructure", ": Receipt\n  | other (hExtra : True) : Receipt\n\nstructure", manifest_error),
    ("premise-body", "Prop := p", "Prop := p ∧ True", manifest_error),
    ("conclusion-body", ": Prop := True", ": Prop := True ∨ False", manifest_error),
    ("binder-name", "∀ (trace : Nested), Outcome trace", "∀ (tr : Nested), Outcome tr", "binder names"),
    ("binder-mode", "∀ (trace : Nested), Outcome trace", "∀ {trace : Nested}, Outcome trace", "binder names"),
    ("conclusion-type", "∀ (trace : Nested), Outcome trace", "∀ (_trace : Nested), False", "release type changed"),
]
with tempfile.TemporaryDirectory() as work:
    file = Path(work) / "AuditFixture.lean"
    file.write_text(original)
    check("positive", file)
    for name, old, new, diagnostic in mutations:
        if original.count(old) != 1:
            raise SystemExit(f"{name}: expected one mutation site")
        source = original.replace(old, new)
        if diagnostic != manifest_error:
            # Exercise the signature check in isolation.
            source = "\n".join(line for line in source.splitlines() if not line.startswith("#audit_contracts"))
        file.write_text(source)
        check(name, file, [diagnostic])
check("axioms", fixtures / "Axioms.lean", [
    "propositional axiom in the foreign boundary: AuditFixture.unreviewed",
    "AuditFixture.viaForeign uses an unlisted axiom: AuditFixture.unreviewed",
    "AuditFixture.viaHole uses an unlisted axiom: sorryAx",
])


# The statement-file check reads an imported module's declarations from the built environment, so each arm
# compiles its own copy of the fixture module before elaborating the check against the base table.
STATEMENT_DEFS = """namespace StatementFixture

def size : Nat := 1

private def secret : Nat := 2

structure Pair where
  left : Nat
  right : Nat

theorem assembled : True := trivial

theorem other : True := trivial

theorem sound : True := assembled

end StatementFixture
"""

STATEMENT_CHECK = """import ReleaseAudit.StatementCheck
import StatementFixture.Defs

#audit_statement_files "decls.tsv" StatementFixture.sound := StatementFixture.assembled StatementFixture.Defs
"""

statement_error = "statement declarations changed"


def statement_arm(name, defs, check_text, table, expected=()):
    """Elaborate the check over `defs` against `table`; return the table the check wrote."""
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        (root / "StatementFixture").mkdir()
        (root / "StatementFixture/Defs.lean").write_text(defs)
        env = dict(os.environ, LEAN_PATH=os.environ.get("LEAN_PATH", "") + os.pathsep + work)
        built = subprocess.run(
            ["lean", f"--root={root}", "-o", root / "StatementFixture/Defs.olean", root / "StatementFixture/Defs.lean"],
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=env)
        if built.returncode != 0:
            raise SystemExit(f"statement-{name}: fixture module does not build: {built.stdout}")
        (root / "decls.tsv").write_text(table)
        (root / "Check.lean").write_text(check_text)
        result = subprocess.run(["lean", f"--root={root}", root / "Check.lean"], cwd=root, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        (logs / f"statement-{name}.log").write_text(result.stdout)
        errors = [line for line in result.stdout.splitlines() if ": error:" in line]
        if (result.returncode != 0) != bool(expected) or len(errors) != len(expected):
            raise SystemExit(f"statement-{name}: unexpected exit {result.returncode} or errors {errors}")
        for message in expected:
            if not any(message in line for line in errors):
                raise SystemExit(f"statement-{name}: missing expected diagnostic '{message}'")
        written = root / ".lake/build/release-audit/decls.tsv"
        return written.read_text() if written.exists() else ""


# The base table is what the check writes for the unchanged fixture; it must list the reviewed rows.
base = statement_arm("table", STATEMENT_DEFS, STATEMENT_CHECK, "", [statement_error])
for row in ["StatementFixture.Defs\tdef\tStatementFixture.size\tpublic",
            "StatementFixture.Defs\tdef\tStatementFixture.secret\tprivate",
            "StatementFixture.Defs\tfield\tStatementFixture.Pair.left\tpublic",
            "StatementFixture.Defs\ttheorem\tStatementFixture.sound\tpublic"]:
    if row not in base.splitlines():
        raise SystemExit(f"statement-table: missing row {row!r} in {base!r}")
statement_arm("positive", STATEMENT_DEFS, STATEMENT_CHECK, base)
statement_mutations = [
    ("other-proof", "theorem sound : True := assembled", "theorem sound : True := other", "not the forwarding proof"),
    ("renamed", "def size : Nat := 1", "def size' : Nat := 1", statement_error),
    ("unlisted", "def size : Nat := 1", "def size : Nat := 1\n\ndef extra : Nat := 3", statement_error),
    ("internal-name", "def size : Nat := 1", "def size : Nat := 1\n\ntheorem size.proof_1 : True := trivial",
     statement_error),
    ("attribute-kind", "def size : Nat := 1", "@[reducible] def size : Nat := 1", statement_error),
    ("extra-import", "namespace StatementFixture", "import Init.Data.List.Basic\n\nnamespace StatementFixture",
     statement_error),
    ("made-public", "private def secret", "def secret", statement_error),
]
for name, old, new, diagnostic in statement_mutations:
    if STATEMENT_DEFS.count(old) != 1:
        raise SystemExit(f"statement-{name}: expected one mutation site")
    statement_arm(name, STATEMENT_DEFS.replace(old, new), STATEMENT_CHECK, base, [diagnostic])

