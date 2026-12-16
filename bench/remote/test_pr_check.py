"""Exercise the host entry point against a local fork-style PR ref and fake CI jobs."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

BENCH = Path(__file__).resolve().parents[1]


def script(path, body):
    path.write_text("#!/usr/bin/env bash\nset -eu\n" + body)
    path.chmod(0o755)


class PrCheck(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        home = Path(tmp.name)
        self.repo = home / "code/leap"
        self.remote = self.repo / "bench/remote"
        gate = self.repo / "bench/gate"
        gate.mkdir(parents=True)
        self.remote.mkdir()
        (home / "code/leap-scratch").mkdir()
        self.statuses = home / "statuses"
        self.env = dict(os.environ, HOME=str(home), PATH=f"{home}:{os.environ['PATH']}", REMOTE_VM="vm",
                        GIT_AUTHOR_NAME="Test", GIT_COMMITTER_NAME="Test", GIT_AUTHOR_EMAIL="test@example.com",
                        GIT_COMMITTER_EMAIL="test@example.com")
        for file in ("remote/pr-check", "gate/pr-performance.py", "performance.py", "span.py"):
            shutil.copy(BENCH / file, self.repo / "bench" / file)
        script(home / "gh", '''
if [[ $2 == --silent ]]; then
  echo "$*" >> "$HOME/statuses"
else
  [[ $2 == repos/zksecurity/leap/pulls/2 ]]
  echo "{\\"state\\":\\"open\\",\\"base\\":{\\"ref\\":\\"main\\"},\\"head\\":{\\"sha\\":\\"$HEAD_SHA\\"}}"
fi
''')
        script(self.remote / "landing-guards.sh", 'test "$(git rev-parse "$2^1")" = "$1"')
        script(self.remote / "remote-run", 'test "$REMOTE_BUILD" = check && test "$(git rev-parse "$REMOTE_COMMIT^2")" = "$HEAD_SHA"')
        script(gate / "gate.sh", '''
mkdir -p "$2"
if [[ $CASE == red ]]; then
  printf '{"revision":"%s","pass":false,"failures":[{"part":"tests","item":"bad.lean"}]}' "$1" > "$2/verdict.json"
  exit 1
fi
printf '{"revision":"%s","pass":true,"failures":[]}' "$1" > "$2/verdict.json"
''')
        script(gate / "stateless-run.sh", '''
out=$8
mkdir -p "$out"
touch "$out/smoke-passed"
[[ $CASE != missing ]] || exit 0
cp "$HOME/samples" "$out/samples.json"
''')
        self.git("init", "-q", "-b", "main")
        self.git("add", ".")
        self.git("commit", "-qm", "base")
        self.base = self.git("rev-parse", "HEAD")
        self.git("remote", "add", "origin", str(self.repo))
        self.head = self.git("commit-tree", "HEAD^{tree}", "-p", self.base, "-m", "change")
        self.git("update-ref", "refs/pull/2/head", self.head)
        self.env["HEAD_SHA"] = self.head

    def git(self, *args):
        return subprocess.check_output(["git", *args], text=True, cwd=self.repo, env=self.env).strip()

    def check(self, case, expected, sha=None):
        data = {"wall": 1000, "memory": 1024}
        row = dict(base=dict(edit=data, warm=data),
                   merge=dict(edit=dict(data, wall=1200 if case == "slow" else 1000), warm=data))
        (self.statuses.parent / "samples").write_text(json.dumps([row] * 4))
        result = subprocess.run([self.remote / "pr-check", "2", sha or self.head], env=dict(self.env, CASE=case),
                                text=True, capture_output=True)
        self.assertEqual(self.git("rev-parse", "main"), self.base)
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        if sha:
            self.assertFalse(self.statuses.exists())
            return
        statuses = self.statuses.read_text().splitlines()
        self.assertEqual(len(statuses), 4, statuses)
        self.assertTrue(all(f"statuses/{self.head}" in line for line in statuses))
        self.assertEqual(sum("state=pending" in line for line in statuses), 2)
        return "\n".join(statuses)

    def test_refuses_unapproved_head(self):
        self.check("stale", 1, self.base)

    def test_green(self):
        self.assertEqual(self.check("green", 0).count("state=success"), 2)

    def test_gate_failure_does_not_hide_performance(self):
        result = self.check("red", 1)
        self.assertIn("tests bad.lean", result)
        self.assertIn("state=success -f context=Leap / CLI", result)

    def test_regression_does_not_fail_correctness(self):
        result = self.check("slow", 1)
        self.assertIn("edit wall +20.0%", result)
        self.assertIn("state=success -f context=Leap / Internal CI", result)
        self.assertIn("state=failure -f context=Leap / CLI", result)

    def test_missing_metrics_cannot_pass(self):
        self.assertIn("state=error -f context=Leap / CLI", self.check("missing", 1))

    def test_conflict_fails_both_checks(self):
        self.git("switch", "-qc", "pr")
        (self.repo / "file").write_text("pr\n")
        self.git("add", "file")
        self.git("commit", "-qm", "pr")
        head = self.git("rev-parse", "HEAD")
        self.git("switch", "-q", "main")
        (self.repo / "file").write_text("main\n")
        self.git("add", "file")
        self.git("commit", "-qm", "main")
        self.git("update-ref", "refs/pull/2/head", head)
        result = subprocess.run([self.remote / "pr-check", "2", head], env=dict(self.env, HEAD_SHA=head), text=True,
                                capture_output=True)
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        statuses = self.statuses.read_text().splitlines()
        self.assertEqual(len(statuses), 2, statuses)
        self.assertTrue(all(f"statuses/{head}" in s and "state=failure" in s and "Conflicts" in s for s in statuses))


if __name__ == "__main__":
    unittest.main()
