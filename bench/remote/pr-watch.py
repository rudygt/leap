#!/usr/bin/env python3
"""pr-watch.py: start the pull-request checks (bench/remote/pr-check) of each open PR to main, not a draft, whose head
branch is zksecurity/leap's own (not a fork's) and whose head commit was authored or pushed by mitschabaude-bot or a
member of the zksecurity organization, once per head commit: a commit with either check's status, or that this host
submitted (R/pr-watch/SHA), is not checked again. A newer head of a PR cancels the PR's running check of an older one,
whose statuses then name the newer head. A draft runs no checks: marking it ready for review starts them at its head. A
fork's PR, or a commit no member authored or pushed, waits for a maintainer to review it and run pr-check. The compile
check runs on PR_VM, and each check's end is an event in infra's thread. Run each minute by watch-main.sh (duty_minute),
while ~/code/leap's checkout is on origin/main's history, as pr-check needs."""
import json
import os
from pathlib import Path
import subprocess

REPO = "zksecurity/leap"
ORG = "zksecurity"
BOT = "mitschabaude-bot"
CONTEXTS = ("Leap / Internal CI", "Leap / CLI smoke and performance")
# The VM the checks' compile check runs on (pr-check's REMOTE_VM): no worker's own.
PR_VM = "bx_sz236e6j"
ROOT = Path.home() / "code/leap"
R = Path.home() / "code/leap-scratch/remote"
SUBMITTED = R / "pr-watch"


def gh(*args):
    return json.loads(subprocess.check_output(["gh", "api", *args], timeout=60))


member_cache = {}


def trusted(login):
    """Whether LOGIN is mitschabaude-bot or a member of the zksecurity organization."""
    if not login:
        return False
    if login not in member_cache:
        member_cache[login] = login == BOT or subprocess.run(
            ["gh", "api", "--silent", f"orgs/{ORG}/members/{login}"], capture_output=True, timeout=60).returncode == 0
    return member_cache[login]


def eligible(pr):
    """Whether PR's head commit was authored or pushed by a trusted login (trusted)."""
    sha, branch = pr["head"]["sha"], pr["head"]["ref"]
    commit = gh(f"repos/{REPO}/commits/{sha}")
    if trusted((commit.get("author") or {}).get("login")):
        return True
    pushes = gh(f"repos/{REPO}/activity?ref=refs/heads/{branch}&activity_type=push&per_page=30")
    return any(p.get("after") == sha and trusted((p.get("actor") or {}).get("login")) for p in pushes)


def running_checks(number):
    """{job id: head SHA} of the pr-check jobs of PR NUMBER that have not ended (remote-job's job directories)."""
    found = {}
    for job in (R / "jobs").iterdir():
        if (job / "exit").exists() or (job / "cancelled").exists():
            continue
        try:
            kind, argv = (job / "kind").read_text().strip(), (job / "argv").read_text().split("\0")
        except OSError:
            continue
        if kind == "pr-check" and argv[0] == str(number):
            found[job.name] = argv[1]
    return found


def status(sha, context, state, description):
    subprocess.run(["gh", "api", "--silent", f"repos/{REPO}/statuses/{sha}", "-f", f"state={state}",
                    "-f", f"context={context}", "-f", "description=" + description[:140]], check=True, timeout=60)


def main():
    if subprocess.call(["git", "-C", str(ROOT), "merge-base", "--is-ancestor", "HEAD", "origin/main"]):
        return
    SUBMITTED.mkdir(exist_ok=True)
    infra = (R / "kernel-audit/infra").read_text().strip()
    for pr in gh(f"repos/{REPO}/pulls?state=open&base=main&per_page=100"):
        if pr.get("draft") or (pr["head"].get("repo") or {}).get("full_name") != REPO:
            continue
        number, sha = pr["number"], pr["head"]["sha"]
        if (SUBMITTED / sha).exists():
            continue
        if {s["context"] for s in gh(f"repos/{REPO}/commits/{sha}/statuses?per_page=100")} & set(CONTEXTS):
            continue
        if not eligible(pr):
            continue
        jobs = running_checks(number)
        if sha in jobs.values():
            continue
        for job, old in jobs.items():
            # A job that ended meanwhile reported its own result.
            if subprocess.call([str(ROOT / "bench/remote/pr-check"), "cancel", job]):
                continue
            for context in CONTEXTS:
                status(old, context, "error", f"Superseded by {sha[:12]}, the PR's newer head")
            print(f"PR #{number}: cancelled the check of {old[:12]} (job {job}) for {sha[:12]}", flush=True)
        (SUBMITTED / sha).write_text(f"{number}\n")
        subprocess.run([str(ROOT / "bench/remote/pr-check"), "submit", str(number), sha], check=True, cwd=ROOT,
                       env=dict(os.environ, REMOTE_VM=PR_VM, T3CODE_THREAD_ID=infra))
        print(f"PR #{number}: submitted the checks of {sha[:12]}", flush=True)


if __name__ == "__main__":
    main()
