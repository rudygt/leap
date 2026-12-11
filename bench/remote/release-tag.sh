#!/usr/bin/env bash
# bench/remote/release-tag.sh TAG VM: release TAG of leap: release/build.sh on TAG's commit (a worktree of it, with the
# release/ of TAG's line beside its sources as .release/), run on the Boat VM VM (remote-run's REMOTE_VM) over the shared
# data's artifact toolchain set of TAG's LeapMeta, then release/cache.sh (its binary cache) on a pool xlarge, into
# ~/artifacts/leap-releases/TAG, then release/publish.sh into the release site's web root (~/sites/leap-release/current),
# then release/footprint.sh on a pool VM (the published release installed and a Mathlib project built from its cache)
# into the web root's footprint.json, whose sizes release/site.sh writes into the site's README.
# TAG (`<Lean version>-0.<n>`) is a commit with a clean nightly that passed the CI, on its Lean version's line: main for
# main's Lean version, the frozen branch `lean-X.Y` for an earlier one, over that version's shared-data series. Trying
# the published release (dogfooding) informs the next one.
# What changed for users since the line's last release is the `## Unreleased` section of release/CHANGELOG.md on the
# line's branch: this step renames it to `## TAG` and pushes that to the branch before building (a rerun finds `## TAG`
# there already). The site's changelog is main's: a tag of an earlier line gets its section there too, above the
# releases before it.
set -euo pipefail
tag=$1 vm=$2
repo=$(cd "$(dirname "$0")/../.." && pwd)
git -C "$repo" fetch -q origin
git -C "$repo" merge -q --ff-only origin/main
revision=$(git -C "$repo" rev-parse "$tag^{commit}")
lean_of() { git -C "$repo" show "$1:elab/lean-meta/lean-toolchain" | sed -n 's/.*:v\([0-9]*\.[0-9]*\)\..*/\1/p'; }
lean=$(lean_of "$revision")
[ "${tag%%-*}" = "$lean" ] || { echo "release-tag.sh: $tag is on Lean $lean, not ${tag%%-*}" >&2; exit 1; }
branch=main
[ "$lean" = "$(lean_of origin/main)" ] || branch=lean-$lean
notes=$HOME/scratch/release-notes-$tag
git -C "$repo" worktree add -q --detach "$notes" "origin/$branch"
trap 'git -C "$repo" worktree remove --force "$notes"' EXIT
if ! grep -qx "## $tag" "$notes/release/CHANGELOG.md"; then
  grep -qx '## Unreleased' "$notes/release/CHANGELOG.md" ||
    { echo "release-tag.sh: release/CHANGELOG.md on $branch has no ## Unreleased section: write what changed for users there first" >&2; exit 1; }
  sed -i "s/^## Unreleased\$/## $tag/" "$notes/release/CHANGELOG.md"
  git -C "$notes" commit -q -m "release/CHANGELOG.md: $tag" release/CHANGELOG.md
  git -C "$notes" push -q origin "HEAD:$branch"
fi
if [ "$branch" != main ] && ! git -C "$repo" show origin/main:release/CHANGELOG.md | grep -qx "## $tag"; then
  section=$(awk -v h="## $tag" '$0 == h { on = 1; print; next } on && /^## / { exit } on' "$notes/release/CHANGELOG.md")
  git -C "$notes" checkout -q --detach origin/main
  # Above the first released section: past main's `## Unreleased`, whose changes are not released yet.
  python3 - "$notes/release/CHANGELOG.md" "$section" <<'PY'
import sys
path, section = sys.argv[1], sys.argv[2].rstrip('\n')
lines = open(path).read().split('\n')
at = next(i for i, l in enumerate(lines) if l.startswith('## ') and l != '## Unreleased')
lines[at:at] = section.split('\n') + ['']
open(path, 'w').write('\n'.join(lines))
PY
  git -C "$notes" commit -q -m "release/CHANGELOG.md: $tag" release/CHANGELOG.md
  git -C "$notes" push -q origin HEAD:main
  git -C "$repo" fetch -q origin main
  git -C "$repo" merge -q --ff-only origin/main
fi
key=$(python3 -B "$repo/bench/remote/leapmeta-key.py" dir "$revision")
source "$repo/bench/remote/lib.sh"
# The shared data of TAG's Lean version.
shared_series "$repo" "$revision"
generation=$(shared_generation)
[ -s "$GENERATIONS/$generation/deps/leap/$key/format" ] ||
  { echo "release-tag.sh: shared data generation $generation has no toolchain set deps/leap/$key for $tag" >&2; exit 1; }
tree=$HOME/scratch/release-$tag
dist=$HOME/artifacts/leap-releases/$tag
[ ! -e "$dist" ] || { echo "release-tag.sh: $dist exists" >&2; exit 1; }
git -C "$repo" worktree add -q --detach "$tree" "$revision"
trap 'git -C "$repo" worktree remove --force "$notes"; git -C "$repo" worktree remove --force "$tree"' EXIT
# The release scripts of TAG's line, untracked beside TAG's sources (TAG may have release/ of its own): its build, the
# workspaces of its binary cache and of its footprint are its Lean version's.
git -C "$repo" fetch -q origin "$branch"
mkdir -p "$tree/.release-line"
git -C "$repo" archive "origin/$branch" release | tar -x -C "$tree/.release-line"
mv "$tree/.release-line/release" "$tree/.release"
rmdir "$tree/.release-line"
(cd "$tree" && REMOTE_VM=$vm "$repo/bench/remote/remote-run" bash .release/build.sh "$tag" . \
  "$HOME/code/leap-scratch/deps/leap/$key" "$tree/dist")
# The release's binary cache: its workspaces built on a pool xlarge (network, room and cores for Mathlib).
(cd "$tree" && env -u REMOTE_VM REMOTE_TYPE=xlarge "$repo/bench/remote/remote-run" bash .release/cache.sh "$tree/dist")
[ "$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["revision"])' "$tree/dist/metadata.json")" = "$revision" ]
mkdir -p "$(dirname "$dist")"
mv "$tree/dist" "$dist"
site=$HOME/sites/leap-release/current
bash "$repo/release/publish.sh" "$dist" "$site"
(cd "$tree" && env -u REMOTE_VM "$repo/bench/remote/remote-run" bash .release/footprint.sh https://leap.mitscha-baude.at "$tag") \
  > "$dist/footprint.json"
python3 -c 'import json, sys; assert json.load(open(sys.argv[1]))["tag"] == sys.argv[2]' "$dist/footprint.json" "$tag"
cp "$dist/footprint.json" "$site/footprint.json.tmp" && chmod 644 "$site/footprint.json.tmp" &&
  mv "$site/footprint.json.tmp" "$site/footprint.json"
bash "$repo/release/site.sh" "$site"
