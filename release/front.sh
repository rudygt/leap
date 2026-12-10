#!/bin/sh
# leap's version-free front: `leap`, and the `lean` and `lake` of the elan toolchain `leap`, under the name it is run as.
# It reads the Lean version of the project it runs in (the `lean-toolchain` of the working directory or the directory
# `-d DIR` names, or of the nearest directory above holding one: `leanprover/lean4:vX.Y.Z`, `vX.Y.Z` or `X.Y.Z`) and runs
# that version's leap toolchain, the newest release installed under $LEAP_HOME/toolchains/VERSION/, installing it first
# (`leap toolchain install VERSION`) when none is. Without a Lean version (no `lean-toolchain`, or one naming `leap`) it
# runs $LEAP_HOME/current, the newest line installed.
set -eu
home=${LEAP_HOME:-$HOME/.leap}
name=${0##*/}
case $name in lean | lake) ;; *) name=leap ;; esac

fail() { echo "leap: $*" >&2; exit 1; }

# The directory whose `lean-toolchain` decides: the `-d DIR` option of `leap` and `lake` (`-dDIR`, `-d=DIR`, `--dir DIR`,
# `--dir=DIR`) before `--` and before an executable's arguments, else the working directory. `leap update` and
# `leap toolchain` are version-free: current's.
dir=.
if [ "$name" != lean ]; then
  command= value=
  for arg in "$@"; do
    if [ -n "$value" ]; then
      [ "$value" = dir ] && dir=$arg
      value=
      continue
    fi
    case $arg in
      --) break ;;
      -d | --dir) value=dir ;;
      -j | --jobs | --log-level | --fail-level) value=other ;;
      -d=*) dir=${arg#-d=} ;;
      --dir=*) dir=${arg#--dir=} ;;
      -d*) dir=${arg#-d} ;;
      -*) ;;
      *)
        [ -n "$command" ] && continue
        command=$arg
        case $name:$command in
          leap:update | leap:self-update | leap:toolchain) exec "$home/current/bin/leap" "$@" ;;
        esac
        case $command in exe | exec | env) break ;; esac
        ;;
    esac
  done
fi

# The Lean version of the nearest `lean-toolchain` at or above DIR; empty for none, or for one naming no version.
version=
d=$(CDPATH= cd "$dir" 2> /dev/null && pwd -P) || d=
while [ -n "$d" ]; do
  if [ -f "$d/lean-toolchain" ]; then
    line=$(head -n 1 "$d/lean-toolchain" | tr -d ' \r\t')
    line=${line#*:}
    line=${line#v}
    case $line in [0-9]*.[0-9]*) version=$line ;; esac
    break
  fi
  [ "$d" = / ] && break
  d=$(dirname "$d")
done

if [ -z "$version" ]; then
  [ -x "$home/current/bin/$name" ] || fail "no leap toolchain installed in $home (run the installer again)"
  exec "$home/current/bin/$name" "$@"
fi

# The newest release installed for VERSION, by its tag.
newest() {
  [ -d "$home/toolchains/$version" ] || return 0
  for t in "$home/toolchains/$version"/*; do
    [ -x "$t/bin/$name" ] || continue
    tag=${t##*/}
    case $tag in
      v[0-9]*) echo "0 $tag" ;;
      [0-9]*.*-[0-9]*.*) echo "1 $tag" ;;
    esac
  done | sort -V | tail -n 1 | cut -d' ' -f2
}
tag=$(newest)
if [ -z "$tag" ]; then
  echo "leap: this project is on Lean $version; installing its leap toolchain" >&2
  # One install at a time (an editor's server and a build may start together): the next finds it installed.
  flock "$home/.toolchain-install.lock" "$home/current/bin/leap" toolchain install "$version" >&2 || exit 1
  tag=$(newest)
  [ -n "$tag" ] || fail "no leap toolchain for Lean $version after installing it"
fi
exec "$home/toolchains/$version/$tag/bin/$name" "$@"
