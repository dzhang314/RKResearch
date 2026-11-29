#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/../erk12-twenty-one-native-root" && pwd)
work=$(realpath "$1")
export LEAN_PATH="$work:$2:$3"
lean --version # pinned Lean 4.36.0 on PATH
lean -o "$work/RealRoot.olean" "$root/RealRoot.lean"
for m in Physical EvenPhysical NextBush; do lean -o "$work/$m.olean" "$here/$m.lean"; done
