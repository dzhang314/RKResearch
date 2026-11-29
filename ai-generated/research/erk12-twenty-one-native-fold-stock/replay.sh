#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
trace=$(realpath "$1")
literal=$(realpath "$2")
mkdir -p "$3"
work=$(realpath "$3")
lit=$(realpath "$4")
head=$(realpath "$5")
export LEAN_PATH="$work:$lit:$head"
lean --version
mkdir -p "$work/generated"
python3 -B "$here/make_fold.py" "$trace" "$literal" "$work/generated"
(cd "$work/generated" && sha256sum -c "$here/generated.sha256")
cd "$here"
lean -o "$work/FoldCore.olean" FoldCore.lean
cd "$work/generated"
for m in RawIndex $(printf 'Raw%02d ' $(seq 0 28)) RawRows RawMass; do
  lean -o "$work/$m.olean" "$m.lean"
  echo "$m verified"
done
cd "$here"
lean -o "$work/FrontInt.olean" FrontInt.lean
