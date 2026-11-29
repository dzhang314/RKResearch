#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/../erk12-twenty-one-native-root" && pwd)
stock=$(realpath "$1")
literal=$(realpath "$2")
version=$3
work=$(realpath -m "$4")
mkdir -p "$work/generated"
python3 -B "$here/make_literal_ingress.py" "$literal" "$work/generated"
python3 -B "$here/make_scalar.py" "$literal" "$work/generated/MomentData.lean"
(cd "$work/generated"; sha256sum -c "$here/generated.sha256")
export LEAN_PATH="$work"
lean="$stock/lean-$version-linux/bin/lean"
for m in HornerCore Congruence RootData; do "$lean" -o "$work/$m.olean" "$root/$m.lean"; done
for m in LiteralCore ScalarCore; do "$lean" -o "$work/$m.olean" "$here/$m.lean"; done
for m in ClockData Weights $(seq -w 0 20 | sed 's/^/Row/') Rows MomentData; do
  "$lean" -o "$work/$m.olean" "$work/generated/$m.lean"
done
printf 'PASS stock %s\n' "$version"
