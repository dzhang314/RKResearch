#!/bin/sh
set -eu
cd "$(dirname "$0")"
base=$1
mkdir -p ready
for k in 4.34.1 4.35.0 4.36.0 4.37.0-rc1; do
 mkdir -p "ready/$k"
 export LEAN_PATH="$PWD/ready/$k"
 lean="$base/lean-$k-linux/bin/lean"
 for m in HornerCore Congruence RootData; do
   "$lean" -o "$LEAN_PATH/$m.olean" "$m.lean"
 done
 echo "PASS $k"
done
