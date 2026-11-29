#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
build=$(realpath "$1")
core=$(realpath "$2")
export LEAN_PATH="$build:$core"
lean --version
cd "$here"
for m in SourceBudget Catalogue HeadReplay FieldRead; do
  lean -o "$build/$m.olean" "$m.lean"
done
