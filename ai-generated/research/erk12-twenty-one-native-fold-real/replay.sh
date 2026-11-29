#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
build=$(realpath "$1")
export LEAN_PATH="$build:$2:$3:$4:$5"
lean --version
cd "$here"
lean -o "$build/PhysicalFold.olean" PhysicalFold.lean
lean -o "$build/FrontReal.olean" FrontReal.lean
