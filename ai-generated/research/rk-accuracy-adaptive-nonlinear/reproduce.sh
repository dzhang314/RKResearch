#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
prefix=${SUNDIALS_PREFIX:?set SUNDIALS_PREFIX to a binary64 SUNDIALS 7.4.0 installation}
libdir=${SUNDIALS_LIBDIR:-"$prefix/lib"}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cc -O2 -I"$prefix/include" "$here/native.c" -L"$libdir" -Wl,-rpath,"$libdir" \
 -lsundials_arkode -lsundials_nvecserial -lsundials_sunlinsolspgmr -lsundials_core -lm -o "$work/native"
OPENBLAS_NUM_THREADS=1 python "$here/adaptive_panel.py" "$work/native" > "${1:-/dev/stdout}"
OPENBLAS_NUM_THREADS=1 python "$here/adaptive_mpfr.py" "$work/native" > "${2:-/dev/stdout}"
