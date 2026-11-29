#!/usr/bin/env bash
set -euo pipefail
d="$(cd -- "$(dirname -- "$0")" && pwd)"
root="$(cd -- "$d/../../.." && pwd)"
leanroot="$root/ai-generated/lean"
cache="$(cd -- "$1" && pwd)"
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
cp -as -- "$cache/RKCert" "$out/"
export LEAN_PATH="$out:$cache:${LEAN_PATH:-}"
lean --version
for m in DIRK11RealMassInterval DIRK11RealMassGuard DIRK11RealMassSigns DIRK11RealLiteralEndpoint; do
    rm -f -- "$out/RKCert/ReviewedNative/$m".{olean,olean.private,olean.server,ir,ir.sig}
    lean -j 1 -M 3500 -R "$leanroot" \
        -o "$out/RKCert/ReviewedNative/$m.olean" \
        "$leanroot/RKCert/ReviewedNative/$m.lean"
done
