#!/bin/sh
set -eu
: "${LEAN:=lean}" "${LEAN_PATH:?supply pinned project, Mathlib, package objects}"
packet=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH= cd -- "$packet/../../lean" && pwd)
out=$(mktemp -d)
mkdir -p "$out/RKCert/ReviewedNative"
for dep in $(printf %s "$LEAN_PATH" | tr ':' ' '); do
 if test -d "$dep/RKCert"; then cp -asn "$dep/RKCert/." "$out/RKCert"; fi
done
export LEAN_PATH="$out:$LEAN_PATH"
while read -r f; do
 find "$out/RKCert/ReviewedNative" -maxdepth 1 -type l -name "$f.*" -delete
 timeout --kill-after=1s 30s "$LEAN" -j1 --root="$root" -o "$out/RKCert/ReviewedNative/$f.olean" "$root/RKCert/ReviewedNative/$f.lean"
done < "$packet/build-order.txt"
cp "$packet/PublicConsumer.lean" "$out/PublicConsumer.lean"
timeout --kill-after=1s 30s "$LEAN" -j1 --root="$out" "$out/PublicConsumer.lean"
