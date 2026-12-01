#!/bin/sh
# LEAN_PATH must expose complete already-built native project and pinned Mathlib.
set -eu
: "${LEAN:=lean}" "${LEAN_PATH:?supply the pinned project and Mathlib object path}"
root=$(CDPATH= cd -- "$(dirname -- "$0")/../../lean" && pwd)
out=$(mktemp -d)
# Lean chooses the first matching root namespace, so make a coherent read-only overlay.
mkdir -p "$out/RKCert/ReviewedNative"
for dep in $(printf %s "$LEAN_PATH" | tr ':' ' '); do
 if test -d "$dep/RKCert"; then cp -asn "$dep/RKCert/." "$out/RKCert"; fi
done
find "$out/RKCert/ReviewedNative" -maxdepth 1 -type l -name 'ScalarWordMoments.*' -delete
export LEAN_PATH="$out:$LEAN_PATH"
"$LEAN" -j1 --root="$root" -o "$out/RKCert/ReviewedNative/ScalarWordMoments.olean" "$root/RKCert/ReviewedNative/ScalarWordMoments.lean"
cp "$(dirname -- "$0")/PublicConsumer.lean" "$out/PublicConsumer.lean"
"$LEAN" -j1 --root="$out" "$out/PublicConsumer.lean"
