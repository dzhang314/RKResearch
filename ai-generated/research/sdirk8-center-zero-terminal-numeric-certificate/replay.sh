#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here"
sha256sum -c SHA256SUMS
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
export REPO="$(cd "$here/../../.." && pwd)" GEN="$here/generate.py"
export FINAL="$REPO/ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveVerticalCenter0TerminalFactorization.lean" OUT="$tmp/out"
bash "$here/guard.sh" > "$tmp/output"
tail -n 1 "$tmp/output" | diff -u "$here/expected.txt" -
cmp "$OUT/receipt.json" "$here/receipt.json"
printf '%s  %s\n' f0516d22d17856a026dff4a794725c73bb71086db45b047e15a21013057e3310 "$OUT/SDIRK8CleanOpeningArchiveVerticalCenter0TerminalCertificateData.lean" | sha256sum -c -
