#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
here="$(cd "$(dirname "$0")" && pwd)"
root="${RK_M5_INPUT_ROOTS:-$(dirname "$here")}"
proof_root="${RK_PROOF_INPUT_ROOTS:-$(cd "$root/.." && pwd)/lower-bounds/proof-dependencies}"
while IFS=$'\t' read -r hash name; do
    found="$(sha256sum "$root/$name/SHA256SUMS")"
    [[ "${found%% *}" == "$hash" ]]
    (cd "$root/$name" && sha256sum --strict --quiet -c SHA256SUMS)
    printf 'pin %s %s\n' "$name" "$hash"
done < "$here/PINNED.tsv"
while IFS=$'\t' read -r hash name; do
    found="$(sha256sum "$proof_root/$name")"
    [[ "${found%% *}" == "$hash" ]]
    printf 'pin proof %s %s\n' "$name" "$hash"
done < "$here/DOC_PINNED.tsv"
python3 "$here/checks.py" "${1:-standard}"
