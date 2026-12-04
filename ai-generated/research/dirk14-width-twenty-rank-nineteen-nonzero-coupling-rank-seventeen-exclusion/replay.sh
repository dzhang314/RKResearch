#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
here="$(cd "$(dirname "$0")" && pwd)"
root="${RK_M5_INPUT_ROOTS:-$(dirname "$here")}"
while IFS=$'\t' read -r hash name; do
    found="$(sha256sum "$root/$name/SHA256SUMS")"
    [[ "${found%% *}" == "$hash" ]]
    (cd "$root/$name" && sha256sum --strict --quiet -c SHA256SUMS)
    printf 'pin %s %s\n' "$name" "$hash"
done < "$here/PINNED.tsv"
mode="${1:-standard}"
for parent in \
    dirk14-width-twenty-forward-invariant-fourth-exclusion \
    dirk14-width-twenty-rank-nineteen-fourth-pure-rank-rank-seventeen-exclusion
do
    python3 "$root/$parent/checks.py" "$mode"
done
python3 "$here/checks.py" "$mode"
