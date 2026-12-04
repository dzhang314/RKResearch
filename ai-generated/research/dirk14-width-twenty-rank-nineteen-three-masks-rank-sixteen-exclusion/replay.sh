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
gate_mode=fast
if [[ "$mode" == direct ]]; then gate_mode=direct; fi
python3 "$root/dirk14-width-twenty-rank-nineteen-three-weighted-masks-exclusion/checks.py" "$mode"
for parent in \
    dirk14-width-twenty-unmarked-three-masks-rank-sixteen-origin-uniform-cut \
    dirk14-width-twenty-unmarked-three-masks-rank-sixteen-origin-mixed-cut
do
    python3 "$root/$parent/gate.py" "$gate_mode"
done
python3 "$here/checks.py" "$mode"
