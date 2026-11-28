#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
generated="$(cd "$here/../.." && pwd)"
q="$(mktemp -d)"
trap 'rm -f "$q/DIRK12LateZeroSeventeenFlagData.lean"; rmdir "$q"' EXIT
python3 -B "$here/generate-integer-flags.py" "$here/tableau17-late-zero.json" "$q"
cmp "$q/DIRK12LateZeroSeventeenFlagData.lean" "$generated/lean/RKCert/ReviewedNative/DIRK12LateZeroSeventeenFlagData.lean"
cd "$generated/lean"
lake build RKCert.ReviewedNative.DIRK12LateZeroLocalPortfolio
lake env lean "$here/native-audit.lean"
