#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
generated="$(cd "$here"/../.. && pwd)"
tmp="$(mktemp -d)"
trap 'rm -f "$tmp/DIRK12RationalEighteenCompanionFlagData.lean"; rmdir "$tmp"' EXIT
(cd "$here"; sha256sum -c companion-tableau-source.sha256)
python3 -B "$here/generate-companion-flags.py" "$here/tableau18-companion.json" "$tmp"
cmp "$tmp/DIRK12RationalEighteenCompanionFlagData.lean" \
  "$generated/lean/RKCert/ReviewedNative/DIRK12RationalEighteenCompanionFlagData.lean"
cd "$generated/lean"
while IFS= read -r module; do
  lake build "$module"
done < "$here/portfolio-native-modules.txt"
lake env lean "$here/companion-native-audit.lean"
lake env lean "$here/portfolio-native-audit.lean"
