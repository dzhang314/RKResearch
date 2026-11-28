#!/usr/bin/env bash
# Use the pinned ai-generated/lean toolchain and its matched Mathlib cache.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
generated="$(cd "$here"/../.. && pwd)"
tmp="$(mktemp -d)"
stem=DIRK12RationalBooleSeventeenFlag
name="$stem"Data.lean
trap 'rm -f "$tmp/$name"; rmdir "$tmp"' EXIT
python3 -B "$here/generate-integer-flags.py" "$here/tableau17.json" "$tmp"
python3 -B - "$tmp/$name" "$generated/lean/RKCert/ReviewedNative/$stem.lean" <<'PY'
from pathlib import Path
import sys
generated,canonical=(Path(q).read_text() for q in sys.argv[1:])
want=generated.split('@[expose] public section',1)[1].strip()
got=canonical.split('-- BEGIN GENERATED LITERAL DATA',1)[1].split('-- END GENERATED LITERAL DATA',1)[0].strip()
assert want==got, 'the scaled Lean tableau / flags do not reproduce byte-for-byte'
print('Scaled Lean literal and flags: byte-identical.')
PY
cd "$generated/lean"
while IFS= read -r module; do
  lake build "$module"
done < "$here/native-modules.txt"
lake env lean "$here/native-audit.lean"
