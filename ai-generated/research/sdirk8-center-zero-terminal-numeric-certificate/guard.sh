set -euo pipefail
test -r "$GEN"
test -d "$REPO/ai-generated/lean/RKCert/ReviewedNative"
test -r "$FINAL"
test ! -e "$OUT"
test ! -L "$OUT"
printf '%s  %s\n' \
  560bdcf95e043a500026418e1987dd4bd5ed01f0f5f528ba49aeac7694baf604 "$GEN" \
  56b95a1fc71efa1e32a052cbffbc435f583ac3c774edbfefcebdf0447f21a7f7 "$FINAL" |
  /usr/bin/sha256sum --strict --check -
/usr/bin/env -i PATH=/usr/bin:/bin LC_ALL=C \
  /usr/bin/timeout --signal=KILL 10s \
  /bin/bash -c 'set -e; ulimit -v 262144; ulimit -t 10; exec /usr/bin/python3 -I -B "$@"' -- \
  "$GEN" "$REPO" "$FINAL" "$OUT"
