#!/usr/bin/env bash
set -euo pipefail
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
for packet in \
  dirk14-m5-disjoint-local-short-fourth \
  dirk14-m5-disjoint-identity-quintic \
  dirk14-m5-disjoint-unerased-two-quadratics \
  dirk14-m5-disjoint-invariant-quintic-constant-remainder \
  dirk14-m5-disjoint-simple-active-one-missing-ratio
do
  printf '\n[%s]\n' "$packet"
  (cd "$here/../$packet" && sha256sum -c SHA256SUMS >/dev/null && python3 -B replay.py)
done
