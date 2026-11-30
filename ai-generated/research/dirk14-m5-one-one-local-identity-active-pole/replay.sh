#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
check() {
  (cd "$1"; printf '%s  %s\n' "$2" SHA256SUMS | sha256sum -c -; sha256sum -c SHA256SUMS)
}
check '../dirk14-m5-one-one-local-identity-no-active-pole' '826db36b6152b7eb7cc5f2bcec582e628c101a16dbf6218d385f294593aa2eee'
check '../dirk14-m5-disjoint-simple-active-identity' '7d1e4e9119c9b6225e7808d27d667ef5fa6aac778b6830738159bdcce2452089'
check '../dirk14-m5-overlap-eight-head-causal-trace' 'bf1b2a077f65153fc60303e74dbf12293e216f59896cca5077fdf27b2cb9a405'
python3 -B ../dirk14-m5-disjoint-simple-active-identity/replay.py
