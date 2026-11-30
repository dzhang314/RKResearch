#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
check() {
  (cd "$1"; printf '%s  %s\n' "$2" SHA256SUMS | sha256sum -c -; sha256sum -c SHA256SUMS)
}
check '../dirk14-m5-disjoint-identity-quintic' 'cf26ec340b6f4a26eab35eb4a6c72ece3de37aaf7e512aa39dbee2bc64ddf3da'
check '../dirk14-m5-disjoint-invariant-quintic-identity' 'fd0fcac07d03ef44b074cd7be46bb3cfec563aef5a46f1fb9681e72a2a915b02'
check '../dirk14-m5-disjoint-affine-inactive-nondivisible' 'ddf5e05405c26a7bdfa912841e8020d1cb67a1ee2a10de9ee90630b9c650b2e9'
check '../dirk14-m4-rank-three-corefree-one-core-no-pole-exclusion' '11fe6f7b44da64693c25e20e1479bff046e63a1c1948c9011bae9b5dc81e2ec6'
python3 -B ../dirk14-m5-disjoint-identity-quintic/replay.py
python3 -B ../dirk14-m5-disjoint-invariant-quintic-identity/replay.py
bash ../dirk14-m5-disjoint-affine-inactive-nondivisible/replay.sh
