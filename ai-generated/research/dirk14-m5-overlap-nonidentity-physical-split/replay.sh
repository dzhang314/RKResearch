#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
check() {
  (cd "$1"; printf '%s  %s\n' "$2" SHA256SUMS | sha256sum -c -; sha256sum -c SHA256SUMS)
}
check ../dirk14-m5-overlap-eight-head-causal-trace bf1b2a077f65153fc60303e74dbf12293e216f59896cca5077fdf27b2cb9a405
check ../dirk14-m5-disjoint-invariant-quintic-clean-reduction 4c20805edc5a6f9a619465e24f3011568c243a5a1d4aa10b132d1a147c01e75d
check ../dirk14-m5-disjoint-simple-active-one-missing-ratio b2b0766199c08f29d2e1a798fae4a9af97ba18b2bcb9950baeea408fd7e831d2
check ../dirk14-m5-disjoint-unerased-two-quadratics 1bdc49b5fb1125f05ff32a8f7d6675b1b0c13392af54d807c8f020c4f6821e8f
bash ../dirk14-m5-disjoint-invariant-quintic-clean-reduction/replay.sh
python3 -B ../dirk14-m5-disjoint-simple-active-one-missing-ratio/replay.py
python3 -B ../dirk14-m5-disjoint-unerased-two-quadratics/replay.py
