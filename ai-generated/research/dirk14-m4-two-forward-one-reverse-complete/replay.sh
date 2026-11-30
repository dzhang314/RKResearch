#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python3 -B verify_inputs.py
(
  cd ../dirk14-m4-two-forward-one-reverse-invisible-tail
  python3 -B verify_inputs.py
  sha256sum -c SHA256SUMS
)
(
  cd ../dirk14-m4-two-forward-one-reverse-single-class-shadow
  bash replay.sh
  sha256sum -c SHA256SUMS
)
for dep in dirk14-m4-one-one-first-clean-chronology dirk14-m4-one-one-early-heads-tail-kernel; do
  (
    cd "../$dep"
    python3 -B verify_inputs.py
    python3 -B replay.py
    sha256sum -c SHA256SUMS
  )
done
