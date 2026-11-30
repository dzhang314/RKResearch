#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
if [[ ! -v LEAN ]]; then
  LEAN=lean
fi
python3 -B verify_inputs.py
run() {
  local packet="$1" module="$2"
  (
    cd -- "../dirk14-m4-one-one-$packet"
    python3 -B verify_inputs.py
    python3 -B replay.py
    if [[ -n "$module" ]] && command -v "$LEAN" >/dev/null; then
      "$LEAN" -j1 "$module"
    fi
    sha256sum -c SHA256SUMS
  )
}
run invisible-tail M4InvisibleTail.lean
run invisible-late-head-exclusion LateHeadExclusion.lean
run euler-shadow EulerShadow.lean
run first-clean-chronology FirstCleanChronology.lean
run early-heads-tail-kernel TailKernel.lean
for packet in nonzero-first-clean-exclusion zero-first-clean-exclusion; do
  (cd -- "../dirk14-m4-one-one-$packet" &&
    python3 -B verify_inputs.py &&
    sha256sum -c SHA256SUMS)
done
