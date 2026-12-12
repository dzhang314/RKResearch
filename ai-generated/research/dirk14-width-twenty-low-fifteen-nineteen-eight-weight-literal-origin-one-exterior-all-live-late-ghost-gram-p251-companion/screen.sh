#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
export RK_PIN_VERIFIER="${RK_PIN_VERIFIER:-$here/../../tools/verify-inputs-v1.py}"
export RK_M5_INPUT_ROOTS="${RK_M5_INPUT_ROOTS:-$(dirname "$here")}"
if [[ "${1:-}" == preflight ]]; then
    shift
    norm="${RK_GRAM_PREFLIGHT_DIR:-$here/../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-late-ghost-gram-p251-preflight}"
    (cd "$norm"; printf "%s  SHA256SUMS\n" 6560a01fa580bf845348a9c51746e7898660dbbb7a1c4eabfe098955eac66425 | sha256sum -c -; sha256sum -c SHA256SUMS)
    bash "$norm/preflight.sh" "$@" | diff -u "$here/preflight.expected.txt" -
    printf "Bounded Gram-only preflight transcript matched.\n"
    exit 0
fi
python3 -B "$RK_PIN_VERIFIER" "$here"
timeout -s KILL 20s python3 -B "$here/screen.py" "$@"
