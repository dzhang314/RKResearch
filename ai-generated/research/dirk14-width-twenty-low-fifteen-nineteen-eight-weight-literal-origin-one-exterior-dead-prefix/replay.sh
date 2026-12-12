#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
verifier="${RK_PIN_VERIFIER:-$here/../../tools/verify-inputs-v1.py}"
python3 -B "$verifier" "$here"
native="${RK_LEAN_SOURCE_ROOT:-$here/../../lean}/RKCert/ReviewedNative/DIRKUniform.lean"
printf '%s  %s\n' 'e14383ab43c1cbb965fbe34ea513270dc9711b88fd5d0db301edb850263b2eb7' "$native" | sha256sum --check --status
printf '%s\n' 'Verified native DIRK seven-stage floor source.'
