#!/usr/bin/env bash
# End-to-end fresh hardware / MPFR replay without touching the archived observations.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
(cd "$HERE" && sha256sum -c SHA256SUMS)
DEST="$(mktemp -d "${TMPDIR:-/tmp}/rk-ieee-replay.XXXXXXXX")"
cp "$HERE"/{design.json,models.json,methods.json,analytic-design.json,DESIGN.sha256,EXPECTED.json,common.py,solver.cpp,native.py,enclose.py,energy.py,replay.py,chunks.py,probe_audit.py,analyze.py,analytic.py,compact.py,verify.py} "$DEST/"
cd "$DEST"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
sha256sum -c DESIGN.sha256
python native.py > native.log
python probe_audit.py
# For a compact single-host run use two independent format workers.
python chunks.py 32 > local32.log & P32=$!
python chunks.py 64 > local64.log & P64=$!
wait "$P32"; wait "$P64"
python replay.py 32 --global-mode
python replay.py 64 --global-mode
python analytic.py
python compact.py
python analyze.py --compact
python verify.py
echo "Replayed evidence: $DEST"
