#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python3 -B verify_inputs.py
python3 -B - <<'PY'
from hashlib import sha256
from os import environ,pathsep
from pathlib import Path
from runpy import run_path
P=Path("PINNED.tsv").read_text().splitlines()
byname=dict(line.split("\t") for line in P[1:])
roots=tuple(Path(p).resolve() for p in environ.get("RK_M5_INPUT_ROOTS","..").split(pathsep))
for name in (
    "dirk14-m4-rank-three-fifth-ingress",
    "dirk14-m4-zero-pooled-reverse-head",
    "dirk14-m4-zero-pool-clean-chronology",
    "dirk14-m4-rank-three-zero-pool-fifth-exclusion",
):
    expected=byname[name]
    here=next(r/name for r in roots if (r/name/"SHA256SUMS").is_file()
              and sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==expected)
    print(name,flush=True)
    run_path(str(here/"replay.py"),run_name="__main__")
PY
