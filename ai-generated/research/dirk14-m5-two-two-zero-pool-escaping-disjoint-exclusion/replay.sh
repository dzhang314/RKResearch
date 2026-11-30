#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python3 -B verify_inputs.py
python3 -B - <<'PY'
from hashlib import sha256
from os import environ,pathsep
from pathlib import Path
import subprocess,sys
P=dict(line.split("\t") for line in Path("PINNED.tsv").read_text().splitlines()[1:])
name="dirk14-m5-two-two-zero-pool-full-fourth-exclusion"
roots=(Path(r) for r in environ.get("RK_M5_INPUT_ROOTS","..").split(pathsep))
folder=next(r.resolve()/name for r in roots if (r/name/"SHA256SUMS").is_file()
            and sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==P[name])
subprocess.run([sys.executable,"-B","replay.py"],cwd=folder,check=True)
PY
