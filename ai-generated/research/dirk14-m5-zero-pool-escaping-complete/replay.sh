#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python3 -B verify_inputs.py
python3 -B - <<'PY'
from hashlib import sha256
from os import environ,pathsep
from pathlib import Path
import subprocess
here=Path.cwd()
roots=[Path(r).resolve() for r in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)]
rows=dict(r.split("\t") for r in (here/"PINNED.tsv").read_text().splitlines()[1:])
for name in ("dirk14-m5-offgrid-overlap-complete",
             "dirk14-m5-zero-pool-escaping-grid-escape-classification",
             "dirk14-m5-zero-pool-grid-escape-early-theta-exclusion",
             "dirk14-m5-zero-pool-grid-escape-late-theta-exclusion"):
    path=next(r/name for r in roots if (r/name/"SHA256SUMS").is_file()
              and sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==rows[name])
    subprocess.run(["bash","replay.sh"],cwd=path,check=True)
PY
