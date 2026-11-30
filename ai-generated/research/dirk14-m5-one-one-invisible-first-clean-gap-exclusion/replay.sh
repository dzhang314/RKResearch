#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python3 -B verify_inputs.py
python3 -B replay.py
python3 -B - <<'PY'
from hashlib import sha256
from os import environ,pathsep
from pathlib import Path
from runpy import run_path
target="dirk14-m4-one-one-euler-shadow"
expected="8ff4bb3e71553c13d1c1b7510780ab771b0632f1ff7553831ebe521c4c9fbe80"
roots=(Path(p) for p in environ.get("RK_M5_INPUT_ROOTS","..").split(pathsep))
d=next(root/target for root in roots if (root/target/"SHA256SUMS").is_file()
       and sha256((root/target/"SHA256SUMS").read_bytes()).hexdigest()==expected)
run_path(str(d/"replay.py"),run_name="__main__")
PY
