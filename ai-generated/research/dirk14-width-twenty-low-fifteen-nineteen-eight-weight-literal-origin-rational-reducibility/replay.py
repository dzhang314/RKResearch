#!/usr/bin/env python3
"""Replay every usable residue role, using the pinned projective engine."""
from hashlib import sha256
from os import environ, pathsep
from pathlib import Path
import runpy

BASE = "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-projective-seventeen"
HELPER = "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-finite-parameter-spectrum"
BASE_SHA = "2bb020ddd4b0cf0a005a1c80663e5d6f38e9c542c00599ff8acec51ffa996d12"
PATCHED_SHA = "0d869e9c1d3eecbf063ff80ee89569c6dd6735f0eb08e97d0649d20df183c1c3"

if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    roots = [Path(r) for r in environ.get("RK_M5_INPUT_ROOTS", str(here.parent)).split(pathsep)]
    base = next((f for r in roots if (f := r / BASE / "replay.py").is_file()
                 and sha256(f.read_bytes()).hexdigest() == BASE_SHA), None)
    assert base is not None
    helper = next((f for r in roots if (f := r / HELPER / "replay.py").is_file()), None)
    assert helper is not None
    patch = (here / "all-roles.diff").read_bytes()
    applied = runpy.run_path(str(helper))["apply_extension"](base.read_bytes(), patch)
    assert sha256(applied).hexdigest() == PATCHED_SHA
    exec(compile(applied, str(here / "all-roles.diff"), "exec"), {"__name__": "__main__"})
