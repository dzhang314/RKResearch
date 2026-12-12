#!/usr/bin/env python3
"""Reuse the pinned projective residue engines for the far fifth."""
from hashlib import sha256
from os import environ, pathsep
from pathlib import Path
import runpy
import sys

ROOT = "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-projective-seventeen"
BASE = "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-rational-reducibility"
HELPER = "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-finite-parameter-spectrum"
ROOT_SHA = "2bb020ddd4b0cf0a005a1c80663e5d6f38e9c542c00599ff8acec51ffa996d12"
BASE_SHA = "0d869e9c1d3eecbf063ff80ee89569c6dd6735f0eb08e97d0649d20df183c1c3"
ENGINE_SHA = "af4e1fbd7b1fe22740928fba614e7ab74a0df75c90be0c9b25cb372d4e87f8d8"

def load_engine(projective,all_roles,helper,diff):
    source=projective.read_bytes()
    assert sha256(source).hexdigest()==ROOT_SHA
    apply=runpy.run_path(str(helper))["apply_extension"]
    base=apply(source,all_roles.read_bytes())
    assert sha256(base).hexdigest()==BASE_SHA
    text=apply(base,diff)
    assert sha256(text).hexdigest()==ENGINE_SHA
    namespace={"__name__":"role_engine"}
    exec(compile(text,str(all_roles),"exec"),namespace)
    return namespace

if __name__=="__main__":
    assert sys.argv[1:] in ([],["direct"])
    here=Path(__file__).resolve().parent
    roots=[Path(s) for s in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)]
    def locate(d,f):
        return next(a for r in roots if (a := r/d/f).is_file())
    n=load_engine(locate(ROOT,"replay.py"),locate(BASE,"all-roles.diff"),
                  locate(HELPER,"replay.py"),(here/"guards.diff").read_bytes())
    n["__name__"]="__main__"
    f=here/"far-fifth.py"
    exec(compile(f.read_bytes(),str(f),"exec"),n)
