#!/usr/bin/env python3
"""Replay the first-three far role census using the pinned residue engine."""
from hashlib import sha256
from os import environ, pathsep
from pathlib import Path
import runpy
import sys

ROOT = "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-projective-seventeen"
BASE = "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-rational-reducibility"
HELPER = "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-finite-parameter-spectrum"
BASE_SHA = "2bb020ddd4b0cf0a005a1c80663e5d6f38e9c542c00599ff8acec51ffa996d12"
PATCHED_SHA = "0d869e9c1d3eecbf063ff80ee89569c6dd6735f0eb08e97d0649d20df183c1c3"

def load_engine(projective,all_roles,helper):
    a=projective.read_bytes()
    assert sha256(a).hexdigest()==BASE_SHA
    data=runpy.run_path(str(helper))["apply_extension"](a,all_roles.read_bytes())
    assert sha256(data).hexdigest()==PATCHED_SHA
    text=data.decode()
    replacements=(
        ("def unit_direct(F,fs):", "def unit_direct(F,fs,origin_only=False):"),
        ("  if insert(g-h):return True\n return False\n",
         "  if insert(g-h):return True\n if origin_only:\n"
         "  return all(any(not remainder(BP(F,{t:F(1)}),gbs) for t in ts) for ts in\n"
         "             ([(i,0) for i in range(1,33)],[(0,i) for i in range(1,33)]))\n"
         " return False\n"),
        ("def unit_fibres(F,p,m,fs):", "def unit_fibres(F,p,m,fs,origin_only=False):"),
        ("  if len(h)!=1:return False\n",
         "  if len(h)!=1:\n"
         "   if not origin_only or g!=R([0,1]) or not h or any(c!=0 for c in h[:-1]):return False\n"),
    )
    for old,new in replacements:
        assert text.count(old)==1
        text=text.replace(old,new)
    namespace={"__name__":"role_engine"}
    exec(compile(text, str(all_roles), "exec"),namespace)
    return namespace

if __name__=="__main__":
    assert sys.argv[1:] in ([],["direct"])
    here=Path(__file__).resolve().parent
    roots=[Path(s) for s in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)]
    def locate(d,f):
        return next(path for r in roots if (path := r/d/f).is_file())
    n=load_engine(locate(ROOT,"replay.py"),locate(BASE,"all-roles.diff"),locate(HELPER,"replay.py"))
    n["__name__"]="__main__"
    f=here/"far-first-three.py"
    exec(compile(f.read_bytes(),str(f),"exec"),n)
