#!/usr/bin/env python3
"""Replay the first-three/fourth coalescence over the pinned local arithmetic."""
from pathlib import Path
from hashlib import sha256
from os import environ,pathsep
OLD="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-quadratic-double-fourth-fifth"
BASE="1b8acb3b6bb1441d48adfe200a98aa7cec528c21c20caa78d0adefd338dea241"
MARK=b"# H_j are"

def run(here,bank):
 roots=[Path(p) for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)]
 old=next(r/OLD/"replay.py" for r in roots if (r/OLD/"replay.py").is_file()).read_bytes()
 assert sha256(old).hexdigest()==BASE and old.count(MARK)==1
 code=old.split(MARK)[0]+bank
 exec(compile(code,"first-three-fourth","exec"),{"__name__":"__main__","__file__":str(here/"replay.py")})

if __name__=="__main__":
 h=Path(__file__).resolve().parent
 run(h,(h/"fourth-banks.py").read_bytes())
