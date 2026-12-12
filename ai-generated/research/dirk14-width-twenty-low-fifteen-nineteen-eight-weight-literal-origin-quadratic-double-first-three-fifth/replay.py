#!/usr/bin/env python3
"""Replay the fifth coalescence with a first-three root."""
from hashlib import sha256
from pathlib import Path
from os import environ,pathsep
import runpy
P="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-"
OLD=P+"quadratic-double-fourth-fifth"
HELP=P+"finite-parameter-spectrum"
BEFORE="1b8acb3b6bb1441d48adfe200a98aa7cec528c21c20caa78d0adefd338dea241"
AFTER="3927bfd5567fba9b84287333a043b641c73ca30b2ba8cc51f9416c62d4ff9708"

def main(here,delta):
 roots=[Path(p) for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)]
 def find(folder):return next(r/folder/"replay.py" for r in roots if (r/folder/"replay.py").is_file())
 apply=runpy.run_path(str(find(HELP)))["apply_extension"]
 source=find(OLD).read_bytes()
 assert sha256(source).hexdigest()==BEFORE
 source=apply(source,delta)
 assert sha256(source).hexdigest()==AFTER
 exec(compile(source,"confluent-first-three-fifth","exec"),
      {"__name__":"__main__","__file__":str(here/"replay.py")})

if __name__=="__main__":
 here=Path(__file__).resolve().parent
 main(here,(here/"first-three-fifth.diff").read_bytes())
