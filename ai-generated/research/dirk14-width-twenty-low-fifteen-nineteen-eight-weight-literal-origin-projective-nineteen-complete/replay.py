#!/usr/bin/env python3
"""Replay the full projective role cover at nineteen."""
from hashlib import sha256
from os import environ,pathsep
from pathlib import Path
import runpy
import sys

BASE="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-rational-reducibility"
ROOT="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-projective-seventeen"
HELPER="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-finite-parameter-spectrum"
NEAR="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-near-zero"
FIRST="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-projective-infinity-complete"
FOURTH="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-far-fourth"
FIFTH="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-far-fifth"
HASHES={
  "ordinary.diff": [
    "0d869e9c1d3eecbf063ff80ee89569c6dd6735f0eb08e97d0649d20df183c1c3",
    "992958f53c8ec2f162e30d5c23d3b21244530d3ff54f5568ac4ccd0a0fac2ac8"
  ],
  "origin-19.diff": [
    "b1f8fc2b31dd9d352ec23c7628bafbe5c03016b455f3af792d5c2204a1b45e2a",
    "d25d2ee2d99075b04ce7e50e1ffa8fecff969c4e31f47696cb42befdfbd76ec8"
  ],
  "far-first-three-19.diff": [
    "af0d3ecaf8086b2cd312826c0804bb250f6c8344f9949491ee70e1889a27f183",
    "95c4510c057615dcc72f92edabeddf089090a4d5433ef24845de13d05af291b6"
  ],
  "far-fourth-19.diff": [
    "3d38e1baf1d2299d51beeeac97d4df8eaffd5d12d281ad521629c2ce82197289",
    "e1fa4e3cf644af0448c502a22f84d645a4f3511f1910b12d58c88493d820e7cb"
  ],
  "far-fifth-19.diff": [
    "83f87d5ce1ee968e873897c151786d3c407f4524a6624a48708261c01fd56032",
    "e7b66371866bb36b8ff71f1232be0b5da5b576b6cecd38fae32d8d0183cda7cc"
  ]
}

def run(roots,patches):
    def find(d,f):
        return next(x for r in roots if (x:=r/d/f).exists())
    apply=runpy.run_path(str(find(HELPER,"replay.py")))["apply_extension"]
    base=apply(find(ROOT,"replay.py").read_bytes(),find(BASE,"all-roles.diff").read_bytes())
    def patch(source,name):
        before,after=HASHES[name]
        assert sha256(source).hexdigest()==before,(name,"pinned source")
        x=apply(source,patches[name])
        assert sha256(x).hexdigest()==after,(name,"ported source")
        return x
    print("Ordinary residues at nineteen, with repaired guards:",flush=True)
    ordinary={"__name__":"__main__"}
    exec(compile(patch(base,"ordinary.diff"),"ordinary.diff","exec"),ordinary)
    roots19=ordinary["roots_at"]
    def origin_engine():
        f=runpy.run_path(str(find(NEAR,"replay.py")))["load_engine"]
        return f(find(ROOT,"replay.py"),find(BASE,"all-roles.diff"),find(HELPER,"replay.py"))
    def ordinary_engine():
        n={"__name__":"role_engine"}
        exec(compile(base,"pinned-all-roles","exec"),n)
        return n
    def fifth_engine():
        f=runpy.run_path(str(find(FIFTH,"replay.py")))["load_engine"]
        return f(find(ROOT,"replay.py"),find(BASE,"all-roles.diff"),
                 find(HELPER,"replay.py"),find(FIFTH,"guards.diff").read_bytes())
    def role(d,src,delta,engine):
        n=engine()
        n["roots_at"]=roots19
        n["__name__"]="__main__"
        code=patch(find(d,src).read_bytes(),delta)
        exec(compile(code,delta,"exec"),n)
    print("Zero lift at nineteen:",flush=True)
    role(NEAR,"near-zero.py","origin-19.diff",origin_engine)
    print("Nonintegral proper root at nineteen:",flush=True)
    role(FIRST,"far-first-three.py","far-first-three-19.diff",origin_engine)
    role(FOURTH,"far-fourth.py","far-fourth-19.diff",ordinary_engine)
    role(FIFTH,"far-fifth.py","far-fifth-19.diff",fifth_engine)

if __name__=="__main__":
    assert sys.argv[1:] in ([],["direct"])
    here=Path(__file__).resolve().parent
    roots=[Path(p) for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)]
    run(roots,{name:(here/name).read_bytes() for name in HASHES})
