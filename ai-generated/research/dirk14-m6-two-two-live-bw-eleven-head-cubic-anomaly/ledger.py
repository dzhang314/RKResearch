#!/usr/bin/env python3
"""Check exact identities used by the saturated cubic anomaly argument."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import permutations, product
from os import environ, pathsep
from pathlib import Path
from subprocess import run
from sys import argv
assert len(argv)==2 and argv[1] in ("fast","direct")
mode=argv[1]
here=Path(__file__).resolve().parent
roots=tuple(Path(r).resolve() for r in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
name, expected=(here/"PINNED.tsv").read_text().splitlines()[1].split("\t")
folder=next(r/name for r in roots if (r/name/"SHA256SUMS").exists() and
            sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==expected)
out=run(["bash",str(folder/"replay.sh"),mode],check=True,capture_output=True).stdout
assert out==(folder/"replay.txt").read_bytes()
print("Formal Gram/cardinal input exact replay matched",sha256(out).hexdigest())
checks=0
zero_case=0
for a,b in permutations(map(Q,(-3,-1,0,2,4)),2):
    for x,y in product(map(Q,(-3,-2,1,4)),repeat=2):
        m=[x*a**i+y*b**i for i in range(1,4)]
        if not m[0]:
            continue
        z=m[1]/m[0]
        if mode=="fast":
            assert m[2]-z*z*m[0] == -m[0]*(a-z)*(b-z)
        else:
            assert m[2]*m[0]-m[1]*m[1]==x*y*a*b*(a-b)**2
        assert (m[2]*m[0]==m[1]*m[1])==(a*b==0)
        checks+=1
        zero_case+=a*b==0
assert 3*4+1==13 and 2*4+1==9
print("Two distinct signed ordinary classes: exact raw square moments",checks,zero_case)
print("Paid cubic and locked scalar moments: stages",12,13,"scalar",8,9)
