#!/usr/bin/env python3
"""Pin exact chronological transfers and replay the clean local arithmetic."""
from pathlib import Path
from os import environ,pathsep
from sys import argv
from subprocess import check_output
from hashlib import sha256
from fractions import Fraction as Q
here=Path(__file__).resolve().parent
inputs=dict(x.split("\t") for x in (here/"PINNED.tsv").read_text().splitlines()[1:])
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
dirs=environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)
for n in (
    "dirk14-m6-one-two-live-bw-local-saturated-nonzero-square-first-repeat-through-sixth-exclusion",
    "dirk14-m6-one-two-live-bw-local-saturated-nonzero-square-first-repeat-seventh-exclusion",
    "dirk14-m6-one-two-live-bw-local-saturated-nonzero-square-unrepeated-seven-exclusion",
):
    folder=next(Path(p).resolve()/n for p in dirs
        if (Path(p)/n/"SHA256SUMS").is_file()
        and sha256((Path(p)/n/"SHA256SUMS").read_bytes()).hexdigest()==inputs[n])
    got=check_output(["bash",str(folder/"replay.sh"),*argv[1:]],cwd=folder)
    assert got==(folder/"replay.txt").read_bytes(),n
    print(n,sha256(got).hexdigest())
for b0,b1,w in ((Q(1,8),Q(3,7),Q(-7,5)),(Q(3,8),Q(-4,3),Q(2)),
               (Q(1,2),Q(-1,2),Q(-1)),(Q(1,9),Q(23),Q(11,13))):
    if direct:
        a0,a1,a2=b0+b1,b1*w,b1*w*w
        w1=a2/a1
        clean=(a0*a2-a1*a1)/a2
        c1=a1/w1
    else:
        a0,a1,a2=[sum(b*x**j for b,x in ((b0,Q(0)),(b1,w))) for j in range(3)]
        clean=a0-a1*a1/a2
        c1=a1*a1/a2
        w1=a2/a1
    assert (clean,c1,w1)==(b0,b1,w)
    assert a0*a2-a1*a1==b0*b1*w*w
    assert 1-w/w1==0
print("Proper neutral class: original signed two-point moments recover its exact fixed ordinary mass.")
for x in map(Q,(1,-1,2,11,-7)):
    if direct:
        def eta_silent_diag(k): return x**(k+2)/((k+2)*x**(k+1))
        rr=[eta_silent_diag(k) for k in (0,1,2)]
    else: rr=[x/j for j in (2,3,4)]
    assert rr==[x/2,x/3,x/4] and len(set(rr))==3
print("Actual clean and graph comparisons: three different primitive-forced diagonals at every nonzero clock.")

