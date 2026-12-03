#!/usr/bin/env python3
from hashlib import sha256
from os import environ,pathsep
from pathlib import Path
from subprocess import run
from sys import argv
assert argv[1:] in ([],["direct"])
here=Path(__file__).resolve().parent
roots=tuple(Path(p).resolve() for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
pins=(here/"PINNED.tsv").read_text().splitlines()
assert pins[0]=="packet\tmanifest_sha256"
paths={}
for row in pins[1:]:
    name,digest=row.split("\t")
    assert Path(name).name==name and len(digest)==64
    p=next((root/name for root in roots if (root/name/"SHA256SUMS").is_file()
            and sha256((root/name/"SHA256SUMS").read_bytes()).hexdigest()==digest), None)
    assert p is not None,(name,digest)
    lines=(p/"SHA256SUMS").read_text().splitlines()
    assert lines
    for line in lines:
        h,f=line.split(maxsplit=1)
        assert sha256((p/f.removeprefix("*")).read_bytes()).hexdigest()==h
    paths[name]=p
    print(name,len(lines),flush=True)
child=paths['dirk14-m6-one-two-live-bw-formal-canceled-cardinal-lifts']
r=run(["bash",str(child/"replay.sh"),*argv[1:]],env=dict(environ,RK_M5_INPUT_ROOTS=pathsep.join(map(str,roots))),check=True,stdout=-1)
assert r.stdout==(child/"replay.txt").read_bytes()
child=paths['dirk14-m6-one-two-live-bw-local-saturated-escaping-origin-square']
r=run(["bash",str(child/"replay.sh"),*argv[1:]],env=dict(environ,RK_M5_INPUT_ROOTS=pathsep.join(map(str,roots))),check=True,stdout=-1)
assert r.stdout==(child/"replay.txt").read_bytes()

from fractions import Fraction as F
from itertools import permutations
from collections import Counter
direct=bool(argv[1:])
stats=Counter()
for doubled in (None,"T","A","H"):
    seq=["T","A","H"]+([doubled] if doubled else [])
    for actual in sorted(set(permutations(seq))):
        indexes={symbol:tuple(i for i,s in enumerate(actual) if s==symbol) for symbol in "TAH"}
        t,a,h=(indexes[s][0] for s in "TAH")
        c=F(-7,3); ch=F(5,2); jt=F(13,4); jp=F(-2,9)
        ratio=c/ch
        ht=-jp/ratio
        if not direct:
            t_at_a=[i for i in indexes["T"] if i<=a]
            a_at_t=[i for i in indexes["A"] if i<=t]
            h_at_t=[i for i in indexes["H"] if i<=t]
            possible=bool(t_at_a) and bool(a_at_t or h_at_t)
            if possible:
                assert not a_at_t and h<t<a
                aa=[(a,t_at_a[0],jt),(t,h_at_t[0],ht)]
                assert sum(v for i,j,v in aa if i==a and actual[j]=="T")==jt
                assert sum(v*((1 if actual[j]=="A" else -ratio) if actual[j] in "AH" else 0)
                           for i,j,v in aa if i==t)==jp
        else:
            row=lambda i,s: [k for k in range(i+1) if actual[k]==s]
            first=[(i,F(1)) for i in row(a,"T")]
            second=[(i,F(1)) for i in row(t,"A")]+[(i,-ratio) for i in row(t,"H")]
            possible=bool(first) and any(v for i,v in second)
            if possible:
                assert len(first)>0 and all(actual[i]=="H" for i,v in second)
                assert h<t<a
                assert (jp/second[0][1],jt/first[0][1])==(ht,jt)
        stats["orders"]+=1
        stats["orders passing necessary supports"]+=int(possible)
assert stats=={"orders":42,"orders passing necessary supports":7},stats
print("Independent cardinal lift and origin-square prerequisites matched.")
print("Exact raw orders, passing required taps:",stats["orders"],stats["orders passing necessary supports"])
