#!/usr/bin/env python3
"""Wholly weighted nine-point deformation of the fixed fourth/fifth interval witness."""
from hashlib import sha256
from os import environ,pathsep
from pathlib import Path


BASE="dirk14-width-twenty-low-fifteen-nineteen-rank-four-mask-fifth-real-refinement"


def main():
    here=Path(__file__).resolve().parent
    pin={n:s for n,s in (line.split("\t") for line in
                        (here/"PINNED.tsv").read_text().splitlines()[1:])}[BASE]
    roots=tuple(Path(p).resolve() for p in
                environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
    folder=next(r/BASE for r in roots if (r/BASE/"SHA256SUMS").is_file() and
                sha256((r/BASE/"SHA256SUMS").read_bytes()).hexdigest()==pin)
    data=(folder/"replay.py").read_bytes()
    want=next(v for v,n in (line.split(maxsplit=1)
                            for line in (folder/"SHA256SUMS").read_text().splitlines())
              if n=="replay.py")
    assert sha256(data).hexdigest()==want
    data=data.decode()
    changes=(
        ("def hull(t):\n    return [a+t*b for a,b in zip(leg(8),leg(6)+[0,0])]",
         """EPSILON=Q(1,10**40)
J5=[Q(a+b,2) for a,b in zip(leg(6)[1:],leg(5)[1:]+[0])]
assert all(sum(a/Q(k+j+2) for k,a in enumerate(J5))==0 for j in range(5))
assert sum(a/Q(k+1) for k,a in enumerate(J5))==-Q(1,6)


def hull(t):
    return [a+t*b+EPSILON*c for a,b,c in zip(leg(8),leg(6)+[0,0],J5+[0]*3)]"""),
        ("        f=[I(1)]\n        for j,r in enumerate(R):",
         "        f=[I(0),I(1)]\n        for j,r in enumerate(R):"),
        ("        v.append(1/moment)","        v.append(R[i]/moment)"),
        ("    print(\"Uniform bracket: 8 distinct nonzero clocks and 8 nonzero ordinary weights.\")",
         """    left,right=hull(LEFT)[0],hull(RIGHT)[0]
    assert left*right>0
    assert sum(a/Q(k+1) for k,a in enumerate(hull(LEFT)))==-EPSILON/6
    assert sum(a/Q(k+1) for k,a in enumerate(hull(RIGHT)))==-EPSILON/6
    print("Uniform bracket: 9 distinct clocks including zero, and 9 nonzero ordinary weights.")"""),
        ("Fixed symmetric slice: endpoint fourth signs","Nine-clock deformation: endpoint fourth signs"))
    for old,new in changes:
        assert data.count(old)==1,old
        data=data.replace(old,new)
    exec(compile(data,BASE,"exec"),{"__name__":"__main__"})


if __name__=="__main__":
    main()
