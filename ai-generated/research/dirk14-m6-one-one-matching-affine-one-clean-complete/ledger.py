#!/usr/bin/env python3
"""Literal fifteen-position / actual hull integer ledger for one proper clean."""
from itertools import combinations
from sys import argv
assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
positions=tuple(range(1,16))
reverse=lambda k:16-k
assert all(reverse(reverse(k))==k for k in positions)
assert set(k for k in positions if max(k,reverse(k))<=7)==set()
assert 8-1-1==6 and 7-1-1==5
if direct:
    middle=[(lo,k,hi) for lo,k,hi in combinations(positions,3)
            if max(k,reverse(k))<=8]
else:
    middle=[(lo,k,hi) for k in positions if k<=8 and reverse(k)<=8
            for lo in range(1,k) for hi in range(k+1,16)]
assert len(middle)==49 and {k for lo,k,hi in middle}=={8}
total=0
for lo,k,hi in middle:
    a,b=set(positions[:k-1]),set(positions[k:])
    assert not a&b and a|b|{k}==set(positions)
    for infwd in a-{lo}:
        for inrev in b-{hi}:
            Rf=a-{lo,infwd}; Rr=b-{hi,inrev}
            assert len(Rf)==len(Rr)==5 and not Rf&Rr and infwd!=inrev
            assert len(Rf|Rr|{infwd,inrev})==12
            total+=1
assert total==1764
assert 4+1==5 and 2+5+5==12 and 4>=3
print("single common root: both clean ranks <=7 impossible")
print("double then clean interleave:",len(middle),"centered placements;",total,
      "actual pure locations with disjoint five-plus-five weighted hulls")
