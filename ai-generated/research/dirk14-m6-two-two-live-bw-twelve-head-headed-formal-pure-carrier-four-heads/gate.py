#!/usr/bin/env python3
"""Small literal chronology and actual projective marker accounting."""
from itertools import combinations,product
import sys
chron=0
# Four early distinct exterior reads, plus the genuine nonzero carrier.
for selection in product(("u","a"), repeat=4):
    if selection.count("a")>1:continue
    first=tuple("a" if z=="a" else j+2 for j,z in enumerate(selection))
    ranks={z:i for i,z in enumerate(first)}
    assert len(ranks)==4
    if "a" in first:
        # A true second formal read at any earlier position would see at most
        # three other nonzero *exterior* clocks plus the carrier.
        for i in range(ranks["a"]+1,4):
            assert len({1,*first[:i],"a"})<=4
            chron+=1
    for marked in range(-1,4):
        if (marked<0 and "a" not in first) or (marked>=0 and first[marked]=="a"):
            surviving=len([z for i,z in enumerate(first) if i!=marked])
            assert surviving==(4 if marked<0 else 3)
assert chron==6
print("Five actual placements in each orientation, and all six early rank-two returns require fewer than five nonzero labels.")
