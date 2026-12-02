#!/usr/bin/env python3
from itertools import combinations, permutations
from sys import argv
d=argv[1]=="direct"
p=tuple(range(6))
r=list(combinations(p,2)) if not d else sorted(set(tuple(sorted(t)) for t in permutations(p,2)))
assert len(r)==15
split={}
for t in r:
    for s in p+(None,):
        k=(s in t)
        exterior=len([v for v in t if v!=s])
        assert exterior==2-k
        split[k]=split.get(k,0)+1
assert split=={False:75, True:30}
print("15 distinct proper pairs; 75 shared-label-disjoint cases and 30 overlaps in the fixed six-root/other control.")
print("Headless exterior counts: two before the fixed-cardinal interval test, one at a true shared-label overlap.")
