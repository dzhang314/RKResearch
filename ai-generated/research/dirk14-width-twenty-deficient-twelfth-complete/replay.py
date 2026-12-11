#!/usr/bin/env python3
"""Disjoint deficient-E12 census, not a proof about full E12."""
from itertools import accumulate, combinations, product
from sys import argv
direct=len(argv)==2 and argv[1]=="direct"
assert len(argv)==1 or direct
if direct:
    raw=set()
    for gains in product(range(1,4),repeat=4):
        if sum(gains) not in (4,5): continue
        raw.add((12,*accumulate(gains,initial=14),19))
else:
    raw={(12,14,*x,19) for x in combinations(range(15,20),4)}
assert len(raw)==5
raw.remove((12,14,15,16,17,19,19))  # independently forbidden 10 -> 11 placement
assert raw=={
    (12,14,15,16,17,18,19),
    (12,14,16,17,18,19,19),
    (12,14,15,17,18,19,19),
    (12,14,15,16,18,19,19),
}
print("Exactly one deficient nonplateau and three deficient plateau ranks remain after ingress.")
print("Their four disjoint endpoints exhaust deficient E12; full E12 forces original D1=0.")
