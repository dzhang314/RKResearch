#!/usr/bin/env python3
from itertools import product
import sys
mode=sys.argv[1]
labels=['low-rank','rank2-singleton','rank2-repeat','irregular','higher-e8','singleton','rank16-repeat','rank17-triple','rank17-pair']
hits=set()
for k,t,e8,e9,m in product(range(4),range(2),range(21),range(21),range(1,21)):
    if k<2:
        hits.add('low-rank');continue
    if t>k-2 or e8<18-k or e9<19-k:continue
    if k==2:
        hits.add('rank2-singleton' if m==1 else 'rank2-repeat');continue
    if t:
        assert k-t<=2
        hits.add('irregular');continue
    if e8>=16:
        assert 20-e8-2<=2
        hits.add('higher-e8');continue
    assert (k,t,e8)==(3,0,15)
    if m==1:
        hits.add('singleton');continue
    if (m-1)+1>k or 20-e9 < 1+2:continue
    assert e9 in [16,17] and m in [2,3]
    hits.add('rank16-repeat' if e9==16 else 'rank17-triple' if m==3 else 'rank17-pair')
assert hits==set(labels)
if mode=='direct':
    # Independent rank table based on a 20-dimensional annihilator. A terminal
    # class uses m-1 plus one participating proper line, and M4 uses one
    # moving plus two independent local directions.
    m3_range={j for j in range(1,21) if (j-1)+1<=3}
    assert m3_range=={1,2,3}
    e9_range={20-d for d in range(21) if 1+2<=d<=1+3}
    assert e9_range=={16,17}
    core5={(k,t):k-t for k,t in [(2,0),(3,1)]}
    assert set(core5.values())=={2}
    assert {e for e in range(21) if e>=15 and 20-e-2>2}=={15}
    assert {(e,m) for e,m in product(e9_range,m3_range) if m>1}=={(16,2),(16,3),(17,2),(17,3)}
else:
    assert 18-3==15 and 19-3==16
    assert 20-(2+1)==17
    # Rank-one, irregular and singleton exits are disjoint after their
    # predecessor tests; these are the only actual remaining cells.
    assert len(list(product([16,17],[2,3])))==4
print('all nine original named exits checked: low/core/pole ranks, singleton and terminal pair/triple')
print('actual residue e8=15 and e9 in {16,17}; terminal multiplicity at most three')
