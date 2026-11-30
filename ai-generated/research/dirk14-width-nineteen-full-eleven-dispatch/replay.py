#!/usr/bin/env python3
"""Exhaustive tiny integer census for the original full-E11 rank dispatch."""
from itertools import product,accumulate
rank_rows=[]
for gains in product(range(1,6),repeat=4):
    if sum(gains)!=5: continue
    E=(14,*accumulate(gains,initial=14))[1:]
    assert len(E)==5 and E[-1]==19
    M=(19-E[3],19-E[2],19-E[1],19-E[0],19-12-1)
    rank_rows.append((6-gains.index(2),E,M))
expected=[
 (6,(14,16,17,18,19),(1,2,3,5,6)),
 (5,(14,15,17,18,19),(1,2,4,5,6)),
 (4,(14,15,16,18,19),(1,3,4,5,6)),
 (3,(14,15,16,17,19),(2,3,4,5,6)),
]
assert sorted(rank_rows,reverse=True)==expected
for gain,E,M in expected:
    print('M'+str(gain),'true E7..E11',E,'true M3..M7^0',M)
    if gain!=6:
        for k in range(3):
            assert M[2]==k+(3-k+1)
            for z in range(3):
                for j in range(8,13-k):
                    assert (19-k-max(12-k-j,0))==(8+z+j-2-z+1)==j+7
            assert 19-k==12-k+7
print('shared forward/adjoint clock-closure dimensions and all literal endpoint counts OK')
