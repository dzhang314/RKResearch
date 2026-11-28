#!/usr/bin/env python3
"""Complete exact stage-vector replay, not only the low-rank ansatz."""
from fractions import Fraction as Q
from pathlib import Path
from math import lcm
import json
from early5 import rooted_audit,dot,rank,paid

for name in ('early5.json','early6.json'):
    F=json.loads(Path(name).read_text())
    A=[list(map(Q,v)) for v in F['A']]; c=list(map(Q,F['c'])); V,R=rooted_audit(A,c,7)
    assert len(V)==85 and len(A)==len(c)
    assert all(not v[0] and not v[4] for v in V[:37])
    assert R[:6]==[0,0,0,1,2,3]
    g=[dot(r,[t*t for t in c])-u**3/3 for r,u in zip(A,c,strict=True)]
    D=[[t**m*y for t,y in zip(c,g,strict=True)] for m in range(3)]
    for k,end in ((4,8),(5,17),(6,37)):
        assert rank(D[:k-3]+V[:end])==k-3
    s=dot(A[4][:5],[t**5 for t in c[:5]])-Q(1,6)
    assert s==-Q(11,3600)
    denominator=lcm(*(x.denominator for row in A for x in row))
    assert paid(Q(1,denominator))
    assert all(g[i] for i in range(len(c)) if i not in (0,4))
    print(name,'D',denominator,'row sums',','.join(map(str,c)), 'all 85 actual rooted vectors, E rank',R)
    print('  next actual grade-seven unary-six-bush defect at original nonzero port:',s)
    print('  true cubic profile:',','.join(map(str,g)))
