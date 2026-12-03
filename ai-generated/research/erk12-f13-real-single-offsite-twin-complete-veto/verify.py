"""Exact pooled-mask and actual anti-twin/strict-fold control calculations."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod
import sympy as S

for aa in (Q(1),Q(2,7),Q(-5)):
    nodes=list(map(Q,[-3,-1,2,4]))
    if aa!=1:nodes=nodes[:3]+[Q(1)]
    nodes=sorted(nodes+[aa])
    N=[prod((c-z for j,z in enumerate(nodes)if i!=j),start=Q(1))
       for i,c in enumerate(nodes)]
    raw=nodes[:]+[aa]
    V=S.Matrix([[c**j for c in raw]for j in range(5)])
    assert V.rank()==5
    a=V.nullspace()[0]
    assert all(a[i]==0 for i,c in enumerate(raw)if c!=aa)
    assert sum(a)==0 and a[raw.index(aa)]!=0
    for j in range(5):
        assert sum(c**j/d for c,d in zip(nodes,N,strict=True))==(j==4)
    nts=[c for c in nodes if c!=1]
    M=[prod((c-z for k,z in enumerate(nts)if i!=k),start=Q(1))
       for i,c in enumerate(nts)]
    for j in range(4):
        assert sum(c**j/d for c,d in zip(nts,M,strict=True))==(j==3)
    for r in [None]+nts+[Q(1)]:
        ls=[Q(1)if r is None else c-r for c in nts]
        for k in (1,2):
            D=S.Matrix([[a*c**j/p for a,c,p in zip(ls,nts,M,strict=True)]for j in range(4-k)])
            assert D.rank()==4-k
print("exact pooled mark ranks, live/zero twin ratio and four-nonterminal cofactor cases")
