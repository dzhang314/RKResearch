"""Complete finite chronology-grade audit and independent leaf-separation controls."""
from fractions import Fraction as Q
from itertools import combinations
import sympy as S

seen=set()
for G,tot in ((11,6),(10,5)):
    for n in range(2,tot-1):
        m=tot-n
        assert n+m+5==G
        for k in range(1,m+1):
            q=G-k+1
            assert q>=8 and q-1>=n+5
            if k<=m-2:
                assert q-1-8>=n-1
                for l in range(1,m-k+1):
                    assert q-1-l+1==G-(k+l)+1>=8
            elif k==m-1:
                assert q-1==n+6
                assert q-1-8==n-2
                assert q-1-7==n-1 and q-1-8==n-2
            else:
                assert q-1==n+5
                assert q-1-8==n-3
                assert q-1-7==n-2 and q-1-8==n-3
            seen.add((G,n,m,k))
assert len(seen)==14
print("all 14 actual grade/count states with at least two offsite active labels")
xs=list(map(Q,[-4,-3,1,2,5,8]))
for k in range(1,5):
    for nodes in combinations(xs,k):
        # Distinct clock tests isolate each leaf-added physical contact.
        V=S.Matrix([[z**j for z in nodes]for j in range(k)])
        assert V.det()!=0
print("all signed/exterior leaf-separation Vandermonde controls")
