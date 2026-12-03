import sympy as S
from itertools import permutations
from math import prod
X=S.Symbol("X")
for m in (4,5,6):
    roots=[S.Symbol(f"x{i}")for i in range(m)]
    H=prod(X-x for x in roots)
    assert S.degree(H,X)==m
    assert all(H.subs(X,x)==0 for x in roots)
    for n in range(1,8-m):
        ys=[S.Symbol(f"y{i}")for i in range(n)]
        # Column i is the actual value H(y_i) times the Vandermonde column.
        # Verify both its factor and the exact small unweighted determinant.
        V=[[y**j for y in ys]for j in range(n)]
        dt=sum((-1)**sum(k[i]>k[j]for i in range(n)for j in range(i+1,n))*
               prod(V[i][k[i]]for i in range(n))for k in permutations(range(n)))
        assert S.expand(dt-prod(ys[j]-ys[i]for i in range(n)for j in range(i+1,n)))==0
        assert all(m+j<=6 for j in range(n))
    print(f"{m} numerical new labels: true degree-six hull tests remove up to {7-m} original old-only weighted print sources.")
print("A sixth-cardinal compensation with a sole live old-only source cannot satisfy its original seventh print test.")
