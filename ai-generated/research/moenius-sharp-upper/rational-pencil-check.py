"""Exact local split pencil checks; no full tableau claims."""
import sympy as sp
from itertools import combinations

x=sp.Symbol("x")
checks=0
for d in range(2,15,2):
    H=sp.Poly(sp.chebyshevt(d,x),x,domain=sp.QQ)
    F=sp.Poly((1-x*x)**(d//2),x,domain=sp.QQ)
    for W in (1,4,8):
        # Include the original Chebyshev site polynomial as j=0.
        pencils=[2*(W+1)*H+j*F for j in range(W+1)]
        for G in pencils:
            assert G.degree()==d
            assert G.eval(0)!=0
            assert G.count_roots(-1,1)==d
            assert sp.gcd(G,G.diff()).degree()==0
            checks+=4
        for G,J in combinations(pencils,2):
            assert sp.gcd(G,J).degree()==0
            checks+=1
print(checks,"exact rational pencil checks passed")
