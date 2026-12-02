"""Exact pooled two-pair decomposition and original-square elimination."""
from itertools import combinations
from math import prod
from fractions import Fraction as F
import sympy as S

# Confirm each choice of pairs has strict latest-occurrence quotient
# and the exact column relation independently of the scalar weight signs.
n=8
A=[[F((i+2)*(j+4)-17,5) if j<i else F(0)
    for j in range(n)]for i in range(n)]
bm=[F(i%5-2,3) for i in range(n)]
xs=list(map(F,range(3,3+n)))
done=0
for p in combinations(range(n),2):
    for b in combinations([i for i in range(n)if i not in p],2):
        if p>b:
            continue
        gp=sorted([p,b]+[(i,)for i in range(n)if i not in p+b],key=max)
        h={i:g for g in gp for i in g}
        C=[[sum(A[i][max(v)] for i in u)for v in gp]for u in gp]
        assert all(not C[i][j]for i in range(len(gp))for j in range(i,len(gp)))
        l=[sum(bm[j] for j in v)for v in gp]
        d={g:[sum(A[i][g[0]]-A[i][g[1]] for i in u)for u in gp]
           for g in (p,b)}
        for k in range(4):
            yy={g:xs[max(g)]**k for g in gp}
            for i,u in enumerate(gp):
                y=sum(A[j][q]*bm[q]*yy[h[q]]for j in u for q in range(n))
                z=sum(C[i][j]*l[j]*yy[g]for j,g in enumerate(gp))
                z+=bm[p[0]]*d[p][i]*yy[p]+bm[b[0]]*d[b][i]*yy[b]
                assert y==z
        done+=1
assert done==210
print('Exact pooled-column formula and strict last occurrence: 210 two-pair placements')
x,y,lam,U,V=S.symbols('x y lam U V')
M=S.Matrix([[1,1],[S.Rational(2,3)*x,x]])
assert M.det()==x/3
s,t=M.inv()*S.Matrix([lam*y*y/2,lam*y**3/3])
assert S.factor(x*x*s/2+x*x*t-lam*y**4/4)==-lam*y*y*(x-y)**2/4
print('Exact original third residual: -lambda*y²*(y-x)²/4')
