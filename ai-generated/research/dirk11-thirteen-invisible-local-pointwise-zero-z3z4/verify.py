"""Exact scalar checks and the pointwise-zero physical slot ledger."""
from itertools import product
import sympy as S

y,x,t,g0,g1,g2,h0,h1,h2=S.symbols("Y x t g0 g1 g2 h0 h1 h2")
Q=y*(y-x)*(y-t)
IQ=S.integrate(Q,y)
IYQ=S.integrate(y*Q,y)
assert S.expand(IQ.subs(y,x)-x**3*(2*t-x)/12)==0
assert S.expand(IYQ.subs(y,x)-x**4*(5*t-3*x)/60)==0
assert S.expand(IQ.subs(t,x/2)-y*y*(y-x)**2/4)==0
assert S.expand(IYQ.subs({y:x,t:x/2})+x**5/120)==0
G=[g0,g1,g2]
M=S.Matrix([G,[i*i for i in G],[i*i*i for i in G]])
assert S.factor(M.det() - g0*g1*g2*(g1-g0)*(g2-g0)*(g2-g1))==0
M4=S.Matrix([[1]*4,[0,*G],[0,*[i*i for i in G]]])
assert all(S.factor(M4[:,cols].det())!=0 for cols in ((0,1,2),(0,1,3),(0,2,3),(1,2,3)))
print("Exact first-two primitive, perfect square and dirty/cofactor Vandermonde identities")

# n counts h-only rows, f extra pure rows, j h-only rows at xi.
# Subsequent cases use only multiplicities at h-only numerical labels.
counts=set()
for z,n in product((3,4),range(7)):
    f=6-z-n
    if f<0: continue
    for kxi in range(n+1):
        out=n-kxi
        for kk in range(out+1):
            if (out>0 and kk==0) or kk+int(kxi>0 or z>0)<3: continue
            counts.add((z,n,f,kxi,kk))
assert counts=={(4,2,0,0,2),(3,2,1,0,2),
                (3,3,0,0,2),(3,3,0,0,3),(3,3,0,1,2)}
for c in sorted(counts):print("slot row (z,h-only,pure-extra,h-only at xi,distinct h-only outside xi)",c)
print("Exact maximal dirty collision census complete (live h at xi only as an upper bound in enumeration)")
