"""Independent exact fixtures for the physical normalization, C/Gram, and signed mesh."""
import sympy as S
from itertools import product
from math import prod

x,t=S.symbols("x t")
K=lambda z:z*(z-1)
J=lambda P,z:S.integrate(S.expand(P),(z,0,1))
G5=lambda z:132*z**5-330*z**4+300*z**3-120*z**2+20*z-1
# Signed exterior mesh; this is an arithmetic fixture for the identity, not a tableau.
T=list(map(S.Rational,("-1/2","1/6","1/4","2/5","1/2","3/5","3/4","5/6","3/2")))
S11=[S.Integer(0),*T,S.Integer(1)]
N=S.expand(prod(t-r for r in S11))
assert J(N,t)==0
g={r:J(S.div(N,t-r,t)[0],t) for r in S11}
wt={r:g[r]/prod(r-z for z in S11 if r!=z) for r in S11}
assert min(wt.values())<0<max(wt.values())
assert all(wt.values()) and all(g.values())
assert all(sum(wt[r]*r**k for r in S11)==S.Rational(1,k+1) for k in range(12))
for p in (S.Rational(2,5),-S.Rational(1,2)):
    S8=[r for r in T if r!=p]
    Y=(1-x)/p
    ys=[r/p for r in S8]
    U=[(y-1)/g[r] for y,r in zip(ys,S8)]
    assert all(U)
    # Local eight tests on exactly the actual non-p sites, no endpoint.
    feat=S.Matrix([[y**k*y*(y-1) for y in ys] for k in range(4)]
                  +[[g[p]/g[r]-y for r,y in zip(S8,ys)]]
                  +[[u*y**k for y,u in zip(ys,U)] for k in range(3)])
    assert feat.det()!=0
    for k in range(5):
        ell=lambda y:y**k
        e=S.Matrix([ell(y)/(u*prod(y-z for z in ys if z!=y)) for y,u in zip(ys,U)])
        want=(J(K(x)*ell(Y)*Y**(j+1)*(Y-1),x)*p**8 for j in range(4))
        assert list(feat*e)==[*want,-p**8*J(K(x)*ell(Y)*Y,x),0,0,0]
    for k in range(4):
        h=K(x)*x**k
        I=S.integrate(h,x)
        Q=S.expand(I-x*G5(x)*I.subs(x,1))
        assert Q.subs(x,0)==0 and Q.subs(x,1)==0
        phys=S.Matrix([wt[r]*Q.subs(x,1-r) for r in S8])
        want=(-p*J(h*(Y**(j+2)/S.Integer(j+2)-Y**(j+3)/S.Integer(j+3)),x)
              for j in range(4))
        assert list(feat*phys)==[*want,-p*J(h*Y**2/2,x),0,0,0]
print("signed exterior 11-site exact quadrature; two live scales including p<0")
print("true 8x8 moment duals; exact pure and mixed traces on 10 null-form basis checks")
print("physical lambda Q (local lambda Q/p): all 8 tests on 8 source basis checks")
