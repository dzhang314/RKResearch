#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product
import sys
mode=sys.argv[1]
def prod(xs):
    y=F(1)
    for x in xs:y*=x
    return y
z=list(map(F,[-4,1,3,-2,7]))
vp=lambda i,n:prod(z[i]-z[j] for j in range(n) if i!=j)
for p0,p1 in [(F(1),F(0)),(F(3),F(1)),(F(1),F(-2))]:
    q=[p0+p1*x for x in z[:4]]
    assert all(q)
    w=[x*vp(i,4)*(x-z[4])/q[i] for i,x in enumerate(z[:4])]
    assert all(w)
    if mode=='fast':
        assert [sum(x**(1+j)*(x-z[4])/wi for x,wi in zip(z,w)) for j in (0,1)]==[0,0]
    else:
        # Evaluate the two exact degree-two interpolation identities, not a fit.
        for j in (0,1):
            for t in (-3,0,2,5):
                values=[x**j*q[i] for i,x in enumerate(z[:4])]
                got=sum(vi*prod(F(t)-z[k] for k in range(4) if k!=i)/vp(i,4) for i,vi in enumerate(values))
                assert got==F(t)**j*(p0+p1*t)
    for a in (1,2):
        for i,x in enumerate(z[:4]):
            derivative=x**a*vp(i,5)
            assert derivative/(x**(a-1)*w[i])==q[i]
print('exact fifth barycentric ratio with both literal head exponents and no charge at proper knots checked')

for lam,mu,rho,tau in product(map(F,[-3,0,2]),repeat=4):
    # Degrees 0,1,2 are the outgoing NQ contribution. Only the top input
    # can produce degree 3 under a subsequent N, and Y raises exactly one.
    U=[lam,mu,rho]
    if mode=='fast':
        cubic=(tau-1)*rho
    else:
        N=[[F(1),F(-2),F(2)],[F(0),F(1),F(-3)],[F(0),F(0),F(5)],[F(0),F(0),tau]]
        out=[sum(a*b for a,b in zip(row,U)) for row in N]
        for i,v in enumerate([F(0)]+U):out[i]-=v
        cubic=out[3]
    v3=vp(3,4)
    z4=z[3]
    base,head=F(-3),F(5)
    projected=cubic*head*v3
    square=projected/(-base*z4*v3)
    assert square==(1-tau)*(head/base)*rho/z4
    if not rho:
        assert not cubic and not square
print('signed cubic commutator coefficient and exact fourth diagonal squared checked')
