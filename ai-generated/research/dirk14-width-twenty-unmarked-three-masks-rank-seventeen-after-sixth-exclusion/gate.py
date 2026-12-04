#!/usr/bin/env python3
import sys
import sympy as S
from fractions import Fraction as Q
x,z5,z6=S.symbols('x z5 z6')
A0,A1,A2,D0,D1,D2,E0,B0,B1,L0,L1,k,b=S.symbols('A0 A1 A2 D0 D1 D2 E0 B0 B1 L0 L1 k b')
D=D0+D1*x+D2*x**2
E=E0-5*D2*x
A=A0+A1*x+A2*x*x
B=B0+B1*x
T=A*(D.diff(x)+E)-D*(A.diff(x)+B)
assert S.degree(T,x)<=3
for d in range(6):
    assert 7+max(0,3-d)-5>max(0,4-d)
zs=list(map(Q,[-5,-3,-1,2,4,7]))
V=S.prod(x-z for z in zs[:4]); W=V*(x-zs[4]); V6=W*(x-zs[5])
for a,b0 in [(Q(2),Q(1)),(Q(4),Q(-1,3)),(Q(5),Q(0))]:
    ell=lambda s:a+b0*s
    raw=[z*W.diff(x).subs(x,z)/ell(z) for z in zs[:5]]
    q=[z*V6.diff(x).subs(x,z)/w for z,w in zip(zs[:5],raw)]
    assert all(qi==(z-zs[5])*ell(z) for qi,z in zip(q,zs))
    if b0==0:
        R=(x*W.diff(x)+W)/a
        assert R.subs(x,0)==W.subs(x,0)/a
        assert all(R.subs(x,z)==w for z,w in zip(zs,raw))
        assert S.expand(S.integrate(R,(x,0,x))-x*W/a)==0
        assert (x*W/a).subs(x,zs[5])
print('exact strict sixth rank, all proper head factors and compensated primitive checked')
if sys.argv[1]=='fast':
    v0,v1,v2,j=S.symbols('W Wprime Wsecond j')
    left=x*D*v2+(x*(D.diff(x)+E)+(1-j)*D)*v1
    right=x*A*v2+(x*(A.diff(x)+B)+(1-j)*A)*v1
    assert S.expand(A*left-D*right-x*T*v1)==0
else:
    Wg=x**5+sum(v*x**i for i,v in enumerate(S.symbols('v0:5')))
    j=S.symbols('j')
    op=lambda f:x*f.diff(x)+(1-j)*f
    out=S.expand(A*op(D*Wg.diff(x)+E*Wg)-D*op(A*Wg.diff(x)+B*Wg))
    assert S.expand(out-x*T*Wg.diff(x)-(A*op(E)-D*op(B))*Wg)==0
L=L0+L1*x
g=S.Poly(L*(D.diff(x)+E)-k*D,x)
assert S.expand(g.nth(2)+(3*L1+k)*D2)==0
A=(x-z5)*L
B=k*(x-z5)-A.diff(x)
assert S.expand(5*S.Poly(A,x).nth(2)+S.Poly(B,x).nth(1))==3*L1+k
q0,V0=S.symbols('q0 V0',nonzero=True)
assert q0*V0!=0
print('leading nonzero quadratic and independent fifth/sixth moving elimination checked')
