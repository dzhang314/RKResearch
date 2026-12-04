#!/usr/bin/env python3
from fractions import Fraction as Q
import sys
import sympy as sy
x,r,a,b,a0,a1,c0,c1,d0,d1,e0,f0,g0=sy.symbols('x r a b a0 a1 c0 c1 d0 d1 e0 f0 g0')
H=x-r
A=a0+a1*x
C=c0+c1*x; D=d0+d1*x
E=e0+(b/6-4*a1)*x; F=f0-4*d1*x; G=g0+(b/5-4*c1)*x
lam=C+b*D/5; gam=G+b*(F-H)/5
T=sy.expand(H*(C*D.diff(x)-D*C.diff(x))+C*F-D*G-C*H)
assert sy.Poly(T,x).nth(2)==-b*d1/5-c1
p={c1:-b*d1/5}
assert sy.expand(sy.diff(lam.subs(p),x))==0 and sy.expand(sy.diff(gam.subs(p),x))==0
assert sy.expand((T-lam*((d1-1)*H+F)+gam*D).subs(p))==0
J=sy.symbols('J')
LL,GG=sy.symbols('Lambda Gamma')
AA=H*A
if sys.argv[1]=='fast':
    y,z,w=sy.symbols('V Vprime Vsecond')
    Lr=x*H*D*w+(x*(H*D).diff(x)+x*F+(1-J)*H*D)*z
    LU=x*H*C*w+(x*(H*C).diff(x)+x*G+(1-J)*H*C)*z
    EL=sy.expand(C*Lr-D*LU-C*H*x*z)
    assert EL==sy.expand(x*T*z)
    K=x*H*LL*w+(x*LL+x*(GG+b*H/5)+(1-J)*H*LL)*z
    V=x*H*A*w+(x*(H*A).diff(x)+x*E+(2-J)*H*A)*z
    out=sy.expand(A*K-LL*V-A*b*H*x*z/5)
    expected=x*(GG*A-LL*(H*a1+E))-LL*H*A
    assert out==sy.expand(expected*z)
else:
    V=x**4+sum(ci*x**i for i,ci in enumerate(sy.symbols('v0:4')))
    op=lambda p,k:x*p.diff(x)+(k-J)*p
    W=H*D*V.diff(x)+F*V
    P=H*C*V.diff(x)+G*V
    out=sy.expand(C*op(W,1)-D*op(P,1)-C*H*x*V.diff(x))
    assert sy.expand(out-x*T*V.diff(x)-(C*op(F,1)-D*op(G,1))*V)==0
    K=H*LL*V.diff(x)+(GG+b*H/5)*V
    W=H*A*V.diff(x)+E*V
    out=sy.expand(A*op(K,1)-LL*op(W,2)-A*b*H*x*V.diff(x)/5)
    expected=x*(GG*A-LL*(H*a1+E))-LL*H*A
    assert sy.expand(out-expected*V.diff(x)-(A*op(GG+b*H/5,1)-LL*op(E,2))*V)==0
assert sy.degree(expected,x)<=2 and expected.subs(x,0)==LL*r*a0
print('compensated mixed fourth and paired fifth differential eliminations checked')
def mul(vals):
    prod=Q(1)
    for val in vals:prod*=val
    return prod
ys=list(map(Q,[0,-2,1,3,5]))
rr,uu=Q(7),ys[-1]
for a,b in [(Q(1),Q(2)),(Q(2),Q(-1)),(Q(3),Q(0))]:
    ell=lambda y:a+b*y
    aa=[ell(y)/mul(y-s for s in ys if y!=s) for y in ys]
    w=[(y-rr)/v for y,v in zip(ys,aa)]
    Sj=[sum(y**(j+1)/v for y,v in zip(ys[1:],w[1:])) for j in range(3)]
    nj=[sum((y-uu)*y**j/v for y,v in zip(ys,w)) for j in range(3)]
    assert Sj[0] and Sj[1]==rr*Sj[0] and Sj[2]==rr*Sj[1]
    if sys.argv[1]=='fast':
        assert nj[1]==(rr-uu)*Sj[0] and nj[2]==rr*nj[1]
        assert nj[0]*nj[2]-nj[1]**2==0
    else:
        aa2=[(y-rr)/v for y,v in zip(ys,w)]
        assert [sum(p*y**j for y,p in zip(ys,aa2)) for j in range(3)]==[0,0,0]
        trial=[(y-uu)/(y-rr) for y in ys]
        assert sum(p*v*(rr-y) for y,p,v in zip(ys,aa2,trial))==0
        assert (-rr)/w[0]==a/mul(-y for y in ys[1:])
print('literal terminal amplitude from the combined strict prefix Hankel moments checked')
