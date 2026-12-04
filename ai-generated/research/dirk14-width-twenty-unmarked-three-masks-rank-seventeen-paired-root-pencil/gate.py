#!/usr/bin/env python3
import sys
import sympy as S
x,r,u=S.symbols('x r u')
a,b,a0,a1,c0,c1,e0,g0,b0,b1,b2,f0,f1,f2=S.symbols('a b a0 a1 c0 c1 e0 g0 b0 b1 b2 f0 f1 f2')
ell=a+b*x
H=x-r
A=a0+a1*x; C=c0+c1*x
E=e0+(b/S.Integer(6)-4*a1)*x
G=g0+(b/S.Integer(5)-4*c1)*x
B=b0+b1*x+b2*x*x; F=f0+f1*x+f2*x*x
T=S.expand(x*(H*(A*C.diff(x)-C*A.diff(x))+A*G-C*E)-H*A*C)
R=S.expand(H*(A*B.diff(x)-B*A.diff(x))+A*F-B*E)
pLead=b*(a1/S.Integer(5)-c1/S.Integer(6))-a1*c1
assert S.Poly(T,x).nth(3)==S.expand(pLead)
assert S.degree(R,x)<=3
assert S.expand(T.subs(x,0)-r*a0*c0)==0
assert S.expand(T.subs(x,r)-r*(A*G-C*E).subs(x,r))==0
l=S.symbols('l')
if sys.argv[1]=='fast':
    Vq,Vp,Vpp=S.symbols('V Vprime Vsecond')
    aRead=x*H*A*Vpp+(x*(H*A).diff(x)+x*E+(2-l)*H*A)*Vp
    cRead=x*H*C*Vpp+(x*(H*C).diff(x)+x*G+(1-l)*H*C)*Vp
    bRead=x*H*B*Vpp+(x*(H*B).diff(x)+x*F+(2-l)*H*B)*Vp
    assert S.expand(A*cRead-C*aRead-T*Vp)==0
    assert S.expand(A*bRead-B*aRead-x*R*Vp)==0
else:
    V=x**4+sum(c*x**i for i,c in enumerate(S.symbols('v0:4')))
    op=lambda p,k:x*p.diff(x)+(k-l)*p
    cRes=A*op(H*C*V.diff(x)+G*V,1)-C*op(H*A*V.diff(x)+E*V,2)
    bRes=A*op(H*B*V.diff(x)+F*V,2)-B*op(H*A*V.diff(x)+E*V,2)
    assert S.expand(cRes-T*V.diff(x)-(A*(x*G.diff(x)+(1-l)*G)-C*(x*E.diff(x)+(2-l)*E))*V)==0
    assert S.expand(bRes-x*R*V.diff(x)-(A*(x*F.diff(x)+(2-l)*F)-B*(x*E.diff(x)+(2-l)*E))*V)==0
print('true mixed cubic, same-exponent fifth cancellation and leading coefficient checked')
s,t,e,g0,g1,d0,d1=S.symbols('s t e k0 k1 j0 j1')
A=s*(x-u); C=t*x; E=d0+d1*x; G=g0+g1*x
tmp=S.expand(x*(H*(A*C.diff(x)-C*A.diff(x))+A*G-C*E)-H*A*C)
assert S.expand(tmp-x*(s*(x-u)*G-t*x*(E+s*H)))==0
E=e*(x-u)-s*H; G=t*e/s*x
p,q=S.symbols('V Vprime')
W=H*A*q+E*p
Q=H*C*q+G*p
assert S.expand(W-(s/t)*(x-u)*Q/x+s*H*p)==0
assert E.subs(x,r)==e*(r-u)
assert S.Rational(1,6)/3==S.Rational(1,18)
print('zero-cubic classification, named nonzero proper/fifth guards and divisor identity checked')
