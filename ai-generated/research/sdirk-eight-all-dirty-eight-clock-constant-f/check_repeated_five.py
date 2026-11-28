#!/usr/bin/env python3
"""Exact repeated quasi-Legendre quartic / five-singleton prefix exclusion."""
from sympy import QQ, Poly, Rational as Q, discriminant, gcd, invert, resultant, symbols

z,eta=symbols("z eta")
P=lambda f: Poly(f,z,domain=QQ)
L3=P(z**3-Q(3,5)*z)
L4=P(z**4-Q(6,7)*z*z+Q(3,35))
W=(L3.diff()*L4-L3*L4.diff()).monic()
assert W==P(z**6-Q(33,35)*z**4+Q(9,35)*z*z+Q(9,175))
for bad in (W.diff(),L3,L4,L4.diff(),P(z),P(z-1),P(z+1)):
    assert gcd(W,bad).degree()==0
pdisc=Poly(20480*eta**6+26880*eta**4+49392*eta**2+84035,eta,domain=QQ).monic()
quartic=L3.as_expr()-eta*L4.as_expr()
assert Poly(discriminant(quartic,z),eta,domain=QQ).monic()==pdisc
assert Poly(resultant(W.as_expr(),quartic,z),eta,domain=QQ).monic()==pdisc
assert gcd(pdisc,pdisc.diff()).degree()==0
print("critical/discriminant sextics squarefree; all critical guards units")

# After (x-z)^2 is removed, sum and product of the two simple roots.
S=(L4*invert(L3,W)-2*P(z)).rem(W)
T=(Q(3,35)*invert(P(z*z),W)).rem(W)
roles=((Q(1,2),Q(1,2),0),(2,-1,0),(Q(1,4),Q(1,4),Q(1,2)),(4,-1,-2))

# Repeated root UNUSED: both D labels are these two simple roots.
X=(P(z)-L4*invert(L4.diff(),W)).rem(W)
for a,b,c in roles:
    N=((X-c)**2-(a+b)*S*(X-c)+a*b*S*S+(a-b)**2*T).rem(W)
    assert gcd(N,W).degree()==0
    print("unused repeated root: role",a,b,c,"gcd degree 0")

# Repeated root USED: one D is the double root z, one is the root w of
# w^2-S*w+T; the remaining simple root S-w is the other root of N.
class A:
    def __init__(self,c=0,d=0):
        self.c=P(c).rem(W)
        self.d=P(d).rem(W)
    def __add__(self,b):
        if not isinstance(b,A):
            b=A(b)
        return A(self.c+b.c,self.d+b.d)
    __radd__=__add__
    def __neg__(self):
        return A(-self.c,-self.d)
    def __sub__(self,b):
        return self+-b
    def __rsub__(self,b):
        return -self+b
    def __mul__(self,b):
        if not isinstance(b,A):
            b=A(b)
        return A(self.c*b.c-self.d*b.d*T,self.c*b.d+self.d*b.c+self.d*b.d*S)
    __rmul__=__mul__
    def __pow__(self,n):
        y=A(1)
        for _ in range(n):
            y=y*self
        return y
    def __truediv__(self,b):
        return self*Q(1,b)
    def norm(self):
        return (self.c**2+self.c*self.d*S+self.d**2*T).rem(W)

a,w=A(z),A(0,1)
s=A(S)-w
def J(t):
    return t**3/3-(a+s)*t**2/2+a*s*t+Q(1,3)+(a+s)/2+a*s
def L(t):
    return t**4-6*t**2/7+Q(3,35)
for A0,B0,C0 in roles:
    for A1,B1 in ((A0,B0),(B0,A0)) if A0!=B0 else ((A0,B0),):
        y=A1*a+B1*w+C0
        N=(L(a)*J(s)*(s-y)-L(s)*J(a)*(a-y)).norm()
        assert gcd(N,W).degree()==0
        print("used repeated root: role",A1,B1,C0,"gcd degree 0")
