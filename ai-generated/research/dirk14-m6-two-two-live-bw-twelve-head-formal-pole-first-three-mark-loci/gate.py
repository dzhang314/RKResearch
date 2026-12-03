#!/usr/bin/env python3
"""Exact first/second/third mark coefficients and protected singular exclusions."""
from fractions import Fraction as F
from hashlib import sha256
import json,sys
from direct_rf import R, trim,add,mul,scale,divrem,gcd
assert sys.argv[1:] in (["fast"],["direct"])
direct=sys.argv[1:]==["direct"]
D=trim([1,-27,225,-825,1485,-1287,429])
dstar=trim([5,-14,5]); gold=trim([1,-3,1])
E=trim([-5220,75000,-365750,792000,-782925,288002])
def digest(a):
    return sha256(json.dumps(a,separators=(',',':')).encode()).hexdigest()
def vecs(a): return [str(t) for t in a]

if direct:
    x=R([0,1]); q=x*x-4*x+1; y=-x*(x+1)/q
    X=(R(1),x,y)
    S=(R(1),x**3*(x-2)/(1-2*x),x**3*(x-2)*(x+1)**2*(5*x*x-14*x+5)/q**4)
    guards=(((2*x-1)*q**5,x**3*(x-2)**2*(x-1)),
           (x*q**5,(x-1)*(2*x-1)),
           (x*(x+1)**4*(2*x-1)*q,x-1))
    B=[]
    for mi,(clear,exit) in enumerate(guards):
        j,k=[i for i in range(3) if i!=mi]; z,w,r=X[j],X[k],X[mi]
        C=[]
        for n in range(6):
            b=clear*(S[k]*(w-r)*z**n-S[j]*(z-r)*w**n)/(exit*r**n)
            assert b.q==(1,) and all(v.denominator==1 for v in b.p)
            C.append(b.p)
        B.append(C)
    def norm(C,Q):
        assert len(Q)==3
        p0,p1,p2=Q
        coeff=[() for _ in range(1+max(map(lambda t:len(t)-1,C)))]
        for n,b in enumerate(C):
            fa=(F(0),)*n+D[n+1:]
            for k,v in enumerate(b): coeff[k]=add(coeff[k],scale(fa,v))
        # Pure exact h0+h1*x remainder, evaluated by Horner over Q[a]
        # with x^2=-(p0+p1*x)/p2. Product by its quadratic conjugate.
        h0,h1=(),()
        for cc in coeff[::-1]:
            h0,h1=add(cc,scale(h1,-p0/p2)),add(h0,scale(h1,-p1/p2))
        out=add(add(mul(h0,h0),scale(mul(h0,h1),-p1/p2)),scale(mul(h1,h1),p0/p2))
        return scale(out,p2**(len(coeff)-1))
else:
    import sympy as S0
    x,a=S0.symbols("x a"); q=x*x-4*x+1; y=-x*(x+1)/q
    X=(1,x,y)
    S=(1,x**3*(x-2)/(1-2*x),x**3*(x-2)*(x+1)**2*(5*x*x-14*x+5)/q**4)
    guards=(((2*x-1)*q**5,x**3*(x-2)**2*(x-1)),
           (x*q**5,(x-1)*(2*x-1)),
           (x*(x+1)**4*(2*x-1)*q,x-1))
    B=[]
    for mi,(clear,exit) in enumerate(guards):
        j,k=[i for i in range(3) if i!=mi]; z,w,r=X[j],X[k],X[mi]
        C=[]
        for n in range(6):
            b=S0.Poly(S0.cancel(clear*(S[k]*(w-r)*z**n-S[j]*(z-r)*w**n)/(exit*r**n)),x,domain=S0.ZZ)
            C.append(trim(b.all_coeffs()[::-1]))
        B.append(C)
    def poly(v,var):
        return sum(S0.Rational(str(c))*var**i for i,c in enumerate(v))
    def norm(C,Q):
        h=sum(a**i*poly(D[i+1:],a)*poly(b,x) for i,b in enumerate(C))
        return trim(S0.Poly(S0.resultant(h,poly(Q,x),x),a,domain=S0.QQ).all_coeffs()[::-1])

print("Integer clock coefficient SHA256",digest([[vecs(p) for p in c] for c in B]))
want=((9,9,9,9,9,10),(10,9,8,7,6,5),(11,11,11,11,11,12))
assert [tuple(len(b)-1 for b in c) for c in B]==list(want)
assert [B[0][5][-1],B[1][0][-1],B[2][5][-1]]==[-20,-2,4]
print("Full degrees 10,10,12 with leading coefficients -20*429*a^5,-2*f_0,4*429*a^5.")
tests=[norm(C,Q) for C in B for Q in (gold,dstar)]
assert len(tests)==6 and all(gcd(H,D)==(1,) for H in tests)
assert tests[-1]==scale(mul(E,E),6718464)
print("Exact resultant of third mark and 5*X^2-14*X+5 is the stated square; all six gcds with D are one.")
print("Six characteristic-zero resultant SHA256",digest([vecs(z) for z in tests]))
