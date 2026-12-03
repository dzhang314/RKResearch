"""Characteristic-zero source equations, physical poles, and true earlier clock cubic."""
from hashlib import sha256
from pathlib import Path
from os import environ
import json
from sympy import Poly, Rational as Q, factor, expand, rem, symbols
alpha=Path(environ.get("RK_RESEARCH_DIR","/tmp/rk-moving/ai-generated/research"))/"erk11-fourteen-joint-positive-shifts"/"opening.json"
B=alpha.read_bytes()
assert sha256(B).hexdigest()=="cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8"
A0=json.loads(B)["A"]
z,s,X,h,t=symbols("z s X h t")
A=12*z*z-45*z+40
D=15*(z-2)**2
P0=3*z*z-15*z+20
P2=z*A-2*D
for i,j,f in ((5,0,z-2),(7,0,A),(7,3,P2)):
    a,b=A0[i][j]
    N=sum(Q(v)*z**k for k,v in enumerate(a))
    U=sum(Q(v)*z**k for k,v in enumerate(b))
    assert rem(U,f,z)==0 and Poly(N,z).gcd(Poly(f,z)).degree()==0
assert Poly(P0,z).discriminant()==-15
assert Q(A0[1][0][0][0])/Q(A0[1][0][1][0])==Q(2,3)
print("exact original physical poles at theta=0,2 and q=0,2; F=1 excluded over R")
g0=-Q(3,2)*z*z*(z-2)*sum(c*z**j for j,c in enumerate(
    [-600*s+8400,-3300*s-21850,10475*s+22470,-11160*s-11430,5715*s+2880,-1440*s-288,144*s]))
g1=-3*z*(z-2)*A*sum(c*z**j for j,c in enumerate([200,-105*s-305,155*s+150,-75*s-24,12*s]))
g2=-A*A*sum(c*z**j for j,c in enumerate([-60,30*s+55,-27*s-12,6*s]))
for i,g in enumerate((g0,g1,g2)):
    # Direct numerator of 16 z^2 D^5 [G(F)F^i - omega G(B)B^i].
    lhs=16*z*z*D**(2-i)*A**(i+1)*(A-D)*(A-s*D)
    rhs=z**(2-i)*A**3*(3*z*z*A*A-15*z*A*D+20*D*D)*2**(i+1)*(2-z)*(2-s*z)
    assert expand(lhs-rhs-16*P0*A*P2*g)==0
    assert Poly(g,z).degree()==9-i
print("all three original normalized contact numerators, with guarded common factor, degree 9/8/7")
H=66*h**4-132*h**3+84*h*h-18*h+1
R0=X**4-X**2*Q(2,3)*(2*h*h-4*h+3)+X*(1-h)-(132*h**3-246*h*h+114*h+1)/198
R1=X**3+4*X*X*(h-2)/5-3*X*(h-1)*(h+1)/5-2*h*(h-1)**2/5
td=10*(263043*h**3-507375*h*h+381015*h-367280)/1657083
S3=X**3+X**2*(876810*h**3/552361-1691250*h*h/552361+717689*h/552361-Q(2015717,1657083))+X*(-538560*h**3/552361+2399423*h*h/1657083-196762*h/552361+Q(184856,552361))+292585*h**3/1657083-194731*h*h/1657083-27304*h/552361-Q(4936,552361)
assert rem(R0+td*R1-(X+h-1)*S3,H,h)==0
assert Poly(H,h).gcd(Poly((R0+td*R1).subs(X,h),h)).degree()==0
assert Poly(H,h).count_roots(0,1)==4
print("the exact physical old quartic factors into the retained complementary contact and the three actual candidate labels")
