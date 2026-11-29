"""Exact Radau identities over Q(eta)[x]/(10x^2-12x+3)."""
from sympy import QQ, Poly, symbols, cancel, fraction
x,eta=symbols("x eta")
K=QQ.frac_field(eta)
q=Poly(10*x*x-12*x+3,x,domain=K)
y=QQ.to_sympy(QQ(6,5))-x
def test(v):
    n,d=fraction(cancel(v))
    den=Poly(d,x,domain=K)
    assert den.gcd(q).degree()==0
    assert not Poly(n,x,domain=K).rem(q)
def card(x,y):
    return (QQ.to_sympy(QQ(1,3))-y/2)/(x*(x-y))
qx=card(x,y);qy=card(y,x);rho=-qy/qx
lam=-y**3/(6*eta*(eta-y))
dy=y/2+y*y/(6*(eta-y))
dx=1-x
axy=(x*x/2-dx*x)/y+rho*y*y/(6*(eta-y))
for m in (2,3,4):
    ey=m*(lam*eta**(m-1)+dy*y**(m-1))-y**m
    ex=m*(rho*lam*eta**(m-1)+axy*y**(m-1)+dx*x**(m-1))-x**m
    if m<4: test(ey);test(ex)
    else:test(ex-rho*ey)
print("Q(eta)[x]/(10x^2-12x+3): C2,C3 at both Radau rows; E4(x)=rho E4(y)")
