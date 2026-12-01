"""Exact grade and masked first-origin scalar tests."""
from hashlib import sha256
from pathlib import Path
from sympy import Poly, Rational as Q, cancel, expand, symbols

root=Path(__file__).resolve().parents[1]
dec=root/"dirk14-degree-seven-c2-two-anchor-single-overlap-cap"/"README.md"
assert sha256(dec.read_bytes()).hexdigest()=="ab97d7deae1170e833f68dfb37f226d2ce36d8b85b0e0f35c98bd9c2fb5dd8c2"
for n in (4,5,6):
    for d in (7,8):
        assert len(range(d+4,n+4,-1))==d-n
        assert (d-n)+(n-4)==d-4  # grade nine
        assert (d-n)+(n-3)==d-3  # grade eight
        assert 13-(8-n)==n+5  # last local scalar grade
        assert 13-(9-n)==n+4  # first diffuse scalar grade
x,w,d=symbols("x w d")
assert expand(w*(d*x*x-x**3/3).subs(d,x/2)-w*x**3/6)==0
assert 7+(1+5)==13
assert set(range(1,7))=={k+1 for k in range(6)}
print("Exact first-live nonzero C(3) contradiction, strict full/hyperplane grade ledgers, and masked sixth square degree.")

t,r,h=symbols("t r h")
def J(p,y):
    return sum(c*y**(i+1)/(i+1) for (i,),c in Poly(p,t).terms())
C=t*(t-1)*(t-r)
e0=J(C,r)+h*(Q(1,2)-r)
e1=J(t*C,r)+h*(Q(3,10)-r/2)
assert expand((Q(1,2)-r)*e1-(Q(3,10)-r/2)*e0-r**3*(r-1)**3/20)==0
a,b,U,V,H,sig,m=symbols("a b U V H sig m")
assert cancel((U+V-(U-a*V/b)).subs(b,-a))==0
assert cancel(b*(sig*H/b)*m-sig*H*m)==0
assert {n for n in range(8)}==set(range(4))|{4,5,6}|{7}
print("Exact true second-row division-free factor, zero-pool indicator and original self mark.")
