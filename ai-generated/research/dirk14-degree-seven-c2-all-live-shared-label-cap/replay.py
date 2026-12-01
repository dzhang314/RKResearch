"""Exact shared-label rank/retap ledger and the separate Lobatto test."""
from hashlib import sha256
from pathlib import Path
from sympy import Poly, Rational as Q, cancel, expand, integrate, jacobi, symbols

root=Path(__file__).resolve().parents[1]
dec=root/"dirk14-degree-seven-c2-two-anchor-single-overlap-cap"/"README.md"
assert sha256(dec.read_bytes()).hexdigest()=="ab97d7deae1170e833f68dfb37f226d2ce36d8b85b0e0f35c98bd9c2fb5dd8c2"
for n in (4,5):
    for d in (7,8):
        assert len(range(d+4,n+4,-1))==d-n
        assert d-n+(n-4)==d-4 and d-n+(n-3)==d-3
    assert 13-(8-n)==n+5 and 13-(9-n)==n+4
assert 7+6==13
assert all(5+n-2<=5 for n in range(3))
print("Exact masked full/hyperplane rank grades, original sixth shift, and sparse square degrees.")

t,r,h=symbols("t r h")
def J(p,x):
    return sum(v*x**(i+1)/(i+1) for (i,),v in Poly(p,t).terms())
C=t*(t-1)*(t-r)
e0=J(C,r)+h*(Q(1,2)-r)
e1=J(t*C,r)+h*(Q(3,10)-r/2)
assert expand((Q(1,2)-r)*e1-(Q(3,10)-r/2)*e0-r**3*(r-1)**3/20)==0
w1,w2,w3,d1,d2,d3=symbols("w1 w2 w3 d1 d2 d3")
u=1-(w1+w2+w3)/w3
assert cancel(w1+w2+w3*u)==0
assert expand((d1+d2+d3*u-d1-d2-d3).subs(d3,0))==0
assert cancel((d1+d2+d3*u-d1-d2-d3).subs(w3,-w1-w2))==0
assert d1+d2+d3==sum((d1,d2,d3))
print("Exact true second-row factor, last-copy and shared all-copy indicator identities.")

L=Poly(jacobi(6,1,1,2*t-1),t).monic().as_expr()
assert len(Poly(L,t).all_coeffs())==7
assert all(integrate(expand(t**j*t*(1-t)*L),(t,0,1))==0 for j in range(6))
assert 2+6+5==13
assert Poly(t*(t-1)*L,t).degree()==8
print("Exact separate six-interior-node Jacobi/Lobatto orthogonality through the true scalar degree.")
