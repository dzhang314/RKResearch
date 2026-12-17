"""First-proper13: actual raw10 clock gate, no pooled-head profile assumption."""
from hashlib import sha256
from pathlib import Path
import sys

from sympy import Poly

prior=Path(sys.argv[1])
source=prior.read_bytes()
assert sha256(source).hexdigest()=="fffe1db83b8c851a7a82a4bc2a06de599774d46b5d10fea6b6ab6909c40e3922"
sys.argv=[str(prior),*sys.argv[2:]]
base={"__name__":"__main__","__file__":str(prior)}
exec(compile(source,str(prior),"exec"),base)

d3=base
old=d3["old"]
p,X,hull,solve=old["p"],old["X"],old["hull"],old["solve"]
one=hull(())
assert p==283

def unit_inverse(f,W):
    if f.gcd(W).degree()!=0:
        raise ValueError("quotient unit")
    return f.invert(W)


from functools import cache
from math import prod

@cache
def gate(rr):
    a,c,d,u,t=rr
    _,q,r1,_,_=old["moments"](*rr)
    ya=hull((a,))
    cy=hull((0,))
    N=d3["atom"](rr,(0,1,2))[0].exquo(ya)
    R1=r1*hull((q,))
    (w1,w0),_,_=old["two_off"](*rr)
    W=Poly(X**2+w1*X+w0,X,modulus=p)
    nr_inv=unit_inverse(N.rem(W),W)
    Q0=cy-a*old["inv"](2)*one
    L4=-N*Q0-old["inv"](6)*cy*ya**2*R1
    l4unit=int(W.resultant(L4.rem(W)))%p
    if not l4unit:
        raise ValueError("late two equal-read cofactor")
    Q=(-L4*nr_inv).rem(W)
    assert (int(Q.eval(a))-a*old["inv"](2))%p==0
    cd=hull((c,d))
    ell=(cd*unit_inverse(R1,W)).rem(W)
    factor=(cd*R1*nr_inv).rem(W)
    assert factor.degree()<=0
    lam=int(factor.nth(0))
    theta=(1-a*old["inv"](2*t))%p
    B=(c+d)*one-2*cy-theta*ell
    F=(ya*cd*R1-B*N)*Q-(B-lam*ya)*L4
    R=F.exquo(W*ya)
    assert R.degree()<=2
    return R,l4unit

roles=[(rr,None) for rr in old["roles"]]
checks=[(rr,j) for rr in old["roles"] for j in range(1,5)]

def guards(rr,j):
    R,lu=gate(rr)
    return lu*int(R.nth(2))%p

def anchors(rr,j):
    R,_=gate(rr)
    # a itself is excluded by the real inlet's KA equality on the two raws.
    return prod(int(R.eval(i)) for i in (0,1,*rr[1:]))%p

def half(rr,j):
    R,_=gate(rr)
    return int(R.eval((1+rr[j])*old["inv"](2)%p))%p

assert old["receipt"]("first13 common actual raw10 usual",[
    (roles,guards),
    (roles,anchors),
    (checks,half),
])==[(30,102,1),(30,145,2),(120,161,4)]
