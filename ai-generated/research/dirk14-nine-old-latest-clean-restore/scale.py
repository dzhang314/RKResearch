"""Outward old-only Jacobi scale brackets, no assertion of a late tableau."""
from math import comb
from flint import arb, fmpq, ctx
from sympy import Poly, Rational as Q
from poly import ev,J
from replay import DATA,Z,validate
ctx.prec=512
J6=list(map(Q,("4/429","-24/143","150/143","-40/13","60/13","-24/7","1")))
assert all(sum(a/(i+j+3) for i,a in enumerate(J6))==0 for j in range(6))
# Scalar (1-s*t) transform then integration from t=0 to 1.
I=[sum(J6[j]*comb(j,k) for j in range(k,7))*(-1)**k/(k+1) for k in range(7)]
SCALES=(
    ("0.0640359955","0.2069393188","0.3719216606","1.0103834156"),
    ("0.0804282412","0.2311600054","0.3786580232","0.5816503470",
     "0.8011155629","0.9377567423"),
)
def aq(w):
    p=Q(str(w))
    return arb(fmpq(int(p.p),int(p.q)))


def box(entry):
    p=Poly(entry[3],Z)
    l,r=map(Q,entry[4:])
    assert p.count_roots(l,r)==1 and p.eval(l)*p.eval(r)<0
    s=p.eval(l)
    for i in range(252):
        m=(l+r)/2
        q=p.eval(m)
        assert q!=0
        if s*q<0:
            r=m
        else:
            l,s=m,q
    return aq(l).union(aq(r))


for entry,tubes in zip(DATA,SCALES):
    K,r,P=validate(entry)
    z=box(entry)
    def ar(v):
        a=arb(0)
        for t in v.to_list():
            a=a*z+aq(t)
        return a
    u,v=ev(J(P),K.one),ev(J(P),r)
    assert 0 not in ar(u)
    B=[ar(K.from_sympy(w)*(v-u*r**(i+1))) for i,w in enumerate(I)]
    Id=list(map(aq,I))
    deriv=[i*w for i,w in enumerate(B) if i]
    for c in tubes:
        l,h=aq(c)-aq("1e-9"),aq(c)+aq("1e-9")
        R=l.union(h)
        assert l>0 and 0 not in R-1 and 0 not in ar(r)*R-1
        assert ev(B,l)*ev(B,h)<0 and 0 not in ev(deriv,R)
        # The Jacobi polynomial is not in the derivative space alone.
        assert 0 not in ev(Id,R)
    print(entry[0]+":",len(tubes),"positive Jacobi scales with strict simple brackets and live primitive rank")
