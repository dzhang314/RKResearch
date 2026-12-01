"""Actual early-origin and polar proper-repeat gates, with both real embeddings."""
from pathlib import Path
from runpy import run_path
import sys
from math import prod
from sympy import Poly, QQ, cancel, fraction, invert, rem, sqrt, symbols, together

base=Path(__file__).resolve().parent.parent
pref=base/"dirk14-eight-old-diffuse-d2-origin-return-prefix"
sys.path.insert(0,str(pref))
from causal import build, defect, ev, one, primitive, r, read_mark, t, x, zero

run_path(str(base/"dirk14-eight-old-diffuse-d2-origin-return-cap"/"replay.py"),run_name="__main__")
rr,xx=symbols("r x")
D=rr*rr-4*rr+1
p=rr*rr-3*rr+1
z0=-rr*(rr+1)/D
for a,b,c,g in [(1,rr,z0,1),(rr,1,z0,1),(z0,1,rr,p)]:
    q1,q2=[together(q).as_numer_denom()[0] for q in [b+c-a,5*b*c-a*a]]
    assert Poly(q1,rr).gcd(Poly(q2,rr)).monic()==Poly(g,rr,domain=QQ)
print("Exact same-label Lobatto alternatives: only polar third endpoint can have nonflat proper height.")

def mod(q):
    n0,d0=fraction(cancel(q))
    assert Poly(d0,xx).degree()==0
    assert Poly(d0,rr).gcd(Poly(p,rr)).degree()==0
    return rem(rem(n0,p,rr)*invert(d0,p,rr),p,rr)


xs,hs,rows,T,R=build()
z=xs[4]
sites=[zero,one,r,z]
ht=[hs[i] for i in [0,1,2,4]]
C=prod(t-u for u in sites)
l,n=defect(T,(t-x)*C,x),primitive((t-x)*C,x)
G,H=[read_mark(T,sites,ht,j,x) for j in [1,2]]
G[1]-=ev(R[1],x)
H[1]-=ev(R[2],x)
c0,c1,c2=[b-z*a for a,b in zip(G,H)]
new=c0*l*l-c1*n*l+c2*n*n
pured=mod(new.as_expr())
target=-(2*rr-1)*xx**5*(xx-1)*(xx-rr)*(xx-1-rr)**5/60
assert mod(pured-target)==0
for sign in [-1,1]:
    R0=(3+sign*sqrt(5))/2
    q1,q2=[Poly(q.subs(rr,R0),xx,extension=sqrt(5)) for q in [pured,target]]
    assert q1==q2 and q1.degree()==12 and q1.LC()
    assert q1.eval(0)==q1.eval(1)==q1.eval(R0)==q1.eval(1+R0)==0
print("Both real embeddings: actual combined X^2h-z Xh next-row condition has only collisions; no new pivot divided.")
