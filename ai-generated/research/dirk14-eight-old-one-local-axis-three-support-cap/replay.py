"""Finite exact test for the first nonflat one-axis S repeat after three."""
from itertools import permutations
from math import prod
from sympy import QQ, Rational, expand, sqrt, symbols
from pathlib import Path
from runpy import run_path
from sympy.polys.fields import field
from sympy.polys.rings import ring

K=QQ.algebraic_field(sqrt(5))
F, h = field("y", K)
Z,O=F.zero,F.one
R,t=ring("t", F)
a=F(K.from_sympy(sqrt(5)))
l,m=(O-a/5)/2,(O+a/5)/2
cc=[O,l,m]
ws={O:O/12,l:5*O/12,m:5*O/12}

def ev(p,z):
   return sum(a*(z**i if i else O)for (i,),a in p.items())
def jp(p,z):
   return sum(a*z**(i+1)/(i+1)for (i,),a in p.items())
def ip(xs,ys):
   return sum((r*prod((t-u)/(x-u)for u in xs if u!=x)for x,r in zip(xs,ys)),R.zero)
def Jsmall(p,z,s,T3,T4=Z):
   return jp(p,z)+s*(T3*p.get((3,),Z)+T4*p.get((4,),Z))
def root_triple(U,X,W):
    u,x,z=[h*a for a in [U,X,W]]
    su=u**3/(36*(u-1))
    sx=x**3*(2*u-x)/(36*(u-1)*(2*x-u))
    sz=-(ws[U]*su+ws[X]*sx)/ws[W]
    assert su and sx and sz
    T3=3*(u-2)*(u-1)
    C3=t*(t-1)*(t-u)
    C4=C3*(t-x)
    tu=(Jsmall((t**4)%C3,u,su,T3)-u**5/5)/su
    tx=(Jsmall((t**4)%C4,x,sx,T3)-x**5/5)/sx
    T4=tu+(tx-tu)*(z-u)/(x-u)
    S1=ip([Z,O,u],[Z,O/12,su]); S2=ip([Z,O,u,x],[Z,O/12,su,sx])
    ru=Jsmall(S1,u,su,T3)/su
    rx=Jsmall(S2,x,sx,T3)/sx
    R0=ru+(rx-ru)*(z-u)/(x-u)
    D=t*(t-u)*(t-x)*(t-z)
    eq1= Jsmall(D,z,sz,T3,T4)-6*sz*ev(D,O)
    S3=ip([Z,O,u,x,z],[Z,O/12,su,sx,sz])
    eq2= Jsmall(S3,z,sz,T3,T4)-sz*R0
    if W==O:
        assert not eq1 and not eq2
        assert not sx*(x-h)+su*(u-h)
        assert not sz+5*(su+sx)
        return True
    roots=eq1.numer.gcd(eq2.numer)
    assert roots.monic().as_expr()==h.as_expr()**4
    return False


def main():
    seen=[root_triple(*order) for order in permutations(cc)]
    assert sum(seen)==2
    print("Exact six chronological Lobatto assignments: endpoint first or second impossible; endpoint third has the earned balanced heights.")
    u,x=symbols("u x")
    assert expand(3*(u-2)*(u-1)-6*(1-u)*(1-x)-3*(u-1)*(u-2*x))==0
    p=Path(__file__).resolve().parent.parent/"dirk14-eight-old-two-active-copies-distinct-cap"/"identities.py"
    run_path(str(p),run_name="__main__")


if __name__=="__main__":
    main()
