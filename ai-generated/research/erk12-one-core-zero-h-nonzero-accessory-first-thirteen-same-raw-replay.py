"""Exact first13 same-clock raw11/12 relay; the first-eleven provider is unchanged."""
from hashlib import sha256
from itertools import permutations
from math import prod
from pathlib import Path
import sys

from sympy import Poly, symbols

prior = Path(sys.argv[1])
source = prior.read_bytes()
assert sha256(source).hexdigest() == "cc5fa7dd6c2c3237446f245157b0cc7b208e0aff16b680b8b4377e6ecce9ca33"
sys.argv = [str(prior), *sys.argv[2:]]
old = {"__name__": "__main__", "__file__": str(prior)}
exec(compile(source,str(prior),"exec"),old)

p = 283
old["setup"](p,[69,106,142,178,215])
grid=old["roots"]
inv,beta = old["inv"],old["bw"]
X=symbols("X")

def hull(labels):
    return Poly(prod(X-y for y in labels),X,modulus=p)

def rows(a,c,d,u,t):
    M=lambda y:old["M"](a,y)*inv(120)%p
    L=lambda y:old["L"](y,a)*inv(120)%p
    slope=(a-u)*(a-t)+u*t
    R1=lambda y:(y*slope-a*u*t)*inv(4*t*(2*u-a))%p
    assert slope*a*u*t%p and all(R1(y) for y in (*grid,1))
    theta=(1-a*inv(2*t))%p
    V=lambda y:beta(y)*((y-a)*(y-a*inv(2))-theta*L(y)*inv(R1(y)))%p
    assert V(c) and V(d)
    # Each actual living density is Z_y=S_y/(y-x), in one common scale.
    D={y:-M(y)*(y-a)*R1(y)*inv(L(y)*prod(y-z for z in grid if y!=z))%p
       for y in (c,d,u,t)}
    D[a]=-sum(D.values())%p

    def integral_cardinal(y,z):
        fwd=(0,*(1-i for i in grid if i!=y))
        F=hull(fwd)
        return sum(int(F.nth(i))*pow(1-z,i+1,p)*inv(i+1) for i in range(6))*inv(prod(1-y-v for v in fwd))%p

    coeff={y:-D[y]*hull(v for v in grid if v!=y).as_expr() for y in grid}
    J=lambda z: sum(coeff[y]*integral_cardinal(y,z)*inv(beta(y)*M(y)) for y in grid)
    mass=sum(coeff.values())
    f=Poly((X-c)*(c-d)*V(c)*J(c)-(X-d)*mass,X,modulus=p)
    g=Poly((X-d)*(d-c)*V(d)*J(d)-(X-c)*mass,X,modulus=p)
    return f,g

units=[]
for role in permutations(grid):
    a,c,d,u,t=role
    if c<d and u<t:
        f,g=rows(*role)
        assert (f.degree(),g.degree())==(5,5)
        u0=f.resultant(g)%p
        assert u0, role
        units.append(u0)
assert (len(units),prod(units)%p)==(30,157)
print("first-thirteen same exterior 11/12",p,len(units),prod(units)%p)
