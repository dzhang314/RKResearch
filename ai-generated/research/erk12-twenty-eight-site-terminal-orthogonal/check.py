"""Exact exterior elimination for the movable-eight / truthful-five eight-site chart."""
from pathlib import Path
import sys
from sympy import (symbols, Poly, QQ, CRootOf, Rational, expand, factor, gcd,
                   rem, integrate)
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-twenty-seven-lobatto-eight-forward-exit'))
from forward import GEN_BITS,NULL_BITS
x,d=symbols('x d')
P=24*x**3-55*x**2+40*x-10
Q=48*x**3-123*x**2+100*x-29
t=2*x-1
R=expand(t*(t**4-Rational(10,11)*t*t+Rational(5,33))/32)
assert Poly(R,x).LC()==1 and Poly(R,x).degree()==5
assert all(integrate(x*(1-x)*R*x**i,(x,0,1))==0 for i in range(5))
S=x*R
ell=[sum(c*d**j for j,c in enumerate(row))for row in NULL_BITS]
LS=factor(sum(Poly(S,x).nth(i)*v for i,v in enumerate(ell,1)))
assert expand(LS-(980*d**3-1191*d**2+392*d-17)/44)==0
H=[sum(c*x**i*d**j for i,row in enumerate(bits,1)for j,c in enumerate(row))for bits in GEN_BITS]
K=[integrate(h,(x,0,x))for h in H]
U=[d*(d*d+3*d-3),-d*(2*d-1)*(44*d*d-89*d+38),-20*d*(d*d+3*d-3)]
F=[expand(u*S-LS*k)for u,k in zip(U,K)]
# The second exterior case, x_l=d with Q(x_l)=0.
rq=factor(rem(F[0].subs(d,x),Q,x))
assert expand(rq-(50075689785*x**2-60673390364*x+22360658191)/19931332608)==0
assert gcd(rq,Q)==1
# The first exterior case, x_l=d_* (the unique real root of P).
pp=Poly(P,x)
assert pp.is_irreducible and pp.count_roots()==1
e=CRootOf(P,0)
A=QQ.algebraic_field(e)
def restrict(f):
    r=Poly(rem(f,P,x),d)
    return Poly.from_list([A.convert(c.subs(x,e))for c in r.all_coeffs()],d,domain=A)
r=restrict(F[0]).gcd(restrict(F[1])).monic()
assert r==Poly(d-e,d,domain=A)
print('exact monic continuous Lobatto R5; x_l=d=d_# gcd unit; x_l=d_* gcd d-d_*')
