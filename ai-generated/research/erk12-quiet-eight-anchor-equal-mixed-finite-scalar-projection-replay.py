"""Finite scalar support in both quiet eight equal-mixed orders: one unit witness."""
from hashlib import sha256
from math import prod
from pathlib import Path
import sys

from sympy import Matrix, Poly, cancel, numer, rem, symbols

prior=Path(sys.argv[1])
data=prior.read_bytes()
assert sha256(data).hexdigest()=="52e8032eef174d6800cf821b7effdbfd45c414f264bbe5eac87906c5269386e8"
old={}
exec(compile(data,str(prior),"exec"),old)

Y,a,m,s,p=symbols("Y a m s p")
D=132*Y**5-330*Y**4+300*Y**3-120*Y**2+20*Y-1
B=42*Y**4-84*Y**3+56*Y**2-14*Y+1
J=Y**2-s*Y+p
def coeff(f):
    r=Poly(rem(f,J,Y),Y)
    return Matrix((r.nth(0),r.nth(1)))
d,e,t=coeff(D),coeff(B),coeff(Y*D)
L=Matrix.hstack(d,-e).det()
H=Matrix.hstack(t,-e).det()
K=Matrix.hstack(d,t).det()
sub={s:3*a/(2*(2-m)),p:a*a*m/(2*(2-m))}
candidate=cancel(((a*L-H)*D.subs(Y,a)+K*B.subs(Y,a))/(a*a-s*a+p))
A=Poly(numer(cancel(candidate.subs(sub))),a,m).primitive()[1]
assert A.degree_list()==(12,4) and A.is_irreducible
assert Poly(A.as_expr(),a).LC()==91476*m**4

q,ar,mr,roles=(old[key] for key in ("p","ar","m","nodes"))
assert (q,ar,mr)==(113,58,28)
assert int(A.as_expr().subs({a:ar,m:mr}))%q==0
dv=old["dv"]
sj,pj=dv(3*ar,2*(2-mr)),dv(ar*ar*mr,2*(2-mr))
j=Poly(Y**2-sj*Y+pj,Y,modulus=q)
dl,hl,kl=(old["red"](z.subs({s:sj,p:pj})) for z in (L,H,K))
assert dl and (hl*pow(dl,-1,q))%q==dv(1,2)
hull=Poly((dl*Y-hl)*D+kl*B,Y,modulus=q).monic()
cub=hull.exquo(j*Poly(Y-ar,Y,modulus=q))
target=Poly(prod(Y-i for i in roles),Y,modulus=q)
assert cub==target
products=[prod(row)%q for row in old["results"]]
assert all(products)
print("quiet eight equal mixed finite scalar witness",q,ar,mr,dl,roles,products)
