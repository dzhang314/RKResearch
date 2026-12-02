"""Independent integer-only regeneration: no symbolic source or fractions imported."""
from flint import fmpz_mpoly_ctx
C=fmpz_mpoly_ctx.get(('a','u'))
a,u=C.gens()
f=[
    10*(132*a**4-330*a**3+300*a**2-122*a+21),
    5*(132*a**4-330*a**3+297*a**2-119*a+21),
    3*(132*a**4-334*a**3+301*a**2-119*a+21),
    2*(127*a**4-329*a**3+301*a**2-119*a+21),
]
g=f[0].gcd(f[1]).gcd(f[2]).gcd(f[3])
assert g.degrees()==(0,0) and g
p=10*u*u-5*u+1
q=30*u*u
x=q-p
d=1-u
w=12*x*x-30*x*q*d+20*q*q*d*d
r=[q*f[i+2]-(q*u+p)*f[i+1]+p*u*f[i]for i in (0,1)]
# Multiply the canonical amplitude by 2*q^5*d^4 and divide the live u.
A=-1800*u**3*p*x*d**4*(q*f[1]-p*f[0])+x**3*w*(f[1]-u*f[0])
assert (r[0].degrees(),r[1].degrees(),A.degrees())==((4,3),(4,3),(4,13))
R=r[0].resultant(r[1],'u')
for s in r:
    V=s.resultant(A,'u')
    h=R.gcd(V)
    assert R.degrees()==(24,0) and V.degrees()==(64,0)
    assert h and h.degrees()==(0,0)
print('independent integer FLINT: all four terminal components coprime over Q; exact resultants and both gcds confirm')
