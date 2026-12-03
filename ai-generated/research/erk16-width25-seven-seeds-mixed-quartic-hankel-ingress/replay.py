#!/usr/bin/env python3
from flint import fmpq, fmpq_mpoly_ctx, fmpq_poly
X=fmpq_poly([0,1])
def jac(n):
    R=(X*(1-X))**(n+1)
    for _ in range(n):R=R.derivative()
    J,rem=divmod(R,X*(1-X));assert rem.is_zero();J/=J[n]
    assert all((X*(1-X)*X**i*J).integral()(1)==0 for i in range(n))
    return J

B={n:jac(n) for n in range(5,10)}
beta={6:fmpq(4,65),7:fmpq(21,340),8:fmpq(20,323)}
for n in (6,7,8):
    assert X*B[n]==B[n+1]+fmpq(1,2)*B[n]+beta[n]*B[n-1]
assert all(int(c.denominator)%103 for J in B.values() for c in J)
assert all(int(t.numerator)%103 and int(t.denominator)%103 for t in beta.values())
C=fmpq_mpoly_ctx.get(('s','t','z','h9'))
s,t,z,h9=C.gens()
h8=h9*(s+z)
h7=h9*(beta[8]+s*z+t)
h6=h9*(beta[7]*s+t*z)
h5=h9*beta[6]*t
T=h5/beta[6]
D=h6-beta[7]*h8
E=T-beta[7]*h9
L=h7-beta[8]*h9-T
assert D==z*E and L*E**2-D*(h8*E-D*h9)==0
print('exact beta recurrences 4/65, 21/340, 20/323; homogeneous split gate')
