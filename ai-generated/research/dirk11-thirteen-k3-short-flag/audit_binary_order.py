"""Compare four-convolution products to independent power-basis division."""
import json
from pathlib import Path
from random import Random

from flint import fmpz_mod_poly_ctx, fmpq_poly
from binary_order import binary_product, from_power_basis

rng=Random(1129049)
def power(f,c):
    # Horner implementation independent of the product adapter.
    n=len(f)-1
    out=[0]*n
    out[0]=int(c[0])
    for j in range(1,n):
        for i in range(1,j+1):
            out[i]+=int(c[j])*f[j-i]
    return out

for n in range(2,11):
    for k in range(12):
        f=[rng.randint(1,10),*[rng.randint(-25,25) for _ in range(n)]]
        a,b=([rng.randrange(-2**32,2**32) for _ in range(n)] for _ in range(2))
        z=binary_product(f,a,b)
        D=fmpq_poly(f[::-1])
        assert (fmpq_poly(power(f,a))*fmpq_poly(power(f,b)))%D==fmpq_poly(power(f,z))
        P=[rng.randint(-500,500) for _ in range(n)]
        coords,den=from_power_basis(f,P)
        lhs=power(f,coords); rhs=[x*den for x in P[:len(lhs)]]
        assert lhs==rhs
print("108 exact signed nonmonic cases agree with rational polynomial division.")

path=Path(__file__).resolve().parent.parent/"dirk11-thirteen-k3-unramified-9049"/"d360.json"
f=list(map(int,json.loads(path.read_text())))[::-1]
q=9049**4
R=fmpz_mod_poly_ctx(q)
D=R(f[::-1])*pow(f[0],-1,q)
for _ in range(4):
    a,b=([rng.randrange(-2**120,2**120) for _ in range(360)] for _ in range(2))
    z=binary_product(f,a,b)
    assert R(power(f,a)).mul_mod(R(power(f,b)),D)==R(power(f,z))
print("4 dense signed D360 cases agree with independent quotient reduction mod 9049^4.")
