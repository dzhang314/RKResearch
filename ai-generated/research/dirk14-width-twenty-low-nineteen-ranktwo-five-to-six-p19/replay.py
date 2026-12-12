#!/usr/bin/env python3
from hashlib import sha256
from itertools import combinations
from math import comb, lcm
from pathlib import Path
import sys

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

PIN = {
  "dirk14-width-twenty-low-nineteen-eight-ranktwo-groups-and-first-five":
     "63e41cf10ba99aa4ba54b27ce3ae18a618ccd9dafebd8c39ccec2a604e58fb97",
  "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-parametric-chronology":
     "4e4385ad36a17f8b4ba37f692a160ae14456eeffa9e578bfa9bd5ef5c2f30a45",
  "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-comparison-norm":
     "b0f149426965e78bd56daa3d39c60937237b21c5a8ff8a37fbe5db6c00f361c5",
}

def digest(data):
    return sha256(data).hexdigest()

def L(n):
    return [(-1)**(n+j)*comb(n,j)*comb(n+j,j) for j in range(n+1)]

def J(n):
    s = [a+b for a,b in zip(L(n)[1:]+[0], L(n+1)[1:])]
    assert all(x % 2 == 0 for x in s)
    return [x//2 for x in s]

def hull(T):
    return [a+T*b for a,b in zip(J(7), J(6)+[0])]

def key(x):
    return tuple(int(a) for a in x.to_list())

def split(R, polynomial, n):
    f = R(polynomial)
    lc, factors = f.factor()
    assert f.degree() == n and len(factors) == n
    assert all(q.degree() == 1 and e == 1 for q,e in factors)
    roots = sorted((-q[0]/q[1] for q,_ in factors), key=key)
    reconstruct = R([lc])
    for x in roots:
        reconstruct *= R([-x, 1])
    assert len(set(map(key, roots))) == n and reconstruct == f
    return roots

def value_coeff(R, r, other):
    f = R([0, 1]) * R([-r, 1])
    for s in other:
        f *= R([-s, 1])
    assert f.degree() == 6
    return sum(f[j]*r**(j+1)*pow(j+1, -1, 19) for j in range(7))

def value_expanded(r, other):
    e1 = sum(other)
    e2 = sum(a*b for a,b in combinations(other,2))
    e3 = sum(a*b*c for a,b,c in combinations(other,3))
    a,b,c,d = other
    e4 = a*b*c*d
    h = -10*r**4 + 14*e1*r**3 - 21*e2*r**2 + 35*e3*r - 70*e4
    return (r**3)*h*pow(420,-1,19)

def main():
    assert len(sys.argv) == 2
    root = Path(sys.argv[1])
    for dirname, expected in PIN.items():
        assert digest((root/dirname/"SHA256SUMS").read_bytes()) == expected
    p = 19
    fmpzctx = fmpz_mod_poly_ctx(p)
    U = fmpzctx([2,18,1])
    assert U.is_monic() and U.is_irreducible()
    F2 = fq_default_ctx(modulus=U,var="u",fq_type="FQ_NMOD")
    R2 = fq_default_poly_ctx(F2)
    t2 = 14+4*F2.gen()
    assert t2*t2+6*t2+18 == 0 and t2**p != t2
    h2 = R2(hull(t2))
    factors = h2.factor()[1]
    degrees = sorted(f.degree() for f,e in factors)
    assert degrees == [1,1,2,3] and all(e==1 for _,e in factors)
    m = 2*lcm(*degrees)
    assert m == 12
    F = fq_default_ctx(p,m,var="z",fq_type="FQ_NMOD")
    R = fq_default_poly_ctx(F)
    u,other_u = split(R,[2,18,1],2)
    assert u**p == other_u
    t = 14+4*u
    assert t*t+6*t+18 == 0 and t**p != t
    w = hull(t)
    assert J(7)[-1] == 6435 and int(6435)%p != 0
    roots = split(R,w,7)
    assert all(r != 0 and r**(p**m) == r for r in roots)
    seen = set()
    zeros = []
    for i,r in enumerate(roots):
        for others in combinations([j for j in range(7) if j!=i],4):
            role = (i,)+others
            assert role not in seen
            seen.add(role)
            row = [roots[j] for j in others]
            a, b = value_coeff(R,r,row), value_expanded(r,row)
            assert a == b
            if a == 0:
                zeros.append(role)
    assert len(seen) == 105
    print("parameter t=14+4u, u^2-u+2=0; relative degrees 1,1,2,3; absolute degree 12")
    print("lift-compatible distinct roots:",[key(r) for r in roots])
    print("roles=105; coefficient and symmetric primitive values agree")
    print("zero roles:",zeros)

if __name__ == "__main__":
    main()
