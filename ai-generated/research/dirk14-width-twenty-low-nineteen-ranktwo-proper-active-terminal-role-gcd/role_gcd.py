#!/usr/bin/env python3
"""Fixed p107 homogeneous gcd for a proper-active Radau terminal."""
from hashlib import sha256
from math import comb
from pathlib import Path
import sys

from flint import fmpz_poly, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

P = 107
MODULI = (
    (17, 1), (72, 1), (79, 76, 65, 1), (97, 38, 106, 1),
    (39, 69, 13, 93, 1),
)
PINS = (
    ("dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-parametric-chronology",
     "4e4385ad36a17f8b4ba37f692a160ae14456eeffa9e578bfa9bd5ef5c2f30a45"),
    ("dirk14-width-twenty-low-nineteen-ranktwo-late-zero-weight-radau-normalization",
     "373341f97b92cfb429c67480669b6e5929d76fc33df5501657ccb7ec25b60a7b"),
    ("dirk14-width-twenty-low-nineteen-ranktwo-third-clock-square-terminal-origin",
     "8e2701fdb7f13bc57fe08e727937a13d7cdb4c17eb40d53b0a8dee1b91619014"),
)

def legendre(n):
    return [(-1)**(n+j)*comb(n,j)*comb(n+j,j) for j in range(n+1)]

def jacobi(n):
    lower, upper = legendre(n)+[0], legendre(n+1)
    assert lower[0]+upper[0] == 0
    acc = [a+b for a,b in zip(lower[1:],upper[1:])]
    assert all(a % 2 == 0 for a in acc)
    out = [a//2 for a in acc]
    assert len(out) == n+1 and sum(out) == 1
    return out

def scale_and_shift(j):
    # 3^n J_n((x+2)/3) over Z, by binomial expansion.
    n = len(j)-1
    return fmpz_poly([sum(j[k]*3**(n-k)*comb(k,i)*2**(k-i)
                          for k in range(i,n+1)) for i in range(n+1)])

def k(x):
    return tuple(int(a) for a in x.to_list())

def co(f):
    return tuple(k(a) for a in f.coeffs())

def fiber(B, cmod, j6, j7):
    m = B(list(cmod))
    degree = m.degree()
    assert 1 <= degree <= 4 and m.is_irreducible()
    if degree == 1:
        F = fq_default_ctx(P, 1, var="u", fq_type="FQ_NMOD")
        tau = F(-cmod[0])
    else:
        F = fq_default_ctx(modulus=m, var="u", fq_type="FQ_NMOD")
        tau = F.gen()
    assert F.degree() == degree
    A = fq_default_poly_ctx(F)
    zero, one, T = A([]), A([1]), A([0,1])
    assert A([F(s) for s in cmod])(tau) == 0
    end = (tau+2)/3
    assert tau != 0 and tau != 1 and end != 0 and end != 1 and end != tau
    j = A([F(s) for s in j6])(tau)
    assert j != 0, ("possible theta pole", cmod)
    theta = -A([F(s) for s in j7])(tau)/j
    W = A([F(s)+theta*F(q) for s,q in zip(j7,j6+[0])])
    assert W.degree() == 7 and W.leading_coefficient() == F(6435)
    assert W(tau) == 0 and W(end) == 0
    assert W(F(0)) != 0 and W(F(1)) != 0
    assert W.gcd(W.derivative()) == one, ("multiple residue hull root", cmod)

    a = 1-tau
    S = A([F(1), -a])
    W1 = W.compose(S)
    r, rem = divmod(W1,T-one)
    assert rem == zero and r*(T-one) == W1 and r.degree() == 6
    assert r.leading_coefficient() == F(6435)*(-a)**7
    assert r(F(0)) != 0 and r(F(1)) != 0 and r.gcd(r.derivative()) == one

    G, H = A([-1,4,-1]), A([0,1,1])
    assert G.gcd(H) == one
    assert H - T*G == T*(T-one)*(T-2)

    # Direct homogeneous polynomial, then an independent modular Horner evaluation.
    q = zero
    for i in range(7):
        q = q + A([r[i]])*(H**i)*(G**(6-i))
    assert q.degree() <= 12
    gu, horner = one, A([r[6]])
    for i in range(5,-1,-1):
        gu = (gu*G) % r
        horner = (H*horner + A([r[i]])*gu) % r
    assert horner == q % r
    common = r.gcd(q)
    d, u, v = r.xgcd(horner)
    assert common == d == u*r+v*horner and d.leading_coefficient() == F(1)
    d1, e1 = divmod(r,d)
    d2, e2 = divmod(q,d)
    assert e1 == e2 == zero and d1*d == r and d2*d == q
    # Only a repeated role, not a bad arithmetic guard, may be removed.
    collision = d.gcd(T-2)
    surviving, tail = divmod(d,collision)
    assert tail == zero and surviving*collision == d
    print("factor",cmod,"field degree",degree,"theta",k(theta),
          "gcd",co(d),"same-label part",co(collision),"remaining",co(surviving))
    return surviving.degree()

def main():
    assert len(sys.argv) == 2 and not sys.flags.optimize
    root = Path(sys.argv[1])
    for name, digest in PINS:
        assert sha256((root/name/"SHA256SUMS").read_bytes()).hexdigest() == digest, name
    j6, j7 = jacobi(6), jacobi(7)
    assert (j6[-1],j7[-1]) == (1716,6435)
    h13 = 3*fmpz_poly(j7)*scale_and_shift(j6)-fmpz_poly(j6)*scale_and_shift(j7)
    assert h13.degree() == 13 and int(h13[13]) == 22084920
    Xm = fmpz_poly([-1,1])
    h12, tail = divmod(h13,Xm)
    assert not tail and h12*Xm == h13 and h12.degree() == 12
    B = fmpz_mod_poly_ctx(P)
    h = B([int(v) for v in h12.coeffs()])
    assert h.degree() == 12 and int(h.leading_coefficient()) == 13
    assert h.gcd(h.derivative()) == B([1])
    hcheck = B([13])
    assert len(set(MODULI)) == 5
    for m in MODULI:
        assert m[-1] == 1
        hcheck *= B(list(m))
    assert hcheck == h and sum(len(m)-1 for m in MODULI) == 12
    print("p107 H12 coefficients mod p:",tuple(int(v) for v in h.coeffs()))
    remain = [(i, n) for i,m in enumerate(MODULI) if (n:=fiber(B,m,j6,j7)) > 0]
    print("proper-active fiber count 5; residual factors (index,degree):",remain)

if __name__ == "__main__":
    main()
