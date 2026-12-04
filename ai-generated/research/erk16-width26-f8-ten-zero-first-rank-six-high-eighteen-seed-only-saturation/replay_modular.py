from itertools import combinations
from math import comb, lcm
from flint import fmpq, fmpq_poly, fmpz, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

p = 4001
R = fmpz_mod_poly_ctx(p)
Xq = fmpq_poly([0, 1])
Kq = {
    7: fmpq_poly([-1, 63, -945, 5775, -17325, 27027, -21021, 6435]) / 6435,
    8: fmpq_poly([1, -80, 1540, -12320, 50050, -112112, 140140, -91520, 24310]) / 24310,
}
def mod(x):
    return int(x.p) * pow(int(x.q), -1, p) % p
K = {j: R([mod(x) for x in f.coeffs()]) for j, f in Kq.items()}
contexts = {}
def roots(P):
    _, fac = P.factor()
    if any(e != 1 for _, e in fac):
        return None
    deg = lcm(*(f.degree() for f, e in fac))
    if deg not in contexts:
        fc = fq_default_ctx(p, deg)
        contexts[deg] = (fc, fq_default_poly_ctx(fc))
    F, FP = contexts[deg]
    rr = [(a, m) for a, m in FP([int(v) for v in P.coeffs()]).roots()]
    assert len(rr) == P.degree() and all(m == 1 for a, m in rr)
    return F, FP, [a for a, m in rr]

def ordinary_hull(F, FP, rr, indices):
    J = FP.one()
    for j in indices:
        J *= FP([-rr[j], F.one()])
    return J

def base_field(a):
    vals = [int(v) for v in a.to_list()]
    assert all(v == 0 for v in vals[1:])
    return vals[0] if vals else 0

def integral_normalized(F, P, a, shift):
    return sum((v * a**j * pow(j+shift, -1, p) for j, v in enumerate(P.coeffs())), F.zero())

def fixed_radau():
    F, FP, rr = roots(K[7])
    counts = []
    products = []
    for d in range(1, 5):
        out, count = F.one(), 0
        for S in combinations(range(7), d):
            J = ordinary_hull(F, FP, rr, S)
            for i in range(7):
                if i not in S:
                    out *= integral_normalized(F, J, rr[i], 2)
                    count += 1
        counts.append(count)
        products.append(base_field(out))
    assert counts == [42, 105, 140, 105]
    assert products == [2496, 3309, 2207, 1368]
    print("fixed Radau normalized left:", counts, products, flush=True)

def rational_cubic():
    # t-weighted monic cubic forced by the three normalized left moments.
    j = fmpq_poly([fmpq(-4, 35), fmpq(6, 7), fmpq(-12, 7), 1])
    for r in (1, 2, 3):
        assert sum(v / (i+r+1) for i, v in enumerate(j.coeffs())) == 0
    # Division in X over Q[a]; each list entry is a polynomial in a.
    a = Xq
    Ja = [v * a**(3-i) for i, v in enumerate(j.coeffs())]
    P = [Kq[7]*Kq[8][i] - (Kq[8]*Kq[7][i] if i < 8 else 0) for i in range(9)]
    for k in reversed(range(3, len(P))):
        top = P[k]
        for i, coeff in enumerate(Ja):
            P[k-3+i] -= top * coeff
        assert not P[k]
    assert [v.degree() for v in P[:3]] == [15, 14, 13]
    assert P[0].gcd(P[1]).gcd(P[2]) == 1
    print("moving Radau q=3: rational remainder degrees [15, 14, 13], gcd 1", flush=True)

def norms(P, d):
    ans = roots(P)
    if ans is None:
        return None
    F, FP, rr = ans
    out = [F.one()] * (3 if d == 4 else 2)
    for S in combinations(range(8), d):
        J = ordinary_hull(F, FP, rr, S)
        for i, a in enumerate(rr):
            if i in S:
                continue
            L = integral_normalized(F, J, a, 2)
            out[0] *= L
            if d == 4:
                M = integral_normalized(F, J, a, 3)
                out[1] *= M
                out[2] *= L + M
            else:
                # Normalize by (1-a)^2 before testing the right integral.
                Q = FP.one()
                for j in S:
                    Q *= FP([a-rr[j], 1-a])
                M = sum((v * pow((k+1)*(k+2), -1, p) for k, v in enumerate(Q.coeffs())), F.zero())
                out[1] *= M
    return [base_field(a) for a in out]

def interpolate(xs, ys):
    X = R.gen()
    h, basis = R.zero(), R.one()
    for x, y in zip(xs, ys):
        a = (y-int(h(x))) * pow(int(basis(x)), -1, p) % p
        h += a*basis
        basis *= X-x
    return h

if __name__ == "__main__":
    assert fmpz(p).is_prime()
    for j, P in Kq.items():
        assert P.degree() == j and P[j] == 1
        for i in range(j):
            assert sum(v / ((k+i+1)*(k+i+2)) for k, v in enumerate(P.coeffs())) == 0
    assert Kq[7].gcd(Kq[8]) == 1
    fixed_radau()
    rational_cubic()
    for d, count in [(4, 3), (5, 2)]:
        degree = 2*d*comb(7, d)
        xs, ys = [], [[] for _ in range(count)]
        for t in range(p):
            zz = norms(K[8]+t*K[7], d)
            if zz is None:
                continue
            xs.append(t)
            for j, value in enumerate(zz):
                ys[j].append(value)
            if len(xs) == degree+1:
                break
        assert len(xs) == degree+1
        polynomials = [interpolate(xs, yy) for yy in ys]
        assert all(P.degree() == degree for P in polynomials)
        gcd = polynomials[0]
        for P in polynomials[1:]:
            gcd = gcd.gcd(P)
        assert gcd == 1
        print(f"moving Radau d={d}: {count} full degrees {degree}, gcd 1", flush=True)
