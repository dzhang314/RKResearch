from itertools import combinations
from math import comb, lcm
from flint import fmpq_poly, fmpz, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

prime = 4001
R = fmpz_mod_poly_ctx(prime)
q = {
    7: fmpq_poly([-1, 63, -945, 5775, -17325, 27027, -21021, 6435]) / 6435,
    8: fmpq_poly([1, -80, 1540, -12320, 50050, -112112, 140140, -91520, 24310]) / 24310,
}
assert fmpz(prime).is_prime()
inv = {i: pow(i, -1, prime) for i in range(1, 24)}
for j, P in q.items():
    assert P.degree() == j and P[j] == 1
    for k in range(j):
        assert sum(v/((i+k+1)*(i+k+2)) for i, v in enumerate(P.coeffs())) == 0
assert q[7].gcd(q[8]) == 1

Kc = {j: [int(i.p)*pow(int(i.q), -1, prime) % prime for i in P.coeffs()]
      for j, P in q.items()}
K = {j: R(c) for j, c in Kc.items()}
contexts = {}
def roots(P):
    fac = P.factor()[1]
    if any(e != 1 for _, e in fac):
        return None
    deg = lcm(*(f.degree() for f, _ in fac))
    if deg not in contexts:
        F = fq_default_ctx(prime, deg)
        contexts[deg] = (F, fq_default_poly_ctx(F))
    F, FP = contexts[deg]
    rr = FP([int(v) for v in P.coeffs()]).roots()
    assert len(rr) == P.degree() and all(m == 1 for _, m in rr)
    return F, FP, [r for r, _ in rr]

def right(F, FP, J, b):
    Q = J(FP([b, F.one()-b]))
    return sum((v*inv[i+1]*inv[i+2] for i, v in enumerate(Q.coeffs())), F.zero())

def norms(G):
    ans = roots(G)
    if ans is None:
        return None
    F, FP, rr = ans
    X = FP.gen()
    L, R0 = F.one(), F.one()
    for S in combinations(range(8), 5):
        J = FP.one()
        for j in S:
            J *= X-rr[j]
        for j, b in enumerate(rr):
            if j not in S:
                L *= sum((v*b**i*inv[i+2] for i, v in enumerate(J.coeffs())), F.zero())
                R0 *= right(F, FP, J, b)
    def scalar(z):
        v = [int(w) for w in z.to_list()]
        assert all(i == 0 for i in v[1:])
        return v[0] if v else 0
    return scalar(L), scalar(R0)

def interpolate(xs, ys):
    out, basis = R.zero(), R.one()
    X = R.gen()
    for x, y in zip(xs, ys):
        u = (y-int(out(x))) * pow(int(basis(x)), -1, prime) % prime
        out += u*basis
        basis *= X-x
    return out

def integ(F, FP, J, mark):
    return FP([F.zero()]*(mark+1) +
              [v*inv[i+mark+1] for i, v in enumerate(J.coeffs())])

degree = 5*comb(7, 5) + 7*comb(6, 4)
xs, yy = [], []
for eta in range(prime):
    zz = norms(K[8]+eta*K[7])
    if zz is not None:
        xs.append(eta)
        yy.append(zz[0])
    if len(xs) == degree+1:
        break
assert len(xs) == degree+1
L = interpolate(xs, yy)
assert L.degree() == degree == 210 and int(L.leading_coefficient()) == 1237
fac = L.factor()[1]
assert all(e == 1 for _, e in fac)
assert sorted(g.degree() for g, _ in fac) == [3, 16, 26, 46, 119]
assert K[7].gcd(K[8]) == 1
print("Left norm degree and leading residue:", L.degree(), int(L.leading_coefficient()))
print("Squarefree left irreducible factor degrees:", sorted(g.degree() for g, _ in fac))
results = []
for g, e in fac:
    F = fq_default_ctx(modulus=g)
    FP = fq_default_poly_ctx(F)
    Y = FP.gen()
    eta = F.gen()
    assert FP([int(v) for v in g.coeffs()])(eta).is_zero()
    K7 = FP(Kc[7])
    G = FP(Kc[8])+eta*K7
    fs = G.factor()[1]
    assert all(e == 1 for _, e in fs)
    assert not G(0).is_zero() and not G(1).is_zero()
    solves = []
    linears = [f for f, _ in fs if f.degree() == 1]
    quadratics = [f for f, _ in fs if f.degree() == 2]
    for A in linears:
        a = -A[0]/A[1]
        remaining = [f for f in linears if f != A]
        for U in quadratics+[f*h for f, h in combinations(remaining, 2)]:
            J, r = divmod(G, A*U)
            assert not r and J.degree() == 5
            I1 = integ(F, FP, J, 1)
            if I1(a).is_zero():
                solves.append((a, U, J, I1))
    assert len(solves) == 1
    a, U, J, I1 = solves[0]
    I2, I3 = integ(F, FP, J, 2), integ(F, FP, J, 3)
    F1, F0 = I2-a*I1, I3-a*I2
    Ka = K7(a)
    xin, bin = Y, -U[1]-Y
    Kb = K7(bin) % U
    DD = ((bin-a)*Ka*Kb) % U
    assert U.gcd(DD).degree() == 0
    # Clear the common factor K7(a) in the first two residue columns.
    r1 = (Ka*F1-F1(a)*K7) % J
    xr1 = (Y*r1) % J
    # Clear (b-a)K7(a)K7(b) in the third column. Its coefficients as
    # a polynomial in the tree-clock variable now lie in F[Y]/U.
    k, xk = K7 % J, (Y*K7) % J
    f0, f1 = F0 % J, F1 % J
    qa = (Kb*(F0(a)-xin*F1(a))) % U
    qb = (Ka*(F0(bin)-xin*F1(bin))) % U
    col = [(DD*(f0[j]-xin*f1[j])-(qa*bin-qb*a)*k[j]-(qb-qa)*xk[j]) % U
           for j in range(5)]
    common = U
    for i, j, l in combinations(range(5), 3):
        det = ((r1[j]*xr1[l]-r1[l]*xr1[j])*col[i]
             + (r1[l]*xr1[i]-r1[i]*xr1[l])*col[j]
             + (r1[i]*xr1[j]-r1[j]*xr1[i])*col[l])
        common = common.gcd(det)
    assert common.degree() == 0
    results.append((g.degree(), tuple(sorted(f.degree() for f, _ in fs)),
                    tuple(sorted(f.degree() for f, _ in U.factor()[1])),
                    r1.degree(), common.degree()))
assert sorted(results) == [
    (3, (1, 1, 1, 1, 1, 3), (1, 1), 4, 0),
    (16, (1, 1, 2, 4), (2,), 4, 0),
    (26, (1, 1, 1, 1, 1, 3), (1, 1), 4, 0),
    (46, (1, 2, 5), (2,), 4, 0),
    (119, (1, 2, 2, 3), (2,), 4, 0),
]
print("Parameter degree, moving root partition, quadratic partition, first remainder degree, common-minor gcd degree:")
for result in sorted(results):
    print(*result)
print("Unique left stop, unit denominators, and no 3x3-minor common zero in either orientation in each of the five fields.")
