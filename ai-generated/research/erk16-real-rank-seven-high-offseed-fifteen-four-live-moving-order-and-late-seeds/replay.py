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
xs, left, right_values = [], [], []
for eta in range(prime):
    zz = norms(K[8]+eta*K[7])
    if zz is not None:
        xs.append(eta)
        left.append(zz[0])
        right_values.append(zz[1])
    if len(xs) == degree+1:
        break
assert len(xs) == degree+1
L, T = interpolate(xs, left), interpolate(xs, right_values)
assert L.degree() == T.degree() == degree == 210
assert int(T.leading_coefficient()) == 1491
assert L.gcd(T) == 1
print('Full degrees:', L.degree(), T.degree(), '; left/right gcd degree: 0')
fac = T.factor()[1]
assert all(e == 1 for _, e in fac)
assert sorted(g.degree() for g, _ in fac) == [1, 1, 1, 5, 5, 197]
print('Squarefree right irreducible factor degrees:', sorted(g.degree() for g, _ in fac))

records = []
for g, _ in fac:
    F = fq_default_ctx(modulus=g)
    FP = fq_default_poly_ctx(F)
    X = FP.gen()
    eta = F.gen()
    assert FP([int(v) for v in g.coeffs()])(eta).is_zero()
    G = FP(Kc[8])+eta*FP(Kc[7])
    fs = G.factor()[1]
    assert all(e == 1 for _, e in fs)
    assert not G(0).is_zero() and not G(1).is_zero()
    zeros = []
    linears = [f for f, _ in fs if f.degree() == 1]
    quadratics = [f for f, _ in fs if f.degree() == 2]
    # Right norm simplicity makes b fixed and its other two proper nodes a
    # Frobenius-invariant set; their quadratic is either split or irreducible.
    for B in linears:
        b = -B[0]/B[1]
        remaining = [f for f in linears if f != B]
        for U in quadratics+[f*g1 for f, g1 in combinations(remaining, 2)]:
            J, rest = divmod(G, B*U)
            assert not rest and J.degree() == 5
            if right(F, FP, J, b).is_zero():
                zeros.append((b, U, J))
    assert len(zeros) == 1
    b, U, J = zeros[0]
    I1, I2 = integ(F, FP, J, 1), integ(F, FP, J, 2)
    # x = X, a = -U[1]-X in the two-root test algebra. Use fresh symbolic
    # clock variable X for evaluation, not for the integration variables.
    x, a = X, -U[1]-X
    W = (X-1)*(X-b)*J
    w0 = sum((v*inv[i+1] for i, v in enumerate(W.coeffs())), F.zero())
    w1 = sum((v*inv[i+2] for i, v in enumerate(W.coeffs())), F.zero())
    Mx, Ma = w1-a*w0, w1-x*w0
    delta = (Mx*(x*I1(x)-I2(x))-Ma*(x*I1(a)-I2(a))) % U
    assert U.gcd(delta).degree() == 0
    shape = tuple(sorted(f.degree() for f, _ in fs))
    records.append((g.degree(), shape, len(U.factor()[1]), delta.degree()))
assert sorted(records) == [
    (1, (1, 1, 1, 5), 2, 1),
    (1, (1, 2, 2, 3), 1, 1),
    (1, (1, 2, 5), 1, 1),
    (5, (1, 1, 1, 1, 4), 2, 1),
    (5, (1, 2, 2, 3), 1, 1),
    (197, (1, 1, 1, 1, 1, 1, 2), 2, 1),
]
print('Factor degree, moving root partition, factors of U, remainder degree:')
for r in sorted(records):
    print(*r)
print('Exactly one normalized right stop per parameter; gcd(U, forward remainder)=1 in all six fields.')
