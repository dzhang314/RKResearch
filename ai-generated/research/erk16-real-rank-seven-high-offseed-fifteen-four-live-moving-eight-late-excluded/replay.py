from itertools import combinations, permutations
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

def left_norm(G):
    ans = roots(G)
    if ans is None:
        return None
    F, FP, rr = ans
    X = FP.gen()
    out = F.one()
    for ids in combinations(range(8), 5):
        J = FP.one()
        for j in ids:
            J *= X-rr[j]
        for j, a in enumerate(rr):
            if j not in ids:
                out *= sum((v*a**i*inv[i+2] for i, v in enumerate(J.coeffs())), F.zero())
    vv = [int(w) for w in out.to_list()]
    assert all(i == 0 for i in vv[1:])
    return vv[0] if vv else 0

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
    zz = left_norm(K[8]+eta*K[7])
    if zz is not None:
        xs.append(eta)
        yy.append(zz)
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
    xcol = [((col[j-1] if j else FP.zero())-J[j]*col[4]) % U for j in range(5)]
    x2r1 = Y*xr1 % J
    cc = [col, xcol, [-r1[j] for j in range(5)],
          [-xr1[j] for j in range(5)], [-x2r1[j] for j in range(5)]]
    det = FP.zero()
    for perm in permutations(range(5)):
        v = cc[0][perm[0]]*cc[1][perm[1]]*cc[2][perm[2]]*cc[3][perm[3]]*cc[4][perm[4]]
        n = sum(perm[i]>perm[j] for i in range(5) for j in range(i+1,5))
        det += (-v if n % 2 else v)
    common = U.gcd(det)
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
print("Left-stop fields: all five eight-late 5-by-5 determinant gcds are 1; both orientations tested.")
for row in sorted(results):
    print(*row)


def minor_products(G):
    ans=roots(G)
    if ans is None:
        return None
    F,FP,rr=ans
    S=FP.gen()
    cond=[F.one() for _ in range(5)]
    for indices in combinations(range(8),5):
        J=FP.one()
        for j in indices:
            J *= S-rr[j]
        I1,I2=integ(F,FP,J,1),integ(F,FP,J,2)
        B=[Q%J for Q in [I1,S*I1,I2,FP(Kc[7])]]
        # Compute the 2 by 2 exterior entries for the two column pairs.
        P1={(i,j): B[0][i]*B[1][j]-B[0][j]*B[1][i] for i,j in combinations(range(5),2)}
        P2={(i,j): B[2][i]*B[3][j]-B[2][j]*B[3][i] for i,j in combinations(range(5),2)}
        for omission in range(5):
            i,j,k,l=[w for w in range(5) if w!=omission]
            det=(P1[i,j]*P2[k,l]-P1[i,k]*P2[j,l]+P1[i,l]*P2[j,k]
                         +P1[j,k]*P2[i,l]-P1[j,l]*P2[i,k]+P1[k,l]*P2[i,j])
            cond[omission] *= det
    def get(z):
        vals=[int(w) for w in z.to_list()]
        assert all(v==0 for v in vals[1:])
        return vals[0] if vals else 0
    return [get(c) for c in cond]

xs, vals = [], [[] for _ in range(5)]
for eta in range(prime):
    zz = minor_products(K[8]+eta*K[7])
    if zz is not None:
        xs.append(eta)
        for vv, z in zip(vals, zz):
            vv.append(z)
    if len(xs) == 190:
        break
assert len(xs) == 190
minor_norms = [interpolate(xs, v) for v in vals]
lead = [int(v.leading_coefficient()) for v in minor_norms]
assert [v.degree() for v in minor_norms] == [189]*5
assert lead == [3935, 3484, 2206, 2872, 101]
assert all(f.gcd(g) == 1 for f, g in combinations(minor_norms, 2))
print("Five symmetric minor norm degrees:", [v.degree() for v in minor_norms])
print("Leading residues at 4001:", lead)
print("All ten pairwise gcds are 1.")
