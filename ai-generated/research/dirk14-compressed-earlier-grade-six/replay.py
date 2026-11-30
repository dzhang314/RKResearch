"""Real signed scalar aperture and a literal width-20 grade-six defect."""
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import prod
from pathlib import Path
import json
import sys

from flint import arb as Ball, arb_mat as Mat, arb_poly as Poly

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "dirk14-twenty-one-restored"))
import real21 as source

ZERO = Ball(0)
ONE = Ball(1)
X = Poly([0, 1])
ETA = Ball("1e-20")
Q0 = Ball("1e-6")
Q2_ROOTS = (Ball("-1/3"), Ball("4/3"))
OLD_COPIES = (0, 5, 7)


def integral(p):
    return p.integral()(ONE)


def ball(x):
    return Ball(str(x))


def strictly_isolate(p, intervals, radius="1e-62"):
    roots = []
    for ll, hh in intervals:
        lo, hi = Fraction(ll), Fraction(hh)
        sl = source.sign(p(ball(lo)))
        sh = source.sign(p(ball(hi)))
        assert sl * sh == -1, (ll, hh, p(ball(lo)), p(ball(hi)))
        while hi - lo > Fraction(radius):
            mid = (lo + hi) / 2
            sign = source.sign(p(ball(mid)))
            assert sign != 0, (lo, hi, p(ball(mid)))
            if sign == sl:
                lo = mid
            else:
                hi = mid
        root = ball((lo + hi) / 2) + Ball(0, ball((hi - lo) / 2).upper())
        source.nz(p.derivative()(root))
        roots.append(root)
    assert len(roots) == p.degree()
    assert all(a < b for a, b in zip(roots, roots[1:]))
    return roots


R_BOX = [
    (".026728", ".026732"), (".135824", ".135827"), (".312634", ".312638"),
    (".528080", ".528084"), (".77895", ".77899"), (".93145", ".93150"),
    (".99974", ".99978"),
]
L_BOX = [
    ("-.333334", "-.333333"),
    *R_BOX[:5],
    (".77953", ".77956"), (".93074", ".93077"),
    *R_BOX[5:],
    ("1.00013", "1.00017"), ("1.33331", "1.33333"),
]


def intersection_guard(a, b):
    for x in a:
        for y in b:
            source.nz(x - y)


def scalar_geometry(oldx):
    B = Poly.from_roots(oldx)
    B_squared = B * B
    powx = [X**j for j in range(24)]
    gram = Mat([[integral(B_squared * powx[i + j]) for i in range(4)] for j in range(4)])
    source.nz(gram.det())
    r4 = Poly(list(gram.solve(Mat([[-integral(B_squared * powx[4 + j])] for j in range(4)]))) + [ONE])
    p = 1 + B * Poly(list(gram.solve(Mat([[-integral(B * powx[j])] for j in range(4)]))))
    R = B * r4 + Q0 * p
    roots_R = strictly_isolate(R, R_BOX)
    intersection_guard(roots_R, (*oldx, *Q2_ROOTS))
    Xi = B * R
    Q2 = Poly.from_roots(Q2_ROOTS)
    Q = Q0 + B * Q2

    def leading(p):
        return (p % Xi)[9]

    g = Mat([[integral(B * (powx[i + j] % R)) for i in range(7)] for j in range(7)])
    det = source.nz(g.det())
    T = Poly(list(g.solve(Mat([[-leading(Q * powx[j])] for j in range(7)]))))
    L = R * Q + ETA * T
    late = strictly_isolate(L, L_BOX)
    intersection_guard(late, (*oldx, *Q2_ROOTS, *roots_R))
    print("Seven actual R roots and twelve late L roots: all real and mutually disjoint.")
    print("B-weighted remainder Gram determinant:", det.str(17))

    hull = B * L
    oldw = [
        source.nz(integral((hull // Poly([-x, ONE])) % Xi)
                  / source.nz(hull.derivative()(x)))
        for x in oldx
    ]
    latew = [source.nz(ETA * Q2(x) / source.nz(Xi(x) * L.derivative()(x))) for x in late]
    x = [*oldx, *late]
    w = [*oldw, *latew]
    e = [ZERO] * 3 + [source.nz(Xi(t)) for t in late]
    assert all(0 in source.dot(w, [t**j for t in x]) - ONE / (j + 1) for j in range(14))
    assert all(0 in source.dot(w, [u * t**j for u, t in zip(e, x)]) for j in range(9))
    assert all(0 in source.dot(w, [u*u*t**j for u, t in zip(e, x)]) for j in range(4))
    assert 0 in source.dot(w, [u * t**9 for u, t in zip(e, x)]) - ETA
    assert all(0 in integral((hull * powx[j]) % Xi)
               + ETA * leading((hull * powx[j]) // Xi) for j in range(9))
    print("All fifteen weights live; twelve nonzero true defect heights are possible.")
    print("Late clocks:", [x.str(9) for x in late])
    return B, Xi, Q2, L, late, oldw, latew

def newton_causal(x, e, w, sigma, F, B, Q2, hull):
    n = [Poly([1])]
    for z in x[:-1]:
        n.append(n[-1] * Poly([-z, ONE]))
    phi = [[e[i] * pj(y) if j <= i else ZERO for j, pj in enumerate(n)]
           for i, y in enumerate(x)]
    V = Mat(phi)
    v = list(V.solve(Mat([[u] for u in sigma])))
    f = list(V.solve(Mat([[u] for u in F])))
    assert all(0 not in u for u in v)
    # Pairing against b, divided by eta. The first nine are identically zero.
    pi = [ZERO]*9 + [(Q2 * n[j] % hull)[11] for j in range(9, 12)]
    assert 0 in pi[9] - 1
    source.nz(pi[10])
    source.nz(pi[11])
    a = [ZERO]*12
    beta = [ZERO]*12
    beta[8] = ONE
    for j in range(12):
        a[j] = (f[j] - (beta[j-1]*v[j-1] if j else ZERO)) / v[j]
        if j in (9, 10):
            beta[j] = (pi[j+1] + (x[j]-a[j])*pi[j]) / pi[j+1]
    assert 0 in a[11] - x[11]  # follows exactly by integration with sigma
    raw = [[a[i] if i == j else beta[j] if i == j+1 else ZERO for j in range(12)]
           for i in range(12)]
    controls = []
    for i, j in ((8, 7), (9, 8), (10, 9)):
        K = [[ZERO for _ in range(12)] for _ in range(12)]
        K[i][j], K[i][i] = ONE, -v[j] / v[i]
        for k in (i, j):
            K[11][k] = -pi[i] * K[i][k] / pi[11]
        controls.append(Mat(K))
    pi1, pi2 = [[(Q2 * X**power * pj % hull)[11] for pj in n] for power in (1, 2)]

    def test(C, z):
        return source.dot(pi1, list(C*z))

    inputs = [V.solve(Mat([[B(y)*y**k] for y in x])) for k in (0, 1, 3)]
    rows = Mat([[test(K, z) for K in controls] for z in inputs])
    cpiv = source.nz(rows.det())
    original = Mat(raw)
    rhs = Mat([[source.dot(pi2, list(z))/2 - test(original, z)] for z in inputs])
    c = list(rows.solve(rhs))
    C = original + sum((K*d for K,d in zip(controls,c)), Mat(12,12))
    print("Exactly solved the three fresh true j=1 bulk tests; determinant:", cpiv.str(16))
    actual = V * C * V.inv()
    assert all(0 in actual[i,j] for i in range(12) for j in range(i+1,12))
    N = [[actual[i,j] if j <= i else ZERO for j in range(12)] for i in range(12)]
    assert all(0 in source.dot(w, [row[j] for row in N]) - w[j]*x[j] for j in range(12))
    print("Actual Newton restore pivots live; normalized output pivots:",
          pi[10].str(15), pi[11].str(15))
    print("Exact raw zero-th adjoint paid, together with the earlier defect flag.")
    for k in range(4):
        p = [B(y)*y**k for y in x]
        assert 0 in source.dot([wi*y for wi,y in zip(w,x)], [source.dot(row,p) for row in N]) \
                   - source.dot([wi*y**2 for wi,y in zip(w,x)], p)/2
    return N

def exact_old_data():
    # Locate the SAME common root and SAME four density roots more tightly.
    # The smaller box lies in the published box and has the same center.
    receipt = json.loads((source.HERE / "root.json").read_text())
    midpoint = [ball(u) for u in receipt["center"]]
    radius = ball("1e-104")
    assert radius < ball(receipt["radius"])

    def tightened():
        exactbox = [u + Ball(0, radius.upper()) for u in midpoint]
        _, _, f0 = source.scalar(midpoint)
        ys, h, ff = source.scalar(exactbox)
        j0 = source.jacobian(f0[5:8])
        inverse = j0.inv()
        pre = Mat([[inverse[i, j].mid() for j in range(3)] for i in range(3)])
        source.nz(pre.det())
        contraction = Mat([[int(i == j) for j in range(3)] for i in range(3)]) \
                      - pre * source.jacobian(ff[5:8])
        assert max(sum(abs(contraction[i, j]).upper() for j in range(3))
                   for i in range(3)) < ball("0.5")
        steps = pre * Mat([[u.v] for u in f0[5:8]])
        assert max(abs(s).upper() for s in steps) < radius / 2
        print("Same published common root refined to radius 1e-104.")
        return exactbox, ys, h, ff

    density_boxes = [(".100", ".104"), (".567", ".572"),
                     (".777", ".782"), (".928", ".934")]
    # Reuse original literal assembly without editing any dependency.
    original_root, original_density = source.common_root, source.isolate_density
    source.common_root = tightened
    source.isolate_density = lambda p: strictly_isolate(p, density_boxes, radius="1e-88")
    try:
        return source.build()[0]
    finally:
        source.common_root, source.isolate_density = original_root, original_density


def build():
    A0 = exact_old_data()
    a = [row[:8] for row in A0[:8]]
    c = [source.esum(row) for row in a]
    B, Xi, Q2, hull, late, oldw, latew = scalar_geometry([1 - c[i] for i in OLD_COPIES])
    order = [0, 11, *range(1, 11)]
    x = [late[i] for i in order]
    newc = [1 - t for t in x]
    neww = [latew[i] for i in order]
    e = [Xi(t) for t in x]
    F = [B(t)**2 for t in x]
    sigma = [-(B*B).derivative()(t) for t in x]
    N = newton_causal(x, e, neww, sigma, F, B, Q2, hull)

    old = json.loads(
        (HERE.parent / "dirk13-two-free-copy-eight-bank/generic-eight.json").read_text()
    )
    scale = source.nz(c[5])
    ratio = c[7] / scale
    D = []
    for j, row in enumerate(old["D"]):
        D.append([Poly(f)(ratio) / source.nz(Poly(g)(ratio)) / scale**j for f, g in row])

    a2 = [source.dot(row, [t**2 for t in c]) for row in a]
    aa2 = [source.dot(row, a2) for row in a]
    shallow_old = [
        [t**6 for t in c],
        [t**3*v for t,v in zip(c,a2)],
        [t**2*v for t,v in zip(c,aa2)],
        [v**2 for v in a2],
    ]
    old_det = source.nz(Mat([
        [-source.dot(D[j], v) for j in range(3, 6)] + [ball(z)]
        for v,z in zip(shallow_old, ("1", "1/3", "1/12", "1/9"))
    ]).det())
    sigma_coeff = source.nz(source.dot(D[5], [t**2*v - t**5/3 for t,v in zip(c,a2)]))
    print("Actual shallow Z7 rank and true shallow sigma witness:",
          old_det.str(16), sigma_coeff.str(16))

    A = [row + [ZERO]*12 for row in a]
    for i, (ci, row) in enumerate(zip(newc, N)):
        L = [
            ci**(j + 1)/(j + 1) - source.dot(row, [t**j for t in newc])
            + (e[i] if j == 4 else ZERO)
            for j in range(6)
        ]
        A.append([source.dot(L, dr) for dr in zip(*D)] + row)

    bw = [ZERO]*8 + neww
    for i, w in zip(OLD_COPIES, oldw):
        bw[i] = w
    clocks = c + newc
    assert all(0 in source.esum(row) - t for row, t in zip(A, clocks))
    assert all(A[i][j].is_zero() for i in range(20) for j in range(i+1, 20))
    assert all(0 in source.dot(row, sigma) - v for row, v in zip(N, F))
    defects = [source.dot(row, [t**4 for t in clocks]) - t0**5/5
               for row, t0 in zip(A[8:], newc)]
    assert all(0 in u - v and 0 not in v for u, v in zip(defects, e))
    print("Literal 20-row causality; true A(c^4) defect is live in all twelve late rows.")
    assert all(
        0 in source.dot(bw, [row[j] for row in A]) - bw[j]*(1-clocks[j])
        for j in range(20)
    )
    primsix = [source.dot(row, [t**6 for t in clocks]) for row in A]
    bad = source.nz(70 * source.dot(bw, [t**2*v for t, v in zip(clocks, primsix)]) - 1)
    print("Normalized literal size-ten two-leaf/bush failure:", bad.str(19))
    return A, bw


def shallow_roots(A, w):
    stage_ids = [[] for _ in range(10)]
    prim = []
    density = []
    num = []
    for n in range(1, 15):
        counter = 0
        for forest in source.parts(n-1):
            if forest and max(forest) > (n - 1 if n <= 9 else 6):
                continue
            groups = [
                combinations_with_replacement(stage_ids[j], forest.count(j))
                for j in sorted(set(forest))
            ]
            for chunks in product(*groups):
                tree = [u for block in chunks for u in block]
                vec = [prod((prim[u][i] for u in tree), start=ONE) for i in range(20)]
                d = n * prod(density[u] for u in tree)
                assert 0 in d * source.dot(w, vec) - 1, (n, tree)
                if n <= 8:
                    stage_ids[n].append(len(prim))
                    prim.append([source.dot(row, vec) for row in A])
                    density.append(d)
                counter += 1
        num.append(counter)
    assert num[:9] == [1, 1, 2, 4, 9, 20, 48, 115, 286]
    assert sum(num) == 5148
    print("Independent literal enclosures, all through nine, then children at most six:", num, sum(num))


if __name__ == "__main__":
    shallow_roots(*build())
