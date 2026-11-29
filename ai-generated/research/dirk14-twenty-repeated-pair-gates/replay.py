"""Outward rational/radical replay of the regular 8+12 repeated-pair gate family.

The literal fixed example is exact order 13, not order 14. Equality follows
from the exact predecessor reads and the attached degree proof, not intervals.
The six surplus intervals are computed independently by two causal solves.
"""
import itertools
import json
import sys
from functools import cache
from math import prod
from pathlib import Path

from flint import arb as Ball, arb_mat as Mat, arb_poly as Poly, ctx
import sympy as S

HERE = Path(__file__).resolve().parent
if len(sys.argv) > 1 and not sys.argv[1].startswith("--"):
    RESEARCH = Path(sys.argv[1]).resolve()
else:
    RESEARCH = HERE.parent
sys.path.insert(0, str(RESEARCH / "dirk13-eighteen-repeated-pair-real"))
import replay as prev

ctx.dps = 150
Q = S.Rational
X = Poly([0, 1])
Z = Ball(0)


def b(q):
    return Ball(str(q))


def nz(q):
    assert 0 not in q, q
    return q


def dot(x, y):
    return sum((a*b for a, b in zip(x, y)), Z)


def coeff(p, i):
    return p[i] if i < len(p) else Z


def hull(nodes):
    return Poly.from_roots(nodes)


def fit(xs, ys):
    return Poly(prev.sol([[x**j for j in range(len(xs))] for x in xs], ys))


def sqnorm(q):
    return (q+1)/Ball((2*q+3)*(q+2))


def boxes(p, brackets, digits):
    out = []
    for lo, hi in brackets:
        lo, hi = Q(lo), Q(hi)
        sl, sh = (prev.signed(p(b(q))) for q in (lo, hi))
        assert sl*sh == -1
        while hi-lo > Q(1, 10**digits):
            md = (lo+hi)/2
            sm = prev.signed(p(b(md)))
            assert sm
            if sm == sl:
                lo = md
            else:
                hi = md
        lo, hi = b(lo), b(hi)
        out.append((lo+hi)/2 + Ball(0, ((hi-lo)/2).upper()))
    assert all(0 not in x-y for i, x in enumerate(out) for y in out[:i])
    return out


def features(y, g, h):
    return [[t**j for t in y] for j in range(6)] + [
        g, h, [t*a for t, a in zip(y, h)]] + [
        [t**6 for t in y], [t**2*a for t, a in zip(y, h)],
        [t**3*a for t, a in zip(y, h)]]


def early(w):
    a = prev.a
    pp, qq, cc, rr = map(Poly, (prev.B, prev.T, prev.C, prev.R))
    la, kap = prev.lam, prev.kap
    hw = prev.second(w)
    nz(prev.ev(prev.M6, w))
    nz(hw-prev.ev(prev.P1, w))
    y = [Z, b(1), b(a.r), b(1), b(a.u), b(a.z), prev.v, w]
    h = [Z, Z, b(a.hr), b(a.hd), b(a.hu), prev.hz, prev.hv, hw]
    g = [Z, b(a.g1), Z, b(a.g2), Z, Z, Z, Z]

    def low(t, v, u):
        return [t, t*t/2, t**3/3+v, t**4/4+b(Q(3, 2))*v+la*u,
                t**5/5+b(Q(9, 5))*v+pp(t)*u, t**6/6+2*v+cc(t)*u,
                v/2+u, qq(t)*u, rr(t)*u]

    mat = [[Z]*8 for _ in range(8)]
    for i, row in enumerate(a.rows):
        mat[i][:6] = [b(S.expand(t).coeff(a.k, 0)) +
                      b(S.expand(t).coeff(a.k, 1))*prev.hz for t in row]
    ff = features(y, g, h)
    for i in (6, 7):
        m = i+1
        mat[i][:m] = prev.sol([f[:m] for f in ff[:m]], low(y[i], g[i], h[i])[:m])
    assert all(0 in dot(row, f)-tt for i, row in enumerate(mat)
               for f, tt in zip(ff[:9], low(y[i], g[i], h[i])))
    iset = range(2, 8)
    nodes = [y[i] for i in iset]
    hi = [fit(nodes, vals) for vals in (
        [(dot(mat[i], ff[9])-y[i]**7/7-b(Q(15, 7))*g[i])/h[i] for i in iset],
        [dot(mat[i], ff[10])/h[i] for i in iset],
        [dot(mat[i], ff[11])/h[i] for i in iset])]
    return y, g, h, low, mat, hi, (pp, qq, cc, rr, la, kap)


def density(y, h, s, mu, alpha):
    inds = [3, 2, 4, 5, 6, 7]
    xx = [s*y[i] for i in inds]
    hh = [h[i] for i in inds]
    hh[0] /= 2
    ell = [t*(1+mu*t/s)/(nz(v)*prod(nz(t-u) for j, u in enumerate(xx) if i != j))
           for i, (t, v) in enumerate(zip(xx, hh))]
    p = Poly([0])
    for j in range(7):
        jac = S.Poly(S.jacobi(j, 1, 1, 2*prev.a.X-1), prev.a.X)
        jj = Poly([b(jac.nth(k)) for k in range(j+1)])
        p += jj*(sum((e*jj(t) for e, t in zip(ell, xx)), Z)/sqnorm(j) if j < 6 else alpha)
    return xx, p


def late_factor(y, g, h, h0, e, mu):
    pp, qq, cc, rr, la, kap = e
    U = 1+X*mu
    idx = [0, 1, 2, 4, 5, 6, 7]
    p = fit([y[i] for i in idx], [h[i]+kap*g[i] for i in idx])
    M = hull([y[i] for i in idx])
    L6 = hull([y[i] for i in range(2, 8)])
    d0, s0, t0 = h0
    dn = U*d0-L6*(mu*coeff(d0, 5))
    targets = [U*qq, U*rr, U*s0-L6*(mu*coeff(s0, 5)),
               U*t0-L6*(mu*coeff(t0, 5))]
    hs = []
    for j, k in enumerate(targets):
        q, r = divmod(X**j*p, M)
        lt = k+U*(kap-la*coeff(r, 3))-U*(pp*coeff(r, 4)+cc*coeff(r, 5))-dn*coeff(r, 6)
        b0, rem = divmod(p*lt-U*r.integral(), M)
        assert all(0 in z for z in rem)
        hs.append((q, lt, b0))

    def at(t, a):
        eta = (a-p(t))/nz(M(t))
        return ([t**j*eta+q(t) for j, (q, _, _) in enumerate(hs)],
                [(v(t)+eta*l(t))/nz(U(t)) for _, l, v in hs])

    return at, dn, targets[2:]


def actual():
    # All these inputs are exact rationals. No p=13 common root is needed.
    w, s, mu, alpha = (b(q) for q in ("-1/12", "-7/100", "0", "-50000"))
    yy, gg, hh, low, early_mat, hi, early_data = early(w)
    nz(early_data[4])
    nz(coeff(early_data[2], 3))
    early_x, T = density(yy, hh, s, mu, alpha)
    gamma = nz(coeff(T, 6))
    roots = boxes(T, [("-.35", "-.29"), (".18", ".22"), (".43", ".48"),
                     (".67", ".73"), (".87", ".91"), ("1.03", "1.10")], 68)
    # Last two roots label the old copies; the desired earliest forward new
    # row is the exterior root. Physical chronology is the reversed list.
    rseq = [1, 2, 3, 0]
    free_x = [roots[i] for i in rseq]
    xall = [Z, *early_x, *free_x, b(1), roots[4], roots[5]]
    assert len(xall) == 14
    for i, a in enumerate(xall):
        for u in xall[:i]:
            nz(a-u)
    cov = [nz(hull(xall[:i]+xall[i+1:]).integral()(b(1))) for i in range(14)]
    W = [nz(v/prod(nz(a-u) for j, u in enumerate(xall) if i != j))
         for i, (a, v) in enumerate(zip(xall, cov))]
    print("Six simple real sextic roots:", [a.str(13) for a in roots], flush=True)
    print("14 live scalar masses:", "".join("+" if v > 0 else "-" for v in W), flush=True)

    y = yy+[u/s for u in free_x]
    g = gg+[Z]*4
    h = hh+[nz(-u*(1+mu*u/s)/(gamma*cov[i])) for i, u in enumerate(free_x, 7)]
    wt = [W[0], W[1]/2, W[2], W[1]/2, *W[3:11]]
    xs = [1-s*u for u in y]
    a, c = 1-roots[4], 1-roots[5]
    B = hull([Z, a, c])
    test = B*B
    sigma = test.derivative()
    sv = [sigma(u) for u in xs]
    fv = [test(u) for u in xs]
    nz(sv[-1])

    fun, dnum, (sn, tn) = late_factor(yy, gg, hh, hi, early_data, mu)
    all_features = features(y, g, h)
    rows = [r+[Z]*4 for r in early_mat] + [[Z]*12 for _ in range(4)]
    # This literal pays the first chronological pivot set at every tail row;
    # it deliberately does not assert that the six unsolved gates vanish.
    es, bs = [], []
    largest = None
    for i in range(8, 12):
        n = i+1
        t, u = y[i], h[i]
        div = nz(1+mu*t)
        targets = low(t, g[i], u)+[
            t**7/7+u*dnum(t)/div, u*sn(t)/div, u*tn(t)/div]
        rows[i][:n] = prev.sol([f[:n] for f in all_features[:n]], targets[:n])
        E, V = fun(t, u)
        es.append(E)
        bs.append(V)
        if i < 11:
            # Near each late row the full high target is genuinely inconsistent
            # if any guarded square minor of [E-columns | V] is nonzero.
            size = i-7+1
            dd = []
            for ids in itertools.combinations(range(4), size):
                dd.append(Mat([[p[j] for p in [*es, V]] for j in ids]).det())
            largest = max(dd, key=lambda v: abs(v.mid()))
            nz(largest)
            print(f"Reverse row {i+1}: strict unpaid quotient minor", largest.str(14), flush=True)
        else:
            nz(Mat(es).det())
    assert all(0 in dot(row, f)-q for i, row in enumerate(rows)
               for f, q in zip(all_features[:9], low(y[i], g[i], h[i])))

    rev = [[s*wt[j]*rows[j][i]/nz(wt[i]) for j in range(12)] for i in range(12)]
    for i, row in enumerate(rev):
        row[-1] += (fv[i]-dot(row, sv))/sv[-1]
    assert all(0 in dot(row, sv)-v for row, v in zip(rev, fv))
    for i in range(12):
        new_row = [wt[j]*rev[j][i]/(s*wt[i]) for j in range(12)]
        assert all(0 in dot(new_row, f)-q for f, q in zip(all_features[:9], low(y[i], g[i], h[i])))

    feed = json.loads((RESEARCH / "dirk13-two-free-copy-eight-bank/generic-eight.json").read_text())
    rat = c/nz(a)

    def cp(pair):
        p, q = (Poly(v) for v in pair)
        return p(rat)/nz(q(rat))

    A = [[a*cp(z) for z in r]+[Z]*12 for r in feed["A"]]
    D0 = [[cp(z)/a**j for z in r] for j, r in enumerate(feed["D"])]
    c0 = [a*cp(z) for z in feed["c"]]
    rev = [list(r[::-1]) for r in rev[::-1]]
    xs.reverse()
    wt.reverse()
    for t, row in zip(xs, rev):
        lam = [t**(j+1)/(j+1)-dot(row, [v**j for v in xs]) for j in range(6)]
        A.append([dot(lam, col) for col in zip(*D0)]+row)
    cc = c0+xs
    bb = [W[11], Z, Z, Z, Z, W[12], Z, W[13]]+wt
    assert len(A) == len(bb) == 20
    assert all(A[i][j].is_zero() for i in range(20) for j in range(i+1, 20))
    assert all(0 in sum(row, Z)-t for row, t in zip(A, cc))
    assert sum(0 not in q for q in bb) == 15
    assert all(0 in dot(bb, [u**j for u in cc])-b(1)/(j+1) for j in range(14))
    star = [u**6 for u in cc]
    mix = 98*dot(bb, [v*dot(r, star) for v, r in zip(star, A)])-1
    nz(mix)
    print("20 actual rows, 15 nonzero physical weights, exact order-14 scalar rule.", flush=True)
    print("Strict order-14 mixed rooted defect 98 bᵀ[c⁶⊙A(c⁶)]−1:", mix.str(18), flush=True)
    defect = 15*dot(bb, [u**14 for u in cc])-1
    nz(defect)
    print("Order-15 scalar bush defect:", defect.str(18), flush=True)
    return A, bb


@cache
def parts(n, m=1):
    return [()] if not n else [(j, *v) for j in range(m, n+1) for v in parts(n-j, j)]


def all_trees(A, bb):
    ids = [[]]
    taps, den = [], []
    nst = len(bb)
    for n in range(1, 14):
        ids.append([])
        for p in parts(n-1):
            for U in itertools.product(*[itertools.combinations_with_replacement(ids[j], p.count(j))
                                        for j in sorted(set(p))]):
                t = tuple(j for u in U for j in u)
                o = [b(1)]*nst
                for j in t:
                    o = [x*y for x, y in zip(o, taps[j])]
                g = n*prod(den[j] for j in t)
                assert 0 in g*dot(o, bb)-1, (n, t)
                ids[n].append(len(den))
                den.append(g)
                taps.append([dot(row, o) for row in A] if n < 13 else None)
    assert len(den) == 20299
    print("All 20,299 literal rooted conditions independently enclosed through order 13.", flush=True)


if __name__ == "__main__":
    pair = actual()
    if "--all-trees" in sys.argv:
        all_trees(*pair)
