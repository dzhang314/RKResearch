"""Replay the original five reverse rows and attach an exact signed scalar rule."""
from flint import arb as A, arb_poly as AP, ctx, fmpq as Q, fmpq_mat as QM, fmpq_poly as P
from math import prod
from sympy import QQ

from causal import build, r, verify

ctx.prec = 600


def integrate(p):
    ans = 0
    for i, a in enumerate(p.coeffs()):
        ans += a/(i+1)
    return ans


def nz(z):
    assert z > 0 or z < 0
    return z


def encloses(z):
    assert z.is_finite() and z.contains(0)


def isolate(q, l, u):
    assert q(l)*q(u) < 0
    a = q(l) > 0
    for _ in range(420):
        m = (l+u)/2
        v = q(m)
        if v == 0:
            return A(m)
        if (v > 0) == a:
            l = m
        else:
            u = m
    return A((l+u)/2, (u-l)/2)


def scalar(xs, hs):
    rho, eta = Q(1, 1000), Q(1, 10**30)
    a, b = 4*rho, 5*rho
    yy = [rho*y for y in xs]  # three distinct proper sites
    x = P([0, 1])
    bpoly = prod(x-y for y in [Q(1), a, b])
    wpoly = -x*bpoly
    c = prod(x-y for y in yy)
    mu = [integrate(wpoly*x**j) for j in range(10)]
    gram = [[mu[i+j] for j in range(5)] for i in range(5)]
    assert all(QM([v[:j] for v in gram[:j]]).det() > 0 for j in range(1, 6))
    kappa = [eta/h for h in hs]
    rhs = [-sum(k*y**j/c.derivative()(y) for k, y in zip(kappa, yy)) for j in range(3)]
    for j in range(2):
        rhs.append(-sum(c[i]*rhs[i+j] for i in range(3)))
    sol = QM(gram).solve(QM([[v-mu[5+j]] for j, v in enumerate(rhs)]))
    q = P([sol[j, 0] for j in range(5)] + [Q(1)])
    om = x*bpoly*c*q
    assert om.degree() == 12
    assert not integrate(om) and not integrate(x*om)
    for y, k in zip(yy, kappa):
        div, rem = divmod(om, x-y)
        assert not rem and integrate(div) == k

    boxes = [(17, 18), (37, 38), (59, 60), (78, 80), (93, 94)]
    tail = [isolate(q, Q(l, 100), Q(u, 100)) for l, u in boxes]
    sites = [A(1), A(0), A(a), A(b), *map(A, yy), *tail]
    assert len(sites) == 12
    for i, y in enumerate(sites):
        for v in sites[:i]:
            nz(y-v)
    cofs, mass = [], []
    for i, y in enumerate(sites):
        k = AP.from_roots(sites[:i]+sites[i+1:])
        num = nz(integrate(k))
        cofs.append(num)
        mass.append(nz(num/nz(k(y))))
    for v, w in zip(cofs[4:7], kappa):
        encloses(v-A(w))
    one = A(1)
    for j in range(14):
        powers = [prod([u]*j) for u in sites]
        encloses(sum(w*u for w, u in zip(mass, powers))-one/(j+1))

    # The first origin and the returning origin are literal distinct rows.
    w0_return = mass[1]*A(eta)/cofs[1]
    w0_first = mass[1]-w0_return
    old = [mass[0], mass[2]/2, mass[3]/2]
    late = [w0_first, mass[4], mass[5], w0_return, mass[6],
            mass[2]/2, mass[3]/2, *mass[7:]]
    lx = [A(0), A(yy[0]), A(yy[1]), A(0), A(yy[2]), A(a), A(b), *tail]
    lh = [A(0), A(hs[0]), A(hs[1]), A(1), A(hs[2]),
          A(0), A(0), *[A(eta)/k for k in cofs[7:]]]
    assert len(lx) == len(lh) == len(late) == 12
    for w in old+late:
        nz(w)
    for h in lh[1:5]+lh[7:]:
        nz(h)
    B = AP([A(v) for v in bpoly.coeffs()])
    sigma = -(B*B).derivative()
    nz(sigma(tail[-1]))
    H = [w*h*A(rho**3) for w, h in zip(late, lh)]
    for j in range(9):
        moment = sum(h*B(u)*prod([u]*j) for u, h in zip(lx, H))
        if j < 8:
            encloses(moment)
        else:
            encloses(moment-A(eta*rho**3))
            nz(moment)
    v = (1-b)/(1-a)
    assert v*(v-1)*(v+1)*(3*v-2)*(16*v-5)*(5*v*v-5*v+1)*(32*v*v-32*v+7)
    print("Exact signed P13 scalar rule on 12 distinct sites, all 15 physical old/late weights live.")
    print("True split origin heights, eight BP7 adjoint moments, and nonzero next diffuse moment and restore divisor.")


if __name__ == "__main__":
    xs, hs, rows, ts, marks = build()
    verify(xs, hs, rows, ts, marks)
    print("Five literal moving reverse rows, all six scalar actions and three marked actions, verified exactly in Q(r).")
    val = lambda f: Q(str(f.evaluate(r, Fval)))
    Fval = QQ(3, 2)
    yy, hh = [val(xs[i]) for i in [1, 2, 4]], [val(hs[i]) for i in [1, 2, 4]]
    assert yy == [Q(1), Q(3, 2), Q(15, 11)] and hh == [Q(1, 6), Q(3, 32), Q(285, 2662)]
    assert val(rows[4][3]) == Q(225, 58564)
    print("At r=3/2, the return has actual nonzero tap 225/58564 in the third proper row.")
    scalar(yy, hh)
