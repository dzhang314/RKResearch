"""Exact contracting gates in an explicit splitting field (requires python-flint)."""
from itertools import combinations, permutations
from math import isqrt

from flint import fq_default_ctx, fq_default_poly_ctx


def run(p):
    assert all(p % d for d in range(2, isqrt(p)+1))
    k = fq_default_ctx(p, 24, 'q')
    C = fq_default_poly_ctx(k)
    X, zero, one = C.gen(), C.zero(), k(1)

    def F(n):
        return k(int(n) % p)

    def exact(f, g):
        q, r = divmod(f, g)
        assert r.is_zero()
        return q

    def integral(f):
        return C([F(0)]+[v/(i+1) for i, v in enumerate(f.coeffs())])

    def interp(nodes, vals):
        t = zero
        for j, (r, v) in enumerate(zip(nodes, vals)):
            a = C([v])
            for l, u in enumerate(nodes):
                if j != l:
                    a = a*(X-u)/(r-u)
            t += a
        return t

    def all_roots(f, m, allow_multiple=False):
        # No discard of nonsplit factors or multiple roots is permitted.
        assert f.degree() == m
        rr = f.roots()
        assert sum(rep for _, rep in rr) == m
        assert allow_multiple or all(rep == 1 for _, rep in rr)
        return [v for v, rep in rr for _ in range(rep)]

    def resultant(f, g):
        a, b = f.degree(), g.degree()
        if a < 0 or b < 0:
            return F(0)
        if b == 0:
            return g[0]**a
        if a < b:
            return (-1)**(a*b)*resultant(g, f)
        r = f % g
        if r.is_zero():
            return F(0)
        return (-1)**(a*b)*g[b]**(a-r.degree())*resultant(g, r)

    def line_gate(ys, z, cap):
        rr = [ys[i]*z[j]-ys[j]*z[i] for i, j in combinations(range(4), 2)]
        f, g = rr[0], sum(rr[1:], zero)
        # The nominal homogeneous forms have no common root at infinity.
        assert max(f.degree(), g.degree()) == cap
        # Use the same homogeneous resultant at every component.
        value = resultant(f, g)
        if f.degree() < cap:
            value *= ((-1)**cap*g[cap])**(cap-f.degree())
        if g.degree() < cap:
            value *= f[cap]**(cap-g.degree())
        assert not value.is_zero()
        return value

    def det3(cols, inds):
        a, b, c = cols
        i, j, k = inds
        return (a[i]*(b[j]*c[k]-b[k]*c[j])+a[j]*(b[k]*c[i]-b[i]*c[k])
                +a[k]*(b[i]*c[j]-b[j]*c[i]))

    fixed = 132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
    base = [F(i) for i in range(p) if fixed(F(i)).is_zero()]
    assert len(base) == 5
    H = X**2*(2-X)
    w0 = -X**3*(3*X**2-15*X+20)/12
    w1 = (14-3*X**2-3*X)/12
    dims = [0, 0]
    predims = [0, 0]
    norms = [one, one, one]
    for beta, eps in permutations(base, 2):
        rho = -C.one()
        for r in base:
            if r != beta and r != eps:
                rho *= X-r
        for mode in (0, 1):
            # Mode 0: physical 3 is doubled; mode 1: it is a model.
            ts = [beta] if not mode else all_roots(rho(2*X)+4*rho, 3)
            for s in ts:
                wt = -rho(2*s)/4
                P = rho(s*X)/wt
                D = beta/s
                v, pd = H(D), P(D)
                hs = all_roots(P-H, 3)
                if not mode:
                    assert D == 1
                    cfgs = list(combinations(hs, 2))
                else:
                    assert D != 1 and P(one) == 1 and one in hs
                    cfgs = [(one, m) for m in hs if m != one]
                assert not (v*(v-pd)).is_zero()
                assert D not in hs and F(2) not in hs
                assert len(cfgs) == (2 if mode else 3)
                for h1, h2 in cfgs:
                    predims[mode] += 1
                    old = [F(2), h1, h2]
                    J = (X-2)*(X-h1)*(X-h2)
                    L = interp(old, [F(0), w1(h1)+w0(h1)/P(h1), w1(h2)+w0(h2)/P(h2)])
                    u = w0(D)+(w1(D)-L(D))*v
                    kappa = u/(v*(v-pd))
                    pinv = P.inverse_mod(J)

                    def modm(n):
                        return -(n*pinv % J)

                    def condition(n):
                        return n(D)+v*modm(n)(D)+3*n(F(2))*u/4

                    n0 = X+X**2
                    a0 = condition(n0)
                    assert not a0.is_zero()
                    ns = [a0*X**i-condition(X**i)*n0 for i in range(2, 6)]
                    assert all(condition(n).is_zero() for n in ns)
                    Is = [integral(n) for n in ns]
                    ls = [3*n(F(2))/4 for n in ns]
                    ms = [modm(n) for n in ns]
                    v8 = -w0(D)/(kappa*v)
                    assert v8 != v and not v8.is_zero()
                    qb = (v+v8-pd)/(v*v8)
                    cs = [interp(old+[D], [-i(r)/P(r) for r in old]+[-qb*i(D)]) for i in Is]
                    ys = [exact(i+P*c, J) for i, c in zip(Is, cs)]
                    z8 = [n(D)+v8*m(D)+l*kappa*v8*(v8-pd) for n, m, l in zip(ns, ms, ls)]
                    norms[0] *= line_gate(ys, z8, 3)
                    quad = exact(w0+(w1-L)*P, J)
                    for y in all_roots(quad, 2, allow_multiple=True):
                        dims[mode] += 1
                        assert y not in old and y != D and not P(y).is_zero()
                        cs = [interp(old+[y], [-i(r)/P(r) for r in old+[y]]) for i in Is]
                        ys = [exact(i+P*c, J*(X-y)) for i, c in zip(Is, cs)]
                        z8 = [n(y)+P(y)*m(y) for n, m in zip(ns, ms)]
                        norms[1] *= line_gate(ys, z8, 2)
                        cd = [c(D) for c in cs]
                        td = [-(i(D)+v*b)/u for i, b in zip(Is, cd)]
                        # Same minor throughout, including every specialization.
                        value = det3([cd, td, z8], [0, 1, 3])
                        assert not value.is_zero()
                        norms[2] *= value
    assert predims == [60, 120] and dims == [120, 240]
    print("split prime", p, "prefix dimensions", *predims, "model-eighth dimensions", *dims)
    print("three universal gate norms", *(int(z) for z in norms))


for prime in (653, 709):
    run(prime)
print("all ninth-row roles excluded for a scored fourth row with distinct sixth/seventh clocks")
