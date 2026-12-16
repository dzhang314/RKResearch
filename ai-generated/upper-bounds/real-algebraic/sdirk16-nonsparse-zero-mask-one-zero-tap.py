#!/usr/bin/env python3
"""Complementary zero-mask terminal 1, zero second tap: every penultimate label."""
from pathlib import Path
from runpy import run_path

assert __debug__
base = Path(__file__).resolve().parent
u = run_path(str(base / "sdirk16-nonsparse-masked-one-two-fresh.py"))
p, ap = u["p"], u["ap"]
Ball, one, zero, peval, sep, margin, cover, RT, add, mul, scale, sub, xap, xsc, xneg, xmul, quo, at = (
    u[k] for k in ("Ball", "one", "zero", "peval", "sep", "margin", "cover", "RT", "add", "mul",
                   "scale", "sub", "xap", "xsc", "xneg", "xmul", "quo", "at"))
M, hull, mu, K = (p[k] for k in ("M", "hull", "mu", "K"))
R0, R1, R2, VT = (p["prior"][k] for k in ("R0", "R1", "R2", "VT"))

def lift(f):
    return [[v] for v in f]

def ep(F, x):
    """Evaluate in X, retaining a-polynomial coefficients."""
    out = F[-1]
    for v in F[-2::-1]:
        out = add(mul(out, x), v)
    return out

def bmodel(F):
    """Coefficients of the complementary quadratic B_R, with R=F."""
    r0, r1, r2, r3, r4 = F
    rs = add(*F)
    u0 = scale(add(r1, r2, scale(r3, -1), scale(r4, -9), scale(rs, -3)), -one/2)
    u1 = scale(add(r2, scale(r3, 5), scale(r4, 19), rs), -one/2)
    return [sub(scale(u0, 5), scale(add(r3, scale(r4, 5), rs), 2)),
            add(scale(u1, 5), scale(u0, -1), scale(r3, 2), scale(r4, 8)),
            add(scale(u1, -1), scale(r4, 2))]

def omega_polynomial(q, product=mul, difference=sub):
    """Ascending coefficients of Ω from q_j=M(X^j Q)."""
    q0, q1, q2, q3 = q
    return [difference(product(q2, q2), product(q1, q3)),
            difference(product(q0, q3), product(q1, q2)),
            difference(product(q1, q1), product(q0, q2))]

def omega_guard():
    import sympy as S
    q0, q1, q2, q3, t = S.symbols("q0 q1 q2 q3 t")
    O = omega_polynomial((q0, q1, q2, q3), lambda a, b: a*b, lambda a, b: a-b)
    direct = (q2-t*q1)**2-(q1-t*q0)*(q3-t*q2)
    assert S.expand(sum(c*t**j for j, c in enumerate(O))-direct) == 0

def third_model_guard():
    import sympy as S
    X, r = S.symbols("X r")
    K0 = -X**2/2+2*X-1
    J = lambda f: S.integrate(f, X)
    R = J(J(K0))-2*J(K0)+K0
    s = (r-2)/2
    q2 = X**2-4*X+r
    Q = (X-1)*q2
    HC = (5-X)*s-2*(X-1)
    F = S.rem(R,Q,X)+R.subs(X,1)*q2
    U = S.cancel((K0*F-s*R)/Q)
    assert S.expand(U-(7-X)/12) == 0
    assert S.expand(HC*U-F-3*s/4) == 0

def scalar_data():
    a = [zero, one]
    b = [4*one, -one]
    r = mul(a, b)
    s = sub(scale(r, one/2), [one])
    Q = [scale(r, -1), add(r, [4*one]), [-5*one], [one]]
    Om = omega_polynomial(tuple(ap["xm"](Q, i) for i in range(4)))
    HC = [add(scale(s, 5), [2*one]), add(scale(s, -1), [-2*one])]
    g = xmul(Om, HC)
    f = mu(K)
    R, V = RT(one), VT(one)
    B = [v[0] for v in bmodel(lift(R))]
    VB = [v[0] for v in bmodel(lift(V))]
    S0 = -B[1]/sep(B[2])
    omega = sep(VB[1]+S0*VB[2])

    def wedge(i, j):
        return sub(scale(g[j], f[i]), scale(g[i], f[j]))

    E0 = add(wedge(1, 0), scale(wedge(2, 0), S0), scale(wedge(3, 0), S0*S0))
    E1 = add(scale(wedge(3, 0), -1), wedge(2, 1), scale(wedge(3, 1), S0))
    E2 = wedge(3, 2)
    return a, b, Om, HC, R, V, B, S0, omega, (E0, E1, E2)

def bracket(R, V, S0, omega):
    """Clear the penultimate model using the shared two-row condition."""
    B = bmodel(R)
    lr = add(B[1], scale(B[2], S0))
    return xap(xsc(R, [omega]), xneg(xsc(lift(V), lr)))

def product_projection(E, numerator, denominator):
    E0, E1, E2 = E
    return add(mul(E0, mul(denominator, denominator)),
               mul(E1, mul(numerator, denominator)), mul(E2, mul(numerator, numerator)))

def complete_pair(a, Y, Z):
    Hq = mul(hull([one, a, 4-a]), hull([Y, Z]))
    U = sep(M(Hq))
    return U, M([zero]+Hq)/U

def fsharp(R, a, b):
    r = a*b
    r0, r1, r2, r3, r4 = R
    rs = sum(R)
    return [r0+r*(r3+5*r4+rs), r1-(r+4)*r3-(4*r+20)*r4-4*rs,
            r2+5*r3+(21-r)*r4+rs]

def third_cuts(a, Y, Z, P0, B, om, hc, *, terminal=None, other_old=None):
    b = 4-a
    sep((a*b-2)/2)
    U, w = complete_pair(a, Y, Z)
    P = mu(mu(K))
    R = RT(one if terminal is None else terminal)
    BT = B[0]-B[2]*P0
    left = lambda x: BT*peval(P, x)-3*peval(R, x)/4
    cut_b = left(b if other_old is None else other_old)
    D = BT*peval(fsharp(P, a, b), w)-3*peval(fsharp(R, a, b), w)/4
    cuts_w = []
    for y, z in ((Y, Z), (Z, Y)):
        for d in (y-z, y-1, y-a, y-b, z-1, z-a, z-b, w-y, w-z, w-1, w-a, w-b):
            sep(d)
        HCy = sep(peval(hc, y))
        cuts_w.append(HCy*U*U*left(w)+3*peval(mu(K), y)*peval(om, z)*D)
    return cut_b, cuts_w


def old_penultimate(data):
    a, b, Om, HC, R, V, B, S0, omega, E = data
    # By the old-pair symmetry, the penultimate is a and b is the other old label.
    Ra = [add([u], scale(a, v), scale(mul(a, a), w)) for u, v, w in zip(R0, R1, R2)]
    Rbar = bracket(Ra, V, S0, omega)
    Bbar = bmodel(Rbar)
    G0 = xap(xsc(Rbar, [B[0]]), xneg(xsc(lift(R), Bbar[0])))
    G1 = xap(xsc(Rbar, [-B[2]]), xsc(lift(R), Bbar[2]))
    g0 = quo(ep(G0, b), [-one, one])
    g1 = quo(ep(G1, b), [-one, one])
    F = product_projection(E, scale(g0, -1), g1)
    HCb = ep(HC, b)
    allowed = quo(F, HCb)
    assert tuple(len(p)-1 for p in (g0, g1, F, HCb, allowed)) == (5, 5, 16, 3, 13)

    poles = cover(g1, 126)
    assert len(poles) == 5
    assert min(margin(peval(g0, a)) for a in poles) > (1<<15)*Ball.unit

    # Three distinct roots of HCb, in (-3,-2), (1,2), (3,4).
    forbidden = cover(HCb, 126)
    assert len(forbidden) == 3
    for a, (lo, hi) in zip(forbidden, ((-3, -2), (1, 2), (3, 4))):
        assert lo*Ball.unit < a.lo <= a.hi < hi*Ball.unit
        sep(a-1)
        sep(peval(g1, a))
        sep(2*(4-a)-S0)

    retained = cover(allowed, 126)
    assert len(retained) == 11
    negatives = 0
    cuts_b, cuts_w = [], []
    for a in retained:
        b = 4-a
        P0 = -peval(g0, a) / sep(peval(g1, a))
        disc = S0*S0-4*P0
        if disc.hi < 0:
            negatives += 1
            continue
        sigma = p["square_root"](disc)
        Y, Z = (S0+sigma)/2, (S0-sigma)/2
        for d in (a-1, b-1, a-b):
            sep(d)
        cb, cw = third_cuts(a, Y, Z, P0, B, at(Om, a), at(HC, a))
        cuts_b.append(cb)
        cuts_w.extend(cw)
    assert negatives == 2 and len(cuts_b) == 9 and len(cuts_w) == 18
    assert min(map(margin, cuts_b+cuts_w)) > Ball.unit//16
    print("Old penultimate: 5 product-pole cuts, 3 exact old collisions,")
    print("2 negative discriminants, 9 old and 18 non-old third-live cuts.")

def nonold_penultimate(data):
    _, _, _, _, R, V, B, S0, omega, E = data
    # By symmetry, a is third and b fourth; the third non-old clock is penultimate.
    Rstar = mu(mu(K))
    g0 = sub(scale(Rstar, B[0]), scale(R, 3*one/4))
    g1 = scale(Rstar, B[2])
    proj = product_projection(E, g0, g1)
    assert len(proj) == 15
    pp = cover(g1, 122)
    rr = cover(proj, 122)
    assert len(pp) == 4 and len(rr) == 14
    assert min(margin(peval(g0, a)) for a in pp) > 32*Ball.unit
    negatives = 0
    gates = []
    for a in rr:
        P0 = peval(g0, a) / sep(peval(g1, a))
        d = S0*S0-4*P0
        if d.hi < 0:
            negatives += 1
            continue
        sigma = p["square_root"](d)
        y, z = (S0+sigma)/2, (S0-sigma)/2
        _, w = complete_pair(a, y, z)
        Rbar = [c[0] for c in bracket(lift(RT(w)), V, S0, omega)]
        Cbar = [c[0] for c in bmodel(lift(Rbar))]
        G = add(scale(Rbar, B[0]-P0*B[2]), scale(R, -(Cbar[0]-P0*Cbar[2])))
        gates.append(max(margin(peval(G, a)), margin(peval(G, 4-a))))
    assert negatives == 2 and len(gates) == 12
    assert min(gates) > 256*Ball.unit
    print("Non-old penultimate: 4 product-pole cuts, 2 negative discriminants,")
    print("12 unordered early-clock pairs rejected by an old endpoint-model evaluation.")

if __name__ == "__main__":
    omega_guard()
    third_model_guard()
    shared = scalar_data()
    old_penultimate(shared)
    nonold_penultimate(shared)
