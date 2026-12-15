#!/usr/bin/env python3
"""Exact mixed-gate and order-ten resultant using the sealed AP/AP seed."""
from hashlib import sha256
from pathlib import Path
import sys

from sympy import Poly, Rational, cancel, fraction, symbols

packet = Path(__file__).resolve().with_name("sdirk14-order9-movable-double-merge")
for name, digest in (
    ("family.py", "aade3e47b3060381d37b26acdc4e498d7db1634306510088d78aabdc7abd64f6"),
    ("witness.py", "922487905a85582dd2a836e9167f1d68bd8368a9d2bd0737185a31f22e458ac0"),
    ("root.json", "7575bc9e9e3e8fc2b0b59464397b4277bc9d37047fe8d66d22f21756eee97a9a"),
):
    assert sha256((packet / name).read_bytes()).hexdigest() == digest
sys.path.insert(0, str(packet))
import family
import witness
assert Path(family.__file__).resolve() == packet / "family.py"
assert Path(witness.__file__).resolve() == packet / "witness.py"
from family import card, front, shift
from witness import (Ball, forward, hull, integ, matvec, mesh, peval,
                     pmul, prod, replay_root, strength)

def sign(x):
    return 1 if x.lo > 0 else -1 if x.hi < 0 else 0

def enclosure(x, places):
    k = 10**places
    return x.lo*k//Ball.unit, -(-x.hi*k//Ball.unit)

one, zero = Ball.fromval(1), Ball.fromval(0)

def scale(p, c):
    return [c*x for x in p]

def add(*ps):
    out = [zero]*max(map(len, ps))
    for p in ps:
        for i, x in enumerate(p):
            out[i] = out[i]+x
    return out

def J(p):
    return [zero]+[x/(i+1) for i, x in enumerate(p)]

def ap_payloads(d_coord):
    # In a=1+lambda, Z interpolates (X-1)*g on the four actual AP
    # coordinates. Use the sealed AP formulas, not stored eliminant data.
    a, d = symbols("a d")
    x, g, *_ = front(a, d)
    g = list(map(cancel, g))
    cards = [card(x[1:], i) for i in range(3)]
    coeff = [cancel(sum(g[i+1]*cards[i][j] for i in range(3))) for j in range(3)]
    z = pmul([-1, 1], coeff)
    fden = a**3-7*a**2+10*a-2
    g4den = fraction(g[3])[1]
    common = -(a**2-4*a+2)/(12*fden*g4den)

    def ball(q):
        q = Rational(q)
        return Ball.fromval(int(q.p))/int(q.q)

    result = []
    for x0, degree in ((Rational(1), 6), (2*a-1, 10)):
        p = Poly(cancel(shift(z, x0)/common), a, d)
        assert p.degree(a) == degree and p.degree(d) == 1
        out = [zero]
        for j in range(degree, -1, -1):
            c = ball(p.nth(j, 0))+d_coord*ball(p.nth(j, 1))
            out = add(pmul(out, [one, one]), [c])
        assert out[-1].lo == out[-1].hi == 0
        result.append(out[:-1])
    print("exact shifted AP payloads: degrees 6 and 10")
    return result

def sylvester_det(p, q):
    m, n = len(p)-1, len(q)-1
    p, q = list(reversed(p)), list(reversed(q))
    rows = [[zero]*j+p+[zero]*(n-1-j) for j in range(n)]
    rows += [[zero]*j+q+[zero]*(m-1-j) for j in range(m)]
    z = one
    for j in range(m+n):
        i = max(range(j, m+n), key=lambda i: strength(rows[i][j]))
        if i != j:
            rows[j], rows[i] = rows[i], rows[j]
            z = -z
        pivot = rows[j][j]
        assert sign(pivot)
        z = z*pivot
        for i in range(j+1, m+n):
            a = rows[i][j]/pivot
            for k in range(j+1, m+n):
                rows[i][k] = rows[i][k]-a*rows[j][k]
    return z

def main():
    af, df, vf, wf, G, H0, Cstar = replay_root(packet/"root.json")
    xf, Af, Df, _ = forward(af, df, vf, wf, True)
    gf = [v-x*x/2 for v, x in zip(matvec(Af, xf), xf)]
    u, v = [matvec(Df, r) for r in
            ([x*x*g for x, g in zip(xf, gf)], [g*g for g in gf])]
    assert sign(u[2]*v[3]-u[3]*v[2])
    print("fixed forward residual cubics independent")

    base = mesh(vf, wf, G, H0, Cstar)
    g, r, t, c, p, w = base
    b = [integ(card(base, i)) for i in range(6)]
    eps = integ(hull(base), 3)
    Q4 = hull([g, c, p, w])
    A, B = b[1]*peval(Q4, r), b[2]*peval(Q4, t)
    V = b[0]*prod(g-x for x in (c, p, w))
    assert all(sign(a) for a in [eps, A, B, V, G, H0])

    # Polynomial variable lambda=H/G, with a=1+lambda.
    H = [zero, G]
    hg, hb = [-2*H0, G], [-H0, 2*G]
    D = pmul([-H0,G], pmul(hb,hg))
    H2 = pmul(H,H)
    E0 = add(pmul(D, add([eps/(2*H0*H0)], scale(H2, 4*V*H0*H0))),
             scale(pmul(H2, add(scale(hg, 2/A), scale(hb, 1/(2*B)))), 2*V*eps/H0))
    E2 = scale(hg, eps/2)
    p6, p10 = ap_payloads(c/G)
    P = add(pmul(E0,p6), scale(pmul(E2,p10), -1))

    # Coefficients of the old reverse hull in lambda, as polynomials in Y.
    Yg, Qfix = [-g,one], hull([g,c])
    old = [pmul(Qfix,pmul(Yg,Yg)), scale(pmul(Qfix,Yg),-3*G),
           scale(Qfix,2*G*G)]
    Qport = hull([p,w])
    def read(q):
        return [integ(pmul(pmul(Qport,q),J(o))) for o in old]
    U = add(scale(pmul(D,read(hull([r,t]))),-1),
            scale(add(pmul(scale(hg,1/A),read([-t,one])),
                      pmul(scale(hb,1/(2*B)),read([-r,one]))),eps/(H0*H0)))

    assert len(P)==12 and len(U)==6 and sign(P[-1]) and sign(U[-1])
    det = sylvester_det(P,U)
    assert sign(det)==1
    print("guarded degrees 11 and 5, all 16 Sylvester pivots separated")
    print("Sylvester determinant in units 1e-110:",enclosure(det,110))

if __name__ == "__main__":
    main()
