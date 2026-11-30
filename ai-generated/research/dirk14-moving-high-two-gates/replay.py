"""Exact replay of the two moving high-gate reductions; see README.md."""
from pathlib import Path
import sys
from math import comb
import sympy as S

HERE = Path(__file__).resolve().parent
RESEARCH = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else HERE.parent
PREFIX = RESEARCH / "dirk14-paid-high-reverse-eleven"
if not PREFIX.is_dir():
    PREFIX = HERE.parent / "dirk14-paid-high-reverse-eleven"
sys.path.insert(0, str(PREFIX))
from exact_tower import Poly, Q, deter3, q


def gate(M, p, L):
    K = M.K
    X = Poly(K, [0, 1])
    Z = 0 * X
    assert M.deg() == 7 and M.lc() == 1 and M[0] == 0 and M[1] != 0
    assert p.deg() == 6 and p[0] == 0 and all(l.deg() <= 5 for l in L)
    n = p[6]
    m = divmod(X * p, M)[1][6] / n
    d = X - m
    f = n * M - d * p
    ell = f[5]
    C = L[1]
    c3 = C[3]
    assert f.deg() == 5 and C.deg() == 3
    a0 = ell * c3
    qs = [Z, Z + n, d * n, d**2 * n - ell]
    rs = [p, -f, -d * f, -d**2 * f + M * ell]
    for j, (q0, r0) in enumerate(zip(qs, rs)):
        assert divmod(d**j * p, M) == (q0, r0)
    B = [(p * l - r.J()).div(M) for l, r in zip(L, rs)]
    T = (f * C - d * f.J()).div(M)
    assert T.deg() == 1 and T[1] == a0
    t = -T[0] / a0
    assert t != 0 and d(t) != 0 and M(t) != 0 and f(t) != 0
    eta = -n / d(t)
    assert C(m) * eta == a0
    k = ell / eta
    rho = 1 / c3
    a = (C[2] + 3 * m * c3) / c3
    b = (C[1] + 2 * m * C[2] + 3 * m*m * c3) / c3
    assert C == c3 * (d**3 + a * d**2 + b * d + k)
    assert rs[3] + k * rs[0] == (a * d + b) * f - rho * f.J()
    assert L[3] + k * L[0] == (rho * d - b) * C - (a + rho) * L[2]

    R0 = L[2] - d * C
    S0 = n * R0 - d * (B[2] - d * B[1])
    assert S0 == (f * R0 + d * f.J().J()).div(M) and S0.deg() <= 3
    delta = [-l[5] for l in L]
    mu = -S0(t) / (t * S0(t) + (f(t) / t) * delta[2])
    U = 1 + mu * X
    assert U(t) != 0
    Lu = [U*l + mu*M.div(X)*u for l, u in zip(L, delta)]
    Bu = [U*b + mu*p.div(X)*u for b, u in zip(B, delta)]
    assert Lu[3] + k * Lu[0] == (rho * d - b) * Lu[1] - (a + rho) * Lu[2]
    assert Bu[3] + k * Bu[0] == (rho * d - b) * Bu[1] - (a + rho) * Bu[2]
    for ll, rr, bb in zip(Lu, rs, Bu):
        assert p*ll-U*rr.J() == M*bb
    E1 = [eta, K(0), K(0), -ell]
    V1 = [(bb(t) + eta*ll(t))/U(t) for bb, ll in zip(Bu, Lu)]
    assert all(eta * u == V1[0] * v for u, v in zip(V1, E1))

    R = Lu[2] - d * Lu[1]
    BB = Bu[2] - d * Bu[1]
    psi = lambda a0v: a0v[3] + k*a0v[0] + a*a0v[2] + b*a0v[1]
    for x0 in [K(0), K(1)]:
        E = [q0 + d**j*x0 for j, q0 in enumerate(qs)]
        Vu = [bb + ll*x0 for bb, ll in zip(Bu, Lu)]
        assert psi(E)*c3 == B[1]+C*x0
        assert psi(Vu)*c3 == -(Vu[2]-d*Vu[1])
    SS = n*R-d*BB
    NN = SS.div(X-t)
    assert NN.deg() <= 2
    assert d * (R*B[1]-C*BB) == (X-t)*(NN*C-a0*R)
    Q2 = (R*B[1]-C*BB).div(X*(X-t))
    assert 0 <= Q2.deg() <= 2

    EE = [q0*R - d**j*BB for j, q0 in enumerate(qs)]
    VV = [bb*R - ll*BB for bb, ll in zip(Bu, Lu)]
    assert VV[2] == d * VV[1]
    F = deter3([[E1[j], EE[j], VV[j]] for j in [0, 1, 3]])
    assert F == -eta/c3 * U * (X*(X-t)*Q2)**2
    return t, eta, mu, Q2


def rational_example(g):
    # Four unrelated exact abstract examples. They do not stand for
    # physical data or replace the universal proof in the README.
    x = S.Symbol("x")
    P = lambda a: S.Poly(a, x, domain=S.QQ)
    m, t = g+2, g+4
    f = P(x*(x**4-x*x+g*x+1))
    C = P(x**3+2*g*x*x+3*x)
    C -= P(C(t) + (m-t)*f.integrate()(t)/f(t))
    M = (f*C + P(m-x)*f.integrate()).exquo(P(x-t)).monic()
    n = f(m)/M(m)
    p = (f-n*M).exquo(P(m-x))
    L6, p0 = M.exquo(P(x)), p.exquo(P(x))
    inv = S.invert(p0, L6)
    L = []
    for j in range(4):
        _, r = divmod(P((x-m)**j)*p, M)
        L.append((inv*r.integrate().exquo(P(x))).rem(L6))
    exact = lambda p: Poly(Q, [q(p.nth(i)) for i in range(p.degree()+1)])
    out = gate(exact(M), exact(p), list(map(exact,L)))
    assert out[0] == t and out[3].deg() == 2


if __name__ == "__main__":
    for g in range(1, 5):
        rational_example(g)
    print("Four independent rational inputs: exact first line and second quadratic.")
    import reverse as fixed
    L = [sum((fixed.L0[i]*comb(j,i)*(-fixed.m)**(j-i)
              for i in range(j+1)), fixed.X*0) for j in range(4)]
    t, eta, mu, Q2 = gate(fixed.M, fixed.p, L)
    assert (t, eta, mu) == (fixed.t, fixed.eta1, fixed.mu)
    assert Q2.divc(Q2.lc()) == fixed.q2
    print("Published physical branch: exactly the same t, eta, mu and monic q2.")
