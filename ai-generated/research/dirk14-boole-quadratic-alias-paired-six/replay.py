"""True fifth-proper contact using the independent top-grade reciprocal moves."""
import importlib.util
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location(
    "five", HERE.parent / "dirk14-boole-quadratic-alias-paired-five/replay.py")
five = importlib.util.module_from_spec(spec)
spec.loader.exec_module(five)

B, P, Mat, X, O, Z = five.B, five.P, five.Mat, five.X, five.ONE, five.ZERO
nz, dot, isolate, kap = five.nz, five.dot, five.isolate, five.kap
U = 1 + X * X


def fit(x, v):
    m = Mat([[a**j for j in range(len(x))] for a in x])
    nz(m.det())
    return P(list(m.solve(Mat([[b] for b in v]))))


def row(x, v):
    m = Mat([[a**j for a in x] for j in range(len(x))])
    nz(m.det())
    return list(m.solve(Mat([[b] for b in v])))


def dotp(p, polys):
    return sum((c * q for c, q in zip(p.coeffs(), polys)), P([]))


def low(q, h):
    nodes, hs = [Z, *q], [Z, *h]
    s, rr = [P([]), P([]), P([O])], []
    for i, (x, y) in enumerate(zip(nodes, hs)):
        xs = nodes[:i + 1]
        r = row(xs, [x**(j + 1) / (j + 1) + y*s[j](x) for j in range(i + 1)])
        rr = [u + [Z] for u in rr] + [r]
        if i >= 2:
            vals = [(dot(u, [a**(i + 1) for a in xs]) - z**(i + 2)/(i + 2))/g
                    for z, g, u in zip(xs[1:], hs[1:i + 1], rr[1:])]
            s.append(fit(xs[1:], vals))
    assert 0 in rr[4][4]
    m = []
    for j in range(3):
        vals = [dot(r, [t**j * g for t, g in zip(nodes, hs)])/u
                for r, u in zip(rr[1:], h)]
        n = j + 2
        m.append(fit(q[:n], vals[:n]))
    return nodes, hs, s, m, rr


def fifth_geometry(q, h, pi, last_pi):
    nodes, hs, t, r, rr = low(q, h)
    H, M = fit(nodes, hs), P.from_roots(nodes)
    e = nz(H[4])
    V0, W = r[0] - dotp(H, t), -H.integral().integral()
    U0 = r[1] - dotp(X * H, t) - X*V0
    A0, A1 = e * M.integral() - W, e * dotp(M, t) + U0
    qa, qb, qc = -A1, e*M*V0 - A0 + H*A1, -e*M*H.integral() + H*A0

    def lower(x):
        a, b, c = qa(x), qb(x), qc(x)
        dd = b*b - 4*a*c
        assert dd > B("1.94e-6")
        hh = (-b - dd.sqrt()) / nz(2*a)
        return nz(hh), dd

    class Scalar:
        def __call__(self, x):
            hh, _ = lower(x)
            return pi(x) - kap*hh/nz(x*U(x))

        def eval_derivative(self, x):
            hh, _ = lower(x)
            hh1 = -(qa.derivative()(x)*hh*hh + qb.derivative()(x)*hh + qc.derivative()(x)) \
                / nz(2*qa(x)*hh + qb(x))
            xu = nz(x*U(x))
            return pi.derivative()(x) - kap*(hh1*xu - hh*(1 + 3*x*x))/(xu*xu)

        def derivative(self):
            return self.eval_derivative

    ff = Scalar()
    c, eps = last_pi.mid(), B("1e-16")
    nz(ff.eval_derivative(c+B(0,eps.upper())))
    nx = isolate(ff, [((c - eps).mid(), (c + eps).mid())], "1e-105")[0]
    nh, ds = lower(nx)
    assert 0 in qa(nx)*nh*nh + qb(nx)*nh + qc(nx)
    for u in nodes:
        nz(nx - u)
    print("True fifth-proper height", nh.str(15), "quadratic discriminant", ds.str(15))
    print("Fifth scalar ingress derivative", ff.eval_derivative(nx).str(13))

    # Both inactive-on-the-prefix controls are evaluated at the new exact clock.
    pad = fit(q, [1/nz(U(x)) for x in q])
    v = lambda x: 1/nz(U(x)) - pad(x)
    alpha = (nh*U0(nx) - W(nx)) / nz(nh*e*v(nx))
    tt = lambda j, x: t[j](x) + (alpha*v(x) if j == 5 else Z)
    xx, hh = [*nodes, nx], [*hs, nh]
    rn = row(xx, [nx**(j + 1)/(j + 1) + nh*tt(j, nx) for j in range(6)])
    all_rows = [u + [Z] for u in rr] + [rn]
    nz(rn[-1])
    beta = (dot(rn, [x*x*g for x, g in zip(xx, hh)])/nh - r[2](nx)) / nz(v(nx))
    # This fourth mark is an auxiliary unconstrained quartic calibration;
    # it is not the grade-seven weighted-dual condition on a completed suffix.
    r3 = fit(xx[1:], [dot(u, [x**3*g for x, g in zip(xx, hh)])/g
                      for u, g in zip(all_rows[1:], hh[1:])])
    for i, (u, x, g) in enumerate(zip(all_rows, xx, hh)):
        assert all(z.is_zero() for z in u[i + 1:])
        for j in range(6):
            assert 0 in dot(u, [z**j for z in xx]) - x**(j + 1)/(j + 1) - g*tt(j, x)
        for j in range(3):
            target = r[j](x) + (beta*v(x) if j == 2 else Z)
            assert 0 in dot(u, [z**j*a for z, a in zip(xx, hh)]) - g*target, (i,j)
        assert 0 in dot(u, [z**3*a for z, a in zip(xx, hh)]) - g*r3(x)
    print("Actual fifth-proper new self, scalar and marked controls:",
          rn[-1].str(11), alpha.str(11), beta.str(11))
    print("Six true chronological rows: 54 specified scalar/marked reads and six auxiliary ones.")
    return nx, nh, (xx, hh, all_rows, t, r, r3, pad, alpha, beta)


def build():
    y, B3, ell, F, p, pi, rt, fx, bw, om, T, bx = five.pairing()
    q, h = five.certify(pi)
    nx, nh, physical = fifth_geometry(q, h, pi, rt[-1])
    contacts, heights = [*q, nx], [*h, nh]
    P5 = X**5 + fit(contacts, [-T(x)*U(x)*x/nz(h) - x**5
                              for x, h in zip(contacts, heights)])
    p5_splits = [("-1.112e9", "-1.110e9"), (".093", ".095"), (".263", ".265"),
                 (".672", ".674"), (".948", ".950")]
    pp = isolate(P5, p5_splits, "1e-77")
    scene = sorted([*rt, *pp])
    gap = min(nz(b-a).lower() for a, b in zip(scene, scene[1:]))
    assert gap > B(".015")
    K = pi*P5 + kap*T

    class Eval:
        def __call__(self, x):
            return pi(x)*P5(x) + kap*T(x)

        def derivative(self):
            return K.derivative()

    late = isolate(Eval(), [(x.mid()-gap/8, x.mid()+gap/8) for x in scene], "1e-68")
    for x in late:
        for u in [*rt, *fx]:
            nz(x - u)
    for x, h in zip(contacts, heights):
        assert 0 in K(x) and sum(0 in x-u for u in late) == 1
        assert 0 in p(x)*U(x)/kap-h
    fw = [nz(g+kap/nz(om.derivative()(z)*K(z))) for z, g in zip(fx, bw)]
    lw = [nz(kap/nz(om(z)*K.derivative()(z))) for z in late]
    assert all(0 in dot([*fw, *lw], [a**j for a in [*fx, *late]])-O/(j+1)
               for j in range(14))
    H = (X-y)*K
    lx, weights = [Z, *late, y], [fw[0], *lw, fw[-1]]
    w = [Z]+[kap/nz(B3(x)*H.derivative()(x)) for x in lx[1:]]
    g = [Z]+[U(x)/nz(B3(x)*H.derivative()(x)) for x in lx[1:]]
    assert all(0 in z-a*p(x) for z, a, x in zip(w[:-1], weights[:-1], lx[:-1]))
    assert all(0 in dot(g, [B3(x)*x**j for x in lx]) for j in range(8))
    Zs = [B3*z for z in five.null_row(ell)]
    test = next(z for z in Zs if 0 not in z(y))
    v = [b*F(x) for x, b in zip(lx[:-1], weights[:-1])]
    v.append(-dot(v, [test(x) for x in lx[:-1]])/nz(test(y)))
    assert all(0 in dot(v, [z(x) for x in lx]) for z in Zs)
    print("Fifteen live scalar weights, fourteen scalar moments, paired target on known old band.")
    print("Ten distinct real repaired roots; minimum reference scaffold gap", gap.str(10))
    return physical, (lx, weights, g, w, v, K)


if __name__ == "__main__":
    build()
