"""Moving paired cofactor and degree-nine genuine next-row minors."""
import importlib.util
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location(
    "six", HERE.parent / "dirk14-boole-quadratic-alias-paired-six/replay.py")
six = importlib.util.module_from_spec(spec)
spec.loader.exec_module(six)

five = six.five
B, P, Mat, X, O, Z, U = six.B, six.P, six.Mat, six.X, six.O, six.Z, six.U
nz, isolate, fit, dot, row, dotp = six.nz, six.isolate, six.fit, six.dot, six.row, six.dotp


def gate(q, h):
    nodes, hs, t, r, rr = six.low(q, h)
    H, M = fit(nodes, hs), P.from_roots(nodes)
    e = nz(H[4])
    V, W = r[0] - dotp(H, t), -H.integral().integral()
    U0 = r[1] - dotp(X*H, t) - X*V
    A0, A1 = e*M.integral() - W, e*dotp(M, t) + U0
    A, C, D = -A1, e*M*V - A0 + H*A1, -e*M*H.integral() + H*A0
    return (nodes, hs, t, r, rr, e, U0, W), (A, C, D)


def sixth(q, h, E, p, stage_gate):
    (nodes, hs, t, r, rr, e, U0, W), (A, C, D) = stage_gate
    a, b, c = A(E), C(E), D(E)
    dis = b*b - 4*a*c
    assert dis > 0
    g = nz((-b-dis.sqrt())/nz(2*a))
    assert 0 in a*g*g + b*g + c
    for x in nodes:
        nz(E-x)
    p1 = fit(q, [p(x)/nz(v) for x, v in zip(q, h)])
    pivot = nz(p(E)-g*p1(E))
    alpha = (g*U0(E)-W(E))/nz(e*pivot)
    tnew = [*t[:5], t[5]-alpha*p1]
    xx, hh = [*nodes, E], [*hs, g]
    rnew = row(xx, [E**(j+1)/(j+1)+g*tnew[j](E)+(alpha*p(E) if j==5 else Z)
                    for j in range(6)])
    rr = [v+[Z] for v in rr]+[rnew]
    nz(rnew[-1])
    beta = (dot(rnew, [x*x*v for x, v in zip(xx, hh)])-g*r[2](E))/pivot
    mr = [*r[:2], r[2]-beta*p1]
    for i, (x, h, rs) in enumerate(zip(xx, hh, rr)):
        assert all(z.is_zero() for z in rs[i+1:])
        for j in range(6):
            assert 0 in dot(rs, [z**j for z in xx])-x**(j+1)/(j+1)-h*tnew[j](x) \
                        -(alpha*p(x) if j==5 else Z)
        for j in range(3):
            assert 0 in dot(rs, [z**j*v for z, v in zip(xx, hh)])-h*mr[j](x) \
                        -(beta*p(x) if j==2 else Z)
    return g, dis, pivot, (xx, hh, rr, tnew, mr, alpha, beta)


def next_minors(head, p, num, den):
    xx, hh, _, tt, rr, al, be = head
    m = P.from_roots(xx)
    eq, rd = [], []
    for j in range(3):
        hq = fit(xx, [x**j*h for x, h in zip(xx, hh)])
        e = X**j*num-den*hq
        a = num*(rr[j]-dotp(hq,tt))-den*hq.integral() \
            +den*p*((be if j==2 else Z)-al*hq[5])
        ef, re = divmod(e,m)
        af, ra = divmod(a,m)
        assert all(0 in c for c in re.coeffs()+ra.coeffs())
        assert ef.degree() <= 4 and af.degree() <= 5
        eq.append(ef)
        rd.append(af)
    mm = [eq[0]*rd[j]-eq[j]*rd[0] for j in (1,2)]
    assert all(m.degree() <= 9 for m in mm)
    return mm, eq, rd


SPLITS = [
    ("-1.13e9", "-1.09e9"), (".066", ".068"), (".093", ".095"),
    (".213", ".216"), (".263", ".266"), (".516", ".519"),
    (".672", ".675"), (".785", ".788"), (".932", ".936"), (".947", ".951"),
]


def attach(geom, head, num, den, q0, hhull, t):
    y, B3, ell, F, p, pi, rt, fx, bw, om, T = geom
    xx, hs = head[:2]
    Q = q0+t*hhull
    assert any(0 not in z for z in (Q%U).coeffs())
    K = Q*T-pi*den

    class Eval:
        def __call__(self, x):
            return Q(x)*T(x)-pi(x)*den(x)

        def derivative(self):
            return K.derivative()

    assert K.degree() == 10 and 0 in K[10]-1
    nodes = isolate(Eval(), SPLITS, "1e-68")
    for x in nodes:
        for y0 in [*rt, *fx]:
            nz(x-y0)
        nz(Q(x))
    for z in [*rt, *fx]:
        nz(Q(z))
        nz(K(z))
    for x, h in zip(xx[1:], hs[1:]):
        assert 0 in K(x) and sum(0 in x-z for z in nodes) == 1
        assert 0 in p(x)*U(x)/nz(Q(x))-h
        assert 0 in num(x)/nz(den(x))-h
    v0 = [nz(g+Q(z)/nz(om.derivative()(z)*K(z))) for z,g in zip(fx,bw)]
    v1 = [nz(Q(x)/nz(om(x)*K.derivative()(x))) for x in nodes]
    assert all(0 in dot([*v0,*v1],[x**j for x in [*fx,*nodes]])-O/(j+1)
               for j in range(14))
    proper = (X-y)*K
    xs, bs = [Z,*nodes,y], [v0[0],*v1,v0[-1]]
    gp = [Z]+[U(x)/nz(B3(x)*proper.derivative()(x)) for x in xs[1:]]
    wp = [Z]+[Q(x)/nz(B3(x)*proper.derivative()(x)) for x in xs[1:]]
    assert all(0 in w-b*p(x) for w,b,x in zip(wp[:-1],bs[:-1],xs[:-1]))
    assert all(0 in dot(gp,[B3(x)*x**j for x in xs]) for j in range(8))
    assert all(0 in dot(wp,[B3(x)*x**j for x in xs]) for j in range(5))
    Zs = [B3*z for z in five.null_row(ell)]
    test = next(z for z in Zs if 0 not in z(y))
    v = [b*F(x) for x,b in zip(xs[:-1],bs[:-1])]
    v.append(-dot(v,[test(x) for x in xs[:-1]])/nz(test(y)))
    assert all(0 in dot(v,[z(x) for x in xs]) for z in Zs)
    return nodes, Q, K


def build():
    *geom, _ = five.pairing()
    y,B3,ell,F,p,pi,rt,fx,bw,om,T = geom
    q, h = five.certify(pi)
    E = B(".9333")
    g, dis, pivot, head = sixth(q,h,E,p,gate(q,h))
    xx, hh = head[0][1:], head[1][1:]
    num = X*U*T
    den = -X**5+fit(xx,[num(x)/h+x**5 for x,h in zip(xx,hh)])
    q0 = fit(xx,[p(x)*U(x)/h for x,h in zip(xx,hh)])
    m5 = P.from_roots(xx)
    polars, eqs, reads = next_minors(head,p,num,den)
    print("Moved true sixth to exact .9333; height, discriminant and weighted pivot:",
          g.str(14),dis.str(14),pivot.str(14))
    print("Reduced actual seventh minors have degrees",[f.degree() for f in polars])
    last = None
    for eta in (Z,B(".001")):
        nodes,Q,K = attach(geom,head,num,den,q0,m5,eta)
        pending = [x for x in nodes if all(0 not in x-z for z in xx)]
        assert len(pending) == 5
        assert all(0 not in f(x) for x in pending for f in polars)
        if last is not None:
            # A strictly different scalar support, not just a different decoding.
            assert all(0 not in x-y for x,y in zip(pending,last))
        last = pending
        print("eta",eta.str(3)+": 15 live weights, scalar/paired and 54 physical reads;"
              " both reduced minors reject each of the 5 fixed unused clocks.")
    return geom, q, h, head, num, den, polars


if __name__ == "__main__":
    build()
