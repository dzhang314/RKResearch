"""Exact delayed-pair identity and every literal low read through row seven."""
from math import prod
from types import SimpleNamespace

from sympy import (
    CRootOf, Poly, QQ, Rational as Q, cancel, fraction, interpolate,
    resultant, symbols,
)
from sympy.polys.rings import ring


def symbolic():
    x, v, e = symbols("x v e")
    J = lambda p: Poly(p, x).integrate().as_expr()
    ev = lambda p, t: p.subs(x, t)
    r, u, z = Q(1, 2), Q(1, 5), Q(7, 11)
    hr, hu = Q(-1, 144), Q(4, 1125)
    # Check the third-delay ingress height formula rather than a decimal sample.
    hz = -r**3*u**3*(r+u)**2*(2*r-u)*(5*r*r-14*r*u+5*u*u)/(
        36*(r-1)*(r*r-4*r*u+u*u)**4)
    hs = (hr, hu, hz)
    ts = (r, u, z)
    p0 = interpolate([(0, 0), *zip(ts, hs)], x)
    M = x*(x-r)*(x-u)*(x-z)
    K = (x-v)*M
    p = p0+e*M
    V = interpolate([(t, ev(J(p), t)/h) for t, h in zip(ts[:2], hs[:2])], x)
    assert cancel(ev(J(p)-p*V, z)) == 0
    h = ev(p, v)
    eq = cancel(ev(J(p)-p*V, v)/ev(M, v))
    wa = interpolate([(t, ev(J(x*p), t)/h) for t, h in zip(ts, hs)], x)
    wp = cancel((ev(J(x*p), v)-h*ev(wa, v))/ev(M/x, v))
    # h*A(1), where A=xV-W.  This keeps the elimination polynomial.
    AA = cancel(h*(ev(V, 1)-ev(wa, 1))-wp*ev(M, 1))
    a0 = Poly(J(p)-p*V, x).nth(5)
    BB = h*ev(J(x*p)-J(p), 1)+ev(p, 1)*AA
    sq = cancel(a0*AA*ev(K, 1)+BB*ev(V, 1))
    en, sn = (fraction(f)[0] for f in (eq, sq))
    Omega = 5320*v**4-21975*v**3+30852*v**2-18025*v+3780
    assert cancel(resultant(en, sn, e)
        + Q(931, 93702400000000000)*v**4*(v-1)**2*(198*v-119)*Omega) == 0
    eps = -95*(8288*v**3-29041*v**2+23345*v-5292)/(
        3*(532400*v**4-1810464*v**3+1880931*v**2-759563*v+100548))
    f = Poly(Omega, v, domain=QQ)
    assert f.is_irreducible
    for src in (eq, sq):
        num, den = fraction(cancel(src.subs(e, eps)))
        assert not Poly(num, v, domain=QQ).rem(f)
        assert Poly(den, v, domain=QQ).gcd(f).degree() == 0
    # Joint implicit derivative of the actual two equations, not of only a resultant.
    det = eq.diff(v)*sq.diff(e)-eq.diff(e)*sq.diff(v)
    num, den = fraction(cancel(det.subs(e, eps)))
    assert Poly(num, v, domain=QQ).gcd(f).degree() == 0
    assert Poly(den, v, domain=QQ).gcd(f).degree() == 0
    assert f.count_roots(Q("0.938"), Q("0.939")) == 1
    assert f.eval(Q("0.938"))*f.eval(Q("0.939")) < 0
    return v, f, eps, ts, hs


def linsolve(M, rhs):
    n = len(rhs)
    C = [list(row)+[t] for row, t in zip(M, rhs)]
    for k in range(n):
        i = next(i for i in range(k, n) if C[i][k])
        C[k], C[i] = C[i], C[k]
        A = C[k][k]
        C[k] = [t/A for t in C[k]]
        for i in range(n):
            if i != k:
                A = C[i][k]
                C[i] = [w-A*t for w,t in zip(C[i], C[k])]
    return [row[-1] for row in C]


def exact():
    vv, pol, star, td, hd = symbolic()
    v0 = CRootOf(pol.as_expr(), 0)
    assert Q("0.938") < v0 < Q("0.939")
    K = QQ.algebraic_field(v0)
    q = lambda v: K.from_sympy(Q(v))
    o, i, v = K.zero, K.one, K.from_sympy(v0)
    xring, x = ring("x", K)
    J = lambda p: xring.from_dict({(k+1,): val/(k+1) for (k,), val in p.items()})
    ev = lambda p, t: sum((val*t**k for (k,), val in p.items()), o)
    mul = lambda ts: prod((x-t for t in ts), start=xring.one)
    c = lambda p,j: p.get((j,),o)
    dot = lambda a,b: sum((g*h for g,h in zip(a,b)),o)
    fit = lambda a,b: xring.from_dense(linsolve(
        [[t**j for j in range(len(a)-1,-1,-1)] for t in a], b))
    n,d = fraction(star)
    val = lambda p: ev(xring.from_dense([q(k) for k in Poly(p, vv).all_coeffs()]), v)
    eps = val(n)/val(d)
    r,u,z = map(q,td)
    hr,hu,hz = map(q,hd)
    aa, hh = [r,u,z,v],[hr,hu,hz]
    P0 = fit([o,*aa[:3]], [o,*hh])
    N = x*mul(aa[:3])
    p = P0+eps*N
    h = ev(p,v)
    hh.append(h)
    M = N*(x-v)
    V = fit(aa[:2], [ev(J(p),t)/s for t,s in zip(aa[:2],hh[:2])])
    W = fit(aa, [ev(J(x*p),t)/s for t,s in zip(aa,hh)])
    a0, rem = divmod(J(p)-p*V,M)
    b1, rem1 = divmod(J(x*p)-p*W,M)
    assert not rem and not rem1 and a0.degree() == 0
    A = x*V-W; B = b1-x*a0
    assert ev(a0*A+B*V,i)==o
    kappa0 = -ev(B,i)/ev(A,i)
    pooled = ev(p+kappa0*M,i)
    assert len(set([o,i,*aa])) == 6
    assert all(hh) and pooled and a0 and ev(M,i) and kappa0

    Y = [o,i,*aa,i]
    H = [o,o,*hh,2*pooled]
    G = [o,q(Q(1,6)),o,o,o,o,q(Q(-1,6))]
    la = 3*(r-i)*(r-2)
    powers = lambda a,j: [t**j for t in a]
    feat = [powers(Y,j) for j in range(6)]+[G,H,[t*h for t,h in zip(Y,H)]]
    rows = [[o],[i/2,i/2]]
    for j in (2,3,4,5):
        y,h = Y[j], H[j]
        f = feat[:j+1] if j < 5 else feat[:5]+[G]
        tar = [y,y*y/2,y**3/3,y**4/4+la*h,
               y**5/5+(ev(P,y)*h if j>=4 else o),h]
        rows.append(linsolve([t[:j+1] for t in f],tar[:j+1]))
        if j == 3:
            P = fit(aa[:2],[(dot(rows[k],feat[4])-Y[k]**5/5)/H[k] for k in (2,3)])
    Q0 = fit(aa[:2],[dot(rows[k],H)/H[k] for k in (2,3)])
    C = fit(aa,[(dot(rows[k],feat[5])-Y[k]**6/6)/H[k] for k in (2,3,4,5)])
    R = fit(aa,[dot(rows[k],feat[8])/H[k] for k in (2,3,4,5)])
    assert c(C,3) and la
    T = lambda p: xring.ground_new(la*c(p,3))+P*c(p,4)+C*c(p,5)

    def target(y,g,h):
        return [y, y*y/2, y**3/3+g, y**4/4+q(Q(3,2))*g+la*h,
                y**5/5+q(Q(9,5))*g+ev(P,y)*h, y**6/6+2*g+ev(C,y)*h,
                g/2+h, ev(Q0,y)*h, ev(R,y)*h]

    rows += [linsolve(feat[:7],target(i,G[-1],H[-1])[:7])]
    assert [len(w) for w in rows] == list(range(1,8))
    assert all([dot(row,f) for f in feat]==target(y,g,h)
               for row,y,g,h in zip(rows,Y,G,H))
    el = 3*H[-1]
    nodes = [i,*aa]
    ph = [pooled,*hh]
    p0 = fit([o,*nodes],[o,*ph]); N = x*mul(nodes)
    p1 = x*p0-c(p0,5)*N
    assert p0.degree()==5 and p1.degree()<=5
    V0 = Q0+el-T(p0)
    V1 = R+el-T(p1)
    return SimpleNamespace(K=K,v=v,vv=vv,pol=pol,q=q, la=la,P=P,Q0=Q0,C=C,R=R,
           Y=Y,G=G,H=H,feat=feat,rows=rows,nodes=nodes,ph=ph,N=N,
           p0=p0,p1=p1,V0=V0,V1=V1,J=J,ev=ev,target=target)


if __name__ == "__main__":
    exact()
    print("direct quartic residuals and joint derivative checked exactly")
    print("63 literal low reads in chronology 0,1,1/2,1/5,7/11,v,1")
