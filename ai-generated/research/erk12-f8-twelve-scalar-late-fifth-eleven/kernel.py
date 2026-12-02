"""Exact chronological polynomial and physical moment map for a released fifth."""
from itertools import combinations
from math import prod


def dot(v, w, zero):
    return sum((x*y for x, y in zip(v, w)), zero)


def ev(p, x, zero):
    a = zero
    for b in reversed(p):
        a = a*x+b
    return a


def add(p, q, zero):
    return [(p[i] if i < len(p) else zero)+(q[i] if i < len(q) else zero)
            for i in range(max(len(p), len(q)))]


def scale(p, a):
    return [a*x for x in p]


def mul(p, q, zero):
    a = [zero]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            a[i+j] += x*y
    return a


def nodal(z, Q):
    return prod_factors([[-v, Q(1)] for v in z], Q)


def prod_factors(z, Q):
    a = [Q(1)]
    for f in z:
        a = mul(a, f, Q(0))
    return a


def interp(x, y, Q):
    a = [Q(0)]*len(x)
    for i, (u, v) in enumerate(zip(x, y)):
        p = nodal(x[:i]+x[i+1:], Q)
        a = add(a, scale(p, v/ev(p, u, Q(0))), Q(0))
    return a


def quo(p, d, Q, audit=lambda x: None):
    a = list(p)
    n = len(d)-1
    r = [Q(0)]*(len(p)-n)
    for j in range(len(a)-1, n-1, -1):
        x = r[j-n] = a[j]/d[n]
        for k in range(n):
            a[j-n+k] -= x*d[k]
    for x in a[:n]:
        audit(x)
    return r


def solve(A, rhs):
    A = [list(a)+[b] for a, b in zip(A, rhs)]
    n = len(A)
    assert all(len(a) == n+1 for a in A)
    for j in range(n):
        i = max(range(j, n), key=lambda i: abs_bound(A[i][j]))
        A[j], A[i] = A[i], A[j]
        d = A[j][j]
        A[j] = [a/d for a in A[j]]
        for i in range(j+1, n):
            a = A[i][j]
            A[i] = [x-a*y for x, y in zip(A[i], A[j])]
    out = A[-1][-1:]
    for i in range(n-2, -1, -1):
        out = [A[i][-1]-sum(a*b for a, b in zip(A[i][i+1:-1], out))]+out
    return out


def abs_bound(x):
    # The choice is purely a row permutation; every divided pivot is verified.
    x = getattr(x, 'value', x)
    return float(abs(x))


def V(y, co, Q, late=False):
    R = [Q(1)/h for h in co]
    rows = [[x**j for x in y] for j in (1, 2, 3)]
    rows += [[r*x**j for x, r in zip(y, R)] for j in (0, 1, 2)]
    if late:
        rows += [[x**4 for x in y], [r*x**3 for x, r in zip(y, R)]]
    return rows


def target(P, x, c, Q):
    res = [ev(p, x, Q(0))/c for p in P]
    for j in range(3):
        res[j] += x**(j+2)/(j+2)
    if len(P) == 8:
        res[6] += x**5/5
    return res


def original(stage, A, P, y, c, Q, audit):
    for a, b in zip(A, target(P, y, c, Q)):
        audit(dot(stage, a, Q(0))-b)


def alias(A, n, j, P, Q, audit):
    # The first n feature rows are a separately guarded square donor basis.
    # The actual input row j, less the same combination of the basis rows,
    # vanishes on all prior donors.  I - R*J is its exact target.
    row = A[j]
    C = solve(list(zip(*A[:n])), row)
    for u, v in zip(zip(*A[:n]), row):
        audit(dot(u, C, Q(0))-v)
    c = [-x for x in C]+[Q(0)]*(len(A)-n)
    c[j] = Q(1)
    I = [Q(0), Q(0), c[0]/2, c[1]/3, c[2]/4]
    J = [Q(0)]*max(map(len, P))
    for a, b in zip(P, c):
        J = add(J, scale(a, -b), Q(0))
    return I, J


def early(params, Q, audit=lambda x: None, live=lambda x: None):
    """All genuinely paid words through four are mathematical identities here."""
    s, u, t, hs, hu, ht, k, w = params
    zero, one = Q(0), Q(1)
    Y = [one, s, u, t]
    H = [-Q(1,2), hs, hu, ht]
    D = [(k-one)/2, -k/2]
    R0 = [ev(D, y, zero)/h for y, h in zip(Y,H)]  # actual gammas
    for x in H+R0:
        live(x)
    G = [[], [s*s/2+hs]]
    slope = -G[1][0]/(2*hs*(s-one))
    F = [-slope, slope]
    vv = V(Y, R0, Q)
    G += [solve([Y[:2], H[:2]], [u*u/2+hu, hu*ev(F,u,zero)])]
    E = interp(Y[:3], [(dot(g,vv[1],zero)-y**3/3)*c
                       for y,c,g in zip(Y[:3],R0,G)], Q)
    live(ev(E, one-one/k, zero))
    G += [solve([Y[:3], vv[1][:3], H[:3]], [t*t/2+ht,
                 t**3/3+ev(E,t,zero)/R0[3], ht*ev(F,t,zero)])]
    P = [D, E, interp(Y, [(dot(g,vv[2],zero)-y**4/4)*c
                          for y,c,g in zip(Y,R0,G)], Q)]
    P += [interp(Y, [dot(g, vv[j], zero)*c for c,g in zip(R0,G)], Q)
          for j in (3,4,5)]
    for g,y,c in zip(G,Y,R0):
        original(g,vv,P,y,c,Q,audit)
    # The gauge tying Ld to DR*F is genuinely the original stage identity.
    h0=add(add(scale(P[3],D[0]),scale(P[4],D[1]),zero),
           scale(mul(D,F,zero),-one),zero)
    for q in h0:
        audit(q)
    I, J = alias(vv,4,4,P,Q,audit)
    I2,J2 = alias(vv,4,5,P,Q,audit)
    cross = add(mul(I,J2,zero),scale(mul(I2,J,zero),-one),zero)
    # Each nominal primitive is divisible by Y^2. Every previous
    # row pays the true alias, so each of the four clock factors divides.
    q = quo(cross, [zero,zero]+nodal(Y,Q),Q,audit)
    assert len(q) == 2
    v = -q[0]/q[1]
    c = ev(J,v,zero)/ev(I,v,zero)
    live(c)
    G += [solve(vv[:4], target(P,v,c,Q)[:4])]
    original(G[-1],vv,P,v,c,Q,audit)
    Y += [v]
    R0 += [c]
    vv = V(Y,R0,Q)
    I,J = alias(vv,5,5,P,Q,audit)
    c = ev(J,w,zero)/ev(I,w,zero)
    live(c)
    G += [solve(vv[:5], target(P,w,c,Q)[:5])]
    original(G[-1],vv,P,w,c,Q,audit)
    Y += [w]
    R0 += [c]
    assert len(Y) == 6
    for i,j in combinations([zero]+Y, 2):
        live(i-j)
    vv = V(Y,R0,Q,True)
    P += [interp(Y[1:], [c*(dot(g,vv[6],zero)-y**5/5)
                         for y,c,g in zip(Y[1:],R0[1:],G[1:])],Q),
          interp(Y[1:], [c*dot(g,vv[7],zero) for c,g in zip(R0[1:],G[1:])],Q)]
    for g,y,c in zip(G[1:],Y[1:],R0[1:]):
        original(g,vv,P,y,c,Q,audit)
    live(ev(P[6],one,zero)+one/5)
    return Y,R0,G,P


def metric(i,Q):
    # Integral T(T-1)T^i on [0,1].
    return Q(-1,(i+2)*(i+3))


def integK(poly,Q):
    return sum((a*metric(i,Q) for i,a in enumerate(poly)),Q(0))


def equations(vars, params, Q, audit=lambda x: None, live=lambda x: None):
    """Seven original equations: two x reads, 3 moments, y node and y last read."""
    x,cx,a,t1 = vars
    Y,C,G,P = early(params,Q,audit,live)
    zero = Q(0)
    V0 = V(Y,C,Q,True)
    rhs = target(P,x,cx,Q)
    gx = solve(V0[:6],rhs[:6])
    ex = [dot(gx,V0[j],zero)-rhs[j] for j in (6,7)]
    Y += [x]
    C += [cx]
    G += [gx]
    T = [a*y for y in Y]
    M = [C[i]/prod(y-u for j,u in enumerate(Y) if i!=j) for i,y in enumerate(Y)]
    mu = [a**j*sum((m*y**j for m,y in zip(M,Y)),zero) for j in range(7)]
    den = mu[0]
    mu = [m/den for m in mu]
    W = solve([[metric(i+j,Q) for i in range(4)] for j in range(4)],mu[:4])
    for j,m in enumerate(mu[:4]):
        audit(sum((wi*metric(i+j,Q) for i,wi in enumerate(W)),zero)-m)
    eW = [sum((wi*metric(i+j,Q) for i,wi in enumerate(W)),zero)-mu[j]
          for j in (4,5,6)]
    dW = quo(W,[-t1,Q(1)],Q)
    a_card = a**6/den
    y_card = integK(mul(nodal(T,Q),dW,zero),Q)
    cy = y_card/a_card
    y = t1/a
    rhs = target(P,y,cy,Q)
    V1 = V(Y,C,Q,True)
    gy = solve(V1[:7],rhs[:7])
    ey = dot(gy,V1[7],zero)-rhs[7]
    if live:
        for t in [a,cx,cy,W[-1],den]:
            live(t)
        for i,j in combinations([Q(0),Q(1)]+T+[t1],2):
            live(i-j)
    return ex+eW+[ev(W,t1,zero),ey], dict(Y=Y,C=C,G=G,P=P,W=W,t1=t1,a=a,
                                         T=T,gy=gy,cy=cy,y=y,den=den)
