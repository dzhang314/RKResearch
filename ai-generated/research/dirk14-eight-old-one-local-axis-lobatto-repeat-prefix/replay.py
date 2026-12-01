"""Exact six original rows in Q(sqrt(5)), then independent signed P13 attachment."""
from math import prod

from flint import arb as Ball, arb_poly as AP, ctx, fmpq as Q, fmpq_mat as QM, fmpq_poly as QP
from sympy import QQ, sqrt
from sympy.polys.rings import ring

K = QQ.algebraic_field(sqrt(5))
Z, O = K.zero, K.one
P, t = ring("t", K)
d = K.from_sympy(sqrt(5))
left, right = (O-d/5)/2, (O+d/5)/2
ctx.prec = 600


def value(p, y):
    return sum((q*(y**i if i else O) for (i,), q in p.items()), Z)


def jp(p, y):
    return sum((q*y**(i+1)/(i+1) for (i,), q in p.items()), Z)


def dot(a, b):
    return sum((x*y for x, y in zip(a, b)), Z)


def card(xs, x):
    return prod((t-u)/(x-u) for u in xs if u != x)


def ip(xs, ys):
    return sum((card(xs, x)*s for x, s in zip(xs, ys)), P.zero)


def literal():
    y = O/2
    u, x = y*left, y*right
    su = u**3/(36*(u-1))
    sx = x**3*(2*u-x)/(36*(u-1)*(2*x-u))
    sy, sy2 = -5*(su+sx), O
    assert sx*(x-y) == -su*(u-y)
    assert all([su, sx, sy, sy2, sy-sy2])
    C = t*(t-u)*(t-x)*(t-y)
    L = ip([Z,u,x,y], [Z,su,sx,sy])
    assert not any(jp(p,y) for p in [C,t*C,L,t*L])
    xs, ss = [Z,O,u,x,y], [Z,O/12,su,sx,sy]
    H, rows = [Z,O/6,Z,Z,Z], [[Z], [O/2,O/2]]
    T = [P.zero,P.zero,P.zero,P(3*(u-2)*(u-1))]

    def act(p, v, s):
        return jp(p,v)+s*sum((a*value(T[j],v) for (j,),a in p.items()),Z)

    for i in [2,3]:
        rows.append([act(card(xs[:i+1],a),xs[i],ss[i]) for a in xs[:i+1]])
    dd = lambda i,j: dot(rows[i], [a**j for a in xs[:i+1]])-xs[i]**(j+1)/(j+1)
    T.append(ip([u,x], [dd(i,4)/ss[i] for i in [2,3]]))
    rows.append([act(card(xs,a),y,sy) for a in xs])
    T.append(ip([u,x,y], [dd(i,5)/ss[i] for i in [2,3,4]]))
    R = []
    for j, m in [(0,2),(1,3)]:
        mark = [(a**j if j else O)*s for a,s in zip(xs,ss)]
        R.append(ip(xs[2:2+m], [dot(rows[i],mark)/ss[i] for i in range(2,2+m)]))
    rows.append([act(card(xs,a),y,sy2) for a in xs]+[Z])
    xs.append(y)
    ss.append(sy2)
    H.append(Z)
    assert rows[-1][1] == 6*sy2 and rows[-2][1] == 6*sy
    assert rows[-1][1] != rows[-2][1] and not rows[-1][-1]
    for i,row in enumerate(rows):
        assert len(row)==i+1
        for j in range(3):
            actual=dot(row,[a**j if j else O for a in xs])-xs[i]**(j+1)/(j+1)
            assert actual==(H[i] if j==2 else Z)
        assert dot(row,H)==ss[i]
        if i==1:
            continue  # the one local axis has no higher off-read restriction
        for j in [3,4,5]:
            assert dd(i,j)==ss[i]*value(T[j],xs[i])
        for j in [0,1]:
            assert dot(row,[(a**j if j else O)*s for a,s in zip(xs,ss)])==ss[i]*value(R[j],xs[i])
    print("Six actual causal reverse rows, true local D2 and S, six scalar and two off marks; unequal same-clock heights.")
    return xs,ss


def exterior(a):
    u=K.to_sympy(a).expand()
    e=u.coeff(sqrt(5))
    return Ball(Q(str(u-e*sqrt(5))))+Ball(Q(str(e)))*Ball(5).sqrt()


def integral(p):
    return sum(q/(i+1) for i,q in enumerate(p.coeffs()))


def nz(x):
    assert x>0 or x<0
    return x


def contains(x):
    assert x.is_finite() and x.contains(0)


def isolate(p, a, b):
    sign=lambda a: (p(Ball(a))>0)-(p(Ball(a))<0)
    v=sign(a)
    assert v*sign(b)==-1
    for _ in range(400):
        m=(a+b)/2
        w=sign(m)
        if not w:
            m=(a+2*b)/3
            w=sign(m)
        assert w
        if w==v:
            a=m
        else:
            b=m
    return Ball((a+b)/2,(b-a)/2)


def scalar(xs,ss):
    rho, eta = Q(1,1000), Q(1,10**30)
    a,b,y=rho,4*rho,rho/2
    u,v=[Ball(rho)*exterior(k) for k in xs[2:4]]
    up,vp=[K.from_sympy(QQ.to_sympy(QQ(1,1000)))*k for k in xs[2:4]]
    ek=K.from_sympy(QQ.to_sympy(QQ(1,10**30)))
    ku,kv=ek*up/ss[2],ek*vp/ss[3]
    assert ku==-kv
    nu0=exterior((ku-kv)/(vp-up))
    x=QP([0,1])
    W=x*(1-x)*(x-a)*(x-b)*(x-y)
    m=[integral(W*x**j) for j in range(10)]
    G=[[m[i+j] for j in range(5)] for i in range(5)]
    assert all(QM([s[:k] for s in G[:k]]).det()>0 for k in range(1,6))
    shape=[Q(1),y/2]
    for j in range(2):
        shape.append(y*shape[j+1]-y*y*shape[j]/5)
    shape.append(Q(0))
    c=QM(G).solve(QM([[-m[5+j],shape[j]] for j in range(5)]))
    P0=QP([c[j,0] for j in range(5)]+[Q(1)])
    P1=QP([c[j,1] for j in range(5)])
    assert all(integral(W*P0*x**j)==0 and integral(W*P1*x**j)==shape[j] for j in range(5))
    C=x*x-y*x+y*y/5
    assert all(integral(W*P1*C*x**j)==0 for j in [0,1])
    p=AP([Ball(P0[j])+nu0*Ball(P1[j]) for j in range(6)])
    boxes=[(21,22),(41,42),(62,63),(80,82),(93,95)]
    fill=[isolate(p,Q(l,100),Q(h,100)) for l,h in boxes]
    sites=[Ball(1),Ball(0),Ball(a),Ball(b),u,v,Ball(y),*fill]
    assert len(sites)==12
    for i,z in enumerate(sites):
        for w in sites[:i]:
            nz(z-w)
    k,mass=[],[]
    for i,z in enumerate(sites):
        hull=AP.from_roots(sites[:i]+sites[i+1:])
        k.append(nz(integral(hull)))
        mass.append(nz(k[-1]/nz(hull(z))))
    contains(k[4]-exterior(ku))
    contains(k[5]-exterior(kv))
    for j in range(14):
        contains(sum(m*prod([z]*j) for z,m in zip(sites,mass))-Ball(1)/(j+1))
    pool=Ball(eta*y)/k[6]
    s1,s2=map(exterior,ss[4:])
    frac=(pool-s1)/nz(s2-s1)
    u0,u1=nz(mass[6]*(1-frac)),nz(mass[6]*frac)
    old=[mass[0],mass[2]/2,mass[3]/2]
    late=[mass[1],mass[2]/2,mass[4],mass[5],u0,u1,mass[3]/2,*mass[7:]]
    lx=[Ball(0),Ball(a),u,v,Ball(y),Ball(y),Ball(b),*fill]
    lh=[exterior(s) for s in ss]+[Ball(0)]+[Ball(eta)*z/d for z,d in zip(fill,k[7:])]
    assert len(late)==len(lx)==len(lh)==12
    for r in old+late:
        nz(r)
    B=AP.from_roots([Ball(1),Ball(a),Ball(b)])
    for j in range(8):
        m=sum(w*h*B(z)*prod([z]*j)*Ball(rho**4) for w,h,z in zip(late,lh,lx))
        if j<7:
            contains(m)
        else:
            contains(m-Ball(eta*rho**4))
            nz(m)
    nz(-(B*B).derivative()(fill[-1]))
    r=(1-b)/(1-a)
    assert r*(r-1)*(r+1)*(3*r-2)*(16*r-5)*(5*r*r-5*r+1)*(32*r*r-32*r+7)
    print("Independent exact signed P13 scalar rule, all 15 split weights live, and the true seven BP6 moments for S.")


if __name__=="__main__":
    scalar(*literal())
