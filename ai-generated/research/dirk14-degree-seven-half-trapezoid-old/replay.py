#!/usr/bin/env python3
"""Exact distinct-clock twelve-old DIRK14 donor bank; no late rows or weights."""
from functools import lru_cache
from math import prod
from sympy import Matrix, Poly, QQ, Rational as Q, cancel, expand, symbols
from sympy.polys.matrices import DomainMatrix

t = symbols("t")
Z, O = Q(0), Q(1)


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), Z)


def scalar(a, b):
    return [x * y for x, y in zip(a, b)]


def pmat(a):
    return DomainMatrix.from_Matrix(Matrix(a)).convert_to(QQ)


def rank(a):
    return pmat(a).rank() if a else 0


def act(rows, v):
    return [dot(row, v) for row in rows]


def columns(c, h, g, d=5):
    return [[x**j for x in c] for j in range(d + 1)] + [
        scalar(h, [x**j for x in c]) for j in range(3)
    ] + [g]


def col_values(x, h, g):
    return [x ** j for j in range(6)] + [h, x * h, x * x * h, g]


def target(x, h, g):
    return [
        x, x**2/2, x**3/3 + h, x**4/4 + 3*x*h/2,
        x**5/5 + 2*x*x*h - g/5, x**6/6 + 5*x**3*h/2 - x*g/2,
        x*h/2, x*x*h/3 + g/6, x**3*h/4 + x*g/4, x*g/2,
    ]


def univar(v):
    return Poly(sum((u * t**j for j, u in enumerate(v)), Z), t, domain=QQ)


def first_eight():
    rows, c, s = [[Z]], [Z], [Z]
    steps = [Q(2, 2*m + 1) for m in range(4)]
    lam = [prod(-b**2 / (a**2 - b**2) for b in steps if a != b) for a in steps]
    assert [dot(lam, [u**(2*j) for u in steps]) for j in range(4)] == [O, Z, Z, Z]
    w = [dot(lam, [a/2 for a in steps])]
    for m, step in enumerate(steps):
        start = len(c)
        for j in range(1, m + 1):
            rows.append([step/2] + [Z]*(start - 1) + [step]*(j - 1) + [step/2])
            c.append(j*step)
            s.append(step**2)
            w.append(step*lam[m])
    rows.append(w + [Z])
    c.append(O)
    s.append(Z)
    assert len(set(c)) == len(c) == 8
    h, g = [x*u/6 for x, u in zip(c, s)], [x*u*u/6 for x, u in zip(c, s)]
    correct = list(zip(*(target(x, a, q) for x, a, q in zip(c, h, g))))
    assert [act(rows, v) for v in columns(c,h,g)] == [list(v) for v in correct]
    assert all(h[1:7]) and all(g[1:7])
    assert rank(columns(c,h,g)) == 8
    return rows,c,h,g


def nine_and_copies():
    rows,c,h,g = first_eight()
    before = Matrix(list(zip(*columns(c,h,g))))
    bank = before.nullspace()
    assert len(bank) == 2
    p0,p1 = [univar(v[:6]) for v in bank]
    wronskian = p0*p1.integrate() - p1*p0.integrate()
    assert wronskian.as_expr() == expand(Q(4,6615)*t**4*(t-1)**4*(7*t*t-7*t+2))
    assert expand(7*t*t-7*t+2 - (7*(t-Q(1,2))**2 + Q(1,4))) == 0
    # This relation restricts the literal size-seven space, independently of taps.
    r = Q(8,35)-Q(12,7)*t+Q(24,7)*t*t-2*t**3
    pole = Q(22,35)
    assert r.subs(t,pole) == Q(384,42875)
    assert all((x-pole)*q == a*r.subs(t,x) for x,a,q in zip(c,h,g))
    assert all(a*a == x*q/6 for x,a,q in zip(c,h,g))
    ratio = r/(t-pole)
    th,tg = t*ratio/6, t*ratio*ratio/6
    E0,E1 = [dot(col_values(t,th,tg),k) for k in bank]
    R0,R1 = [dot(target(t,th,tg),k) for k in bank]
    f = t**2*prod((den*t-num)**2 for den,num in [
        (3,2),(5,2),(5,4),(7,2),(7,4),(7,6)
    ])
    assert cancel(E0*R1-E1*R0 + (15*t-14)*f/(13230*(35*t-22)**4)) == 0
    x = Q(14,15)
    assert x not in c and x != pole and x
    ha,ga = (cancel(z.subs(t,x)) for z in (th,tg))
    assert (ha,ga) == (Q(-56,10125), Q(448,2278125))
    assert ha and ga and expand(ha*ha-x*ga/6)==0
    tests = col_values(x,ha,ga)
    assert (dot(tests,bank[0]), dot(tests,bank[1])) == (Z, Q(-5168,759375))
    U = Matrix(target(x,ha,ga))
    P = before.col_join(Matrix([tests]))
    assert P.rank()==9
    tap = list(P.T.gauss_jordan_solve(U)[0])
    assert P.T*Matrix(tap)==U and tap[-1]==Q(-1,15)
    rows.append(tap); c.append(x); h.append(ha); g.append(ga)
    print("Exact live rank-five ninth at c=14/15; actual ten target reads, full feature row rank and live self.")
    # Each further quiet row uses the existing first nine plus its own self only.
    rem = P.nullspace()
    assert len(rem)==1
    high_pivot = univar(rem[0][:6])
    assert high_pivot.as_expr() == expand(t*(t-1)*(35*t**3-60*t**2+30*t-4)/105)
    for y in [Q(1,8),Q(1,3),Q(9,10)]:
        assert y not in c and high_pivot.eval(y)
        A=P.col_join(Matrix([col_values(y,Z,Z)]))
        rhs=Matrix(target(y,Z,Z))
        tap=list(A.T.inv()*rhs)
        assert A.T*Matrix(tap)==rhs
        row=tap[:-1]+[Z]*(len(c)-9)+tap[-1:]
        rows.append(row); c.append(y); h.append(Z); g.append(Z)
    pure=tuple(i for i,(a,q) in enumerate(zip(h,g))if not a and not q)
    assert pure==(0,7,9,10,11)
    assert len(set(c))==len(c)==len(rows)==12
    assert all(len(row)==i+1 for i,row in enumerate(rows))
    assert [act(rows, v) for v in columns(c,h,g)] == [
        list(v) for v in zip(*(target(x,a,q)for x,a,q in zip(c,h,g)))
    ]
    return locals()


@lru_cache(None)
def size(tree):
    return 1+sum(map(size,tree))


@lru_cache(None)
def den(tree):
    return size(tree)*prod(map(den,tree))


@lru_cache(None)
def trees(n):
    if n==1:
        return ((),)
    terms = [(j,v) for j in range(1,n) for v in trees(j)]

    @lru_cache(None)
    def forests(left,start):
        if not left:
            return ((),)
        return tuple((tree,)+forest for i,(k,tree) in enumerate(terms)
                     if start<=i and k<=left for forest in forests(left-k,i))

    return forests(n-1,0)


def census(c,h,g,rows,pure,max_size=8):
    @lru_cache(None)
    def phi(tree):
        if not tree:
            return [O]*len(c)
        inputs=[act(rows,phi(s))for s in tree]
        return [prod(v, start=O)for v in zip(*inputs)]
    cp=lambda j:[x**j for x in c]
    hs=lambda j:scalar(h,cp(j))
    gs=lambda j:scalar(g,cp(j))
    expected = {
        1:[], 2:[], 3:[], 4:[h], 5:[h,hs(1)],
        6:[h,hs(1),hs(2),g], 7:[h,hs(1),hs(2),hs(3),g,gs(1)],
    }
    all_dev=[]
    counts=[]
    dims=[]
    for n in range(1,max_size+1):
        for T in trees(n):
            U=phi(T)
            dist=[u-v/Q(den(T)//n) for u,v in zip(U,cp(n-1))]
            if n<=7:
                assert all(not dist[i]for i in pure)
            else:
                assert not dist[0] and not dist[7]   # each physical endpoint
            all_dev.append(dist)
        counts.append(len(all_dev))
        dims.append(rank(all_dev))
        if n<=7:
            C=expected[n]
            assert dims[-1] == rank(C) == rank(C+all_dev)
    return counts,dims


def verify():
    s=nine_and_copies()
    c,h,g,rows,pure=(s[k]for k in ("c","h","g","rows","pure"))
    counts,dims=census(c,h,g,rows,pure)
    assert counts==[1,2,4,8,17,37,85,200]
    assert dims[:7]==[0,0,0,1,2,4,5]
    cp=lambda j:[x**j for x in c]
    hp=lambda j:scalar(h,cp(j))
    gp=lambda j:scalar(g,cp(j))
    B=[hp(0),hp(1),hp(2),g]
    assert rank(columns(c,h,g,d=7))==12
    D=Matrix(list(zip(*columns(c,h,g,d=7)))).inv()[:8,:]
    for i in pure:
        assert list((Matrix([[c[i]**j for j in range(8)]])*D)[0,:])==[
            O if j==i else Z for j in range(12)
        ]
        assert all(not dot(rows[i],v)for v in B)
        assert all(dot(rows[i],cp(j))==c[i]**(j+1)/Q(j+1)for j in range(6))
    F7=B+[hp(3),gp(1)]
    assert [rank([scalar(v,cp(j))for v in F7 for j in range(k)])for k in (1,2,3)]==[5,6,7]
    rho6=[u-x**7/7 for u,x in zip(act(rows,cp(6)),c)]
    assert all(not rho6[i]for i in (0,7)) and all(rho6[i]for i in pure[2:])
    print("Twelve distinct physical clocks, exactly five literal pure copies, and live P7 + F6 decoder rank.")
    print("All 200 original rooted profiles through eight; F4,F5,F6,F7,F8 ranks", tuple(dims[3:]))
    print("True padded F7 ranks 5,6,7; both endpoint sixth prints zero, three other measured-copy prints live.")


if __name__ == "__main__":
    verify()
