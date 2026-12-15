#!/usr/bin/env python3
"""Balanced rank-drop line of the dependent both-missing-last chart."""
from math import factorial
from pathlib import Path
from runpy import run_path

assert __debug__
base = Path(__file__).resolve().parent
provider = run_path(str(base / "sdirk16-weak-mean-dependent-early-one.py"))
Ball, dot, one, zero, det, prod, hull, R, M, mul, mark, divide, separated,     omitted, root2, check_frame = [provider[key] for key in (
        "Ball", "dot", "one", "zero", "det", "prod", "hull", "R", "M", "mul",
        "mark", "divide", "separated", "omitted", "r2", "check_frame")]
head = provider["head"]


def coefficients(fn, n):
    """Interpolate an analytically degree-at-most-n polynomial."""
    out = [zero]*(n+1)
    nodes = [one*j for j in range(n+1)]
    for i, x in enumerate(nodes):
        rest = omitted(nodes, i)
        scale = fn(x)/prod(x-y for y in rest)
        out = [a+scale*b for a, b in zip(out, hull(rest))]
    return out


def bisect(row):
    left, right = [row[0]], [row[-1]]
    while len(row)>1:
        row = [Ball((a.lo+b.lo)//2, (a.hi+b.hi+1)//2)
               for a, b in zip(row, row[1:])]
        left.append(row[0])
        right.append(row[-1])
    return left, right[::-1]


def cover_real_roots(co, depth=55):
    """Bernstein subdivision on the two charts y=+/-t/(1-t)."""
    n = len(co)-1
    separated(co[-1])
    for sign in (1, -1):
        bernstein = [a*(sign**j*factorial(j)*factorial(n-j))
                     for j, a in enumerate(co)]
        stack = [(bernstein, 0, 0)]
        while stack:
            row, k, d = stack.pop()
            if all(a.lo>0 for a in row) or all(a.hi<0 for a in row):
                continue
            if d==depth:
                assert k+1 < (1<<d)
                step = Ball.unit>>d
                t = Ball(k*step, (k+1)*step)
                yield sign*t/(one-t)
            else:
                stack.extend((child, 2*k+i, d+1)
                             for i, child in enumerate(bisect(row)))


for orientation, (tau, T) in enumerate((
    (2-root2,2+root2), (2+root2,2-root2),
)):
    Q = hull([tau, T])
    F, G, XQ, X2Q = R(Q), R([zero]+Q), [zero]+Q, [zero,zero]+Q
    H = R(F)
    XF = [zero]+F
    A = lambda f: M(mul(Q,f))
    B = lambda f: mark(T,R(f))
    D = lambda f: mark(T,f)
    N = lambda f: mark(tau,R(f))
    column = lambda f: [A(f), B(f), D(f), N(f)]
    rows = list(zip(*[column(f) for f in (F,G,H,XQ)]))
    scale = separated(det(rows))
    rhs = [-a for a in column(X2Q)]
    kF,kG,_,kX = [
        det([[rhs[i] if k==j else rows[i][k] for k in range(4)]
             for i in range(4)])/scale for j in range(4)
    ]

    def components(y):
        c = (3*y-one)/2
        p = kX+y+c
        q = -kF-kG*y+y*c*(y-5)/2
        L = -kF-kG*y-y*(y-5)*(kX+y)/2
        Qm = mul(Q,[-y,one])
        f1 = R(Qm)
        h = A(H)*L-A(f1)*p
        j = B(H)*L-B(f1)*p
        phi = lambda f: h*B(f)-j*A(f)
        g0 = L*phi(F)-p*phi(Qm)
        g1 = L*phi(XF)-p*phi([zero]+Qm)
        return c,p,q,L,h,j,g0,g1

    # The projective pair (p,q) cannot vanish simultaneously.
    separated(components((one-2*kX)/5)[2])

    def gate(y, slot):
        c,p,q,L,h,j,g0,g1 = components(y)
        if slot==3:
            return g1-g0
        B5 = mul(Q,hull([y,c,one]))
        return g1*M(B5)-g0*M([zero]+B5)

    for slot,n,expected in ((3,6,2),(4,8,6)):
        checked = 0
        for y in cover_real_roots(coefficients(lambda y:gate(y,slot), n)):
            c,p,q,L,h,j,g0,g1 = components(y)
            s,xi = divide(p,L), divide(j,h)
            phi = lambda f: B(f)-xi*A(f)
            if slot==3:
                u = one
                B5 = mul(Q,hull([y,c,u]))
                v = divide(M([zero]+B5), M(B5))
            else:
                u,v = divide(g1,g0),one
            residual = check_frame(y,c,u,v,tau,T,Q,F,A,s,phi,128)
            print("Balanced rank-drop:", orientation, slot,
                  head["enclose"](y,9), residual)
            checked += 1
        assert checked == expected
print("Balanced rank-drop line: all sixteen root-cover intervals excluded.")
