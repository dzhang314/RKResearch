#!/usr/bin/env python3
"""Fixed suffix obstruction: five ordinary and two distinct literal signed reads."""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt, lcm, prod
from sys import argv

assert argv[1:] in ([], ["direct"])
direct = argv[1:] == ["direct"]
D = (1,-27,225,-825,1485,-1287,429)


def red(x):
    q = Q(x)
    assert q.denominator % p
    return q.numerator * pow(q.denominator,-1,p) % p


def scale(a,b):
    assert red(b)
    return Q(a,b) if direct else a * pow(b%p,-1,p) % p


def ev(f,x):
    v = 0
    for a in reversed(f):
        v = (v*x+a) % p
    return v


def hull(xs):
    if direct:
        n = len(xs)
        return tuple((-1)**(n-i)*sum(prod(c) for c in combinations(xs,n-i))
                     for i in range(n+1))
    f = (1,)
    for x in xs:
        f = tuple(((f[j-1] if j else 0) - x*(f[j] if j<len(f) else 0)) % p
                  for j in range(len(f)+1))
    return f


def primitive(f,x):
    v = sum(scale(a*x**(i+1),i+1) for i,a in enumerate(f))
    return v if direct else v % p


def det(matrix):
    n = len(matrix)
    assert all(len(row) == n for row in matrix)
    if direct:
        rowunits = [lcm(*(Q(x).denominator for x in row)) for row in matrix]
        M = [[int(Q(x)*u) for x in row] for row,u in zip(matrix,rowunits)]
        prev = sgn = 1
        for j in range(n-1):
            k = next((k for k in range(j,n) if M[k][j]),None)
            if k is None:
                return 0
            if j != k:
                M[k],M[j] = M[j],M[k]
                sgn = -sgn
            a = M[j][j]
            for i in range(j+1,n):
                for h in range(j+1,n):
                    b,r = divmod(a*M[i][h]-M[i][j]*M[j][h],prev)
                    assert not r
                    M[i][h] = b
                M[i][j] = 0
            prev = a
        return red(Q(sgn*M[-1][-1],prod(rowunits)))
    M = [[red(x) for x in row] for row in matrix]
    det = 1
    for j in range(n):
        k = next((k for k in range(j,n) if M[k][j]),None)
        if k is None:
            return 0
        if j != k:
            M[k],M[j] = M[j],M[k]
            det = -det
        det = det*M[j][j] % p
        for i in range(j+1,n):
            s = scale(M[i][j],M[j][j])
            M[i] = [(a-s*b)%p for a,b in zip(M[i],M[j])]
    return det


for p in (1237,1361,202751,202987):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    roots = tuple(t for t in range(p) if ev(D,t) == 0)
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert tuple(red(429*x) for x in hull(roots)) == tuple(x%p for x in D)
    grid = (0,1)+roots
    beta = {t: scale(primitive(hull(tuple(x for x in grid if x!=t)),1),
                     prod(t-x for x in grid if x!=t)) for t in grid}
    v = [[],[],[]]
    for rho in roots:
        R = tuple(t for t in roots if t!=rho)
        x_f = (0,)+hull(R)
        T = {t: primitive(x_f,t) for t in R}
        weights = {t: scale(1,beta[t]*T[t]*prod(t-s for s in R if s!=t))
                   for t in R}
        for m in (3,4):
            for S in combinations(R,m):
                X = S+(1,rho)
                M = [[t**a for t in X]+[scale(1-rho**(a+1),a+1)] for a in range(5)]
                rows = [[weights[t]*t**a for t in S]+[0,0,0] for a in (0,1)]
                if m==3:
                    v[0].append(det(M+rows[:1]))
                    v[1].append(det(M+rows[1:]))
                else:
                    v[2].append(det(M+rows))
    assert [len(a) for a in v]==[60,60,30] and all(all(a) for a in v)
    print(p,"60/60/30 proper-suffix augmented minors",*(prod(a)%p for a in v))
