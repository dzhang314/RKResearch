#!/usr/bin/env python3
"""Exact modular replay of the two integer compound companion norms."""
from hashlib import sha256
from itertools import combinations
from math import comb, factorial, gcd

import numpy as np
import sympy as sp

x = sp.Symbol("X")
CASES = (
    (
        "weak-four quartic", 4, 0,
        (-8, 252, -2520, 11550, -27720, 36036, -24024, 6435),
        (0, -36, 840, -6930, 27720, -60060, 72072, -45045, 11440),
        2**21 * 5**6 * 7**7 * 11**5 * 13**3,
        (11, 21, 423),
    ),
    (
        "weak-five cubic", 3, 1,
        (1, -27, 225, -825, 1485, -1287, 429),
        (-1, 35, -385, 1925, -5005, 7007, -5005, 1430),
        2**6 * 5**5 * 11**4 * 13**2,
        (666, 494, 263),
    ),
)
PRIMES = (1009, 1013, 1019)

def evaluate(f, a, p):
    v = 0
    for coefficient in reversed(f):
        v = (v*a+coefficient) % p
    return v

def det_mod(a, p):
    a = a.copy() % p
    d = 1
    for j in range(len(a)):
        pivots = np.flatnonzero(a[j:,j])
        if not len(pivots):
            return 0
        pivot = j + int(pivots[0])
        if pivot != j:
            a[[j,pivot]] = a[[pivot,j]]
            d = -d
        elt = int(a[j,j])
        d = d*elt % p
        ratios = a[j+1:,j]*pow(elt,-1,p) % p
        a[j+1:,j+1:] = (a[j+1:,j+1:] - ratios[:,None]*a[j,j+1:][None,:]) % p
    return d % p

def interpolate(values, p):
    values = list(values)
    output = [0]*len(values)
    basis = [1]
    fac = 1
    for k in range(len(values)):
        scalar = values[0]*pow(fac,-1,p) % p
        for i, v in enumerate(basis):
            output[i] = (output[i]+scalar*v) % p
        nxt = [0]*(k+2)
        for i, v in enumerate(basis):
            nxt[i] = (nxt[i]-k*v) % p
            nxt[i+1] = v
        basis = nxt
        fac = fac*(k+1) % p
        values = [(v-u) % p for u,v in zip(values,values[1:])]
    return output

def compile_wedges(n, k):
    basis = list(combinations(range(n), k))
    lookup = {b:i for i,b in enumerate(basis)}
    h = [i for i,b in enumerate(basis) if n-1 in b]
    size = len(basis)
    matrices = np.zeros((2,n+1,size,size),dtype=np.int64)
    for j in range(2):
        for c, b in enumerate(basis):
            for mask in range(1 << k):
                indices = [i for i in range(k) if mask >> i & 1]
                i = len(indices)
                assert 420 % (k+2+j-i) == 0
                weight = (-1)**i * (420//(k+2+j-i))
                expansion = range(n) if n-1 in b and b.index(n-1) in indices else (None,)
                for t in expansion:
                    chosen = tuple((t if q==n-1 else q+1) if a in indices else q
                                   for a,q in enumerate(b))
                    if len(set(chosen)) != k:
                        continue
                    sign = (-1)**sum(chosen[i]>chosen[j] for i in range(k) for j in range(i+1,k))
                    r = lookup[tuple(sorted(chosen))]
                    matrices[j,0 if t is None else t+1,r,c] += sign*weight*(1 if t is None else -1)
    assert len(h)==comb(n-1,k-1) and size==comb(n,k)
    return h, size, matrices

def simulate_sample(a, p, J, S, h, compiled):
    n = len(J)-1
    ja, sa = evaluate(J,a,p), evaluate(S,a,p)
    f = [(ja*s-sa*j) % p for j,s in zip((*J,0),S)]
    t = [0]*(n+1)
    t[n] = f[n+1]
    for i in range(n-1,-1,-1):
        t[i] = (f[i+1]+a*t[i+1]) % p
    assert (f[0]+a*t[0]) % p == 0
    v = [t[i]*pow(a,i,p) % p for i in range(n+1)]
    out = []
    for j in range(2):
        mat = compiled[j,0].copy()
        mat[:,h] *= v[n]
        for i in range(n):
            mat += v[i]*compiled[j,i+1]
        out.append(det_mod(mat,p))
    return out

for name, k, kind, J, S, base_res, receipts in CASES:
    n = len(J)-1
    assert len(S) == n+2
    for coeff in (J,S):
        for j in range(n):
            assert sum(sp.Rational(v,(i+j+2)*((i+j+3) if kind else 1))
                       for i,v in enumerate(coeff)) == 0
    assert all(gcd(abs(v),factorial(16))==abs(v) for v in (J[-1],S[-1]))
    assert abs(int(sp.resultant(sum(v*x**i for i,v in enumerate(J)),
                                sum(v*x**i for i,v in enumerate(S)),x))) == base_res
    h,size,C = compile_wedges(n,k)
    degree = 2*n*len(h)
    assert degree == (280 if n==7 else 120)
    print(name, "wedge-size",size,"cleared-columns",len(h),"exact-degree",degree)
    for p, expected in zip(PRIMES,receipts):
        assert p>degree and sp.isprime(p)
        samples = zip(*(simulate_sample(a,p,J,S,h,C) for a in range(degree+1)))
        polys = [interpolate(v,p) for v in samples]
        leading = [pow(J[-1]*S[-1],len(h),p)*pow(420//(k+2+j),size,p) % p for j in range(2)]
        assert [f[-1] for f in polys] == leading
        assert all(leading)
        assert [evaluate(f,degree+3,p) for f in polys]==simulate_sample(degree+3,p,J,S,h,C)
        pp = [sp.Poly.from_list(f[::-1],x,modulus=p) for f in polys]
        assert all(f.degree()==degree for f in pp)
        assert sp.gcd(*pp).is_one and int(sp.resultant(*pp)) % p == expected
        checksums = [sha256(",".join(map(str,f)).encode("ascii")).hexdigest() for f in polys]
        print("  prime",p,"leading",*leading,"resultant",expected,"modular-coefficient-SHA256",*checksums)
print("OK: two fixed-degree resultant polynomials are nonzero over the integers")
