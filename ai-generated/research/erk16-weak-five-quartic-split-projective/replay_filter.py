#!/usr/bin/env python3
"""Exact integer reconstruction of the shared first-stop filter."""
import hashlib
import itertools
import math

import sympy as s
from sympy.polys import euclidtools as ET
from sympy.polys.domains import QQ, ZZ
from sympy.polys.rings import ring

R, u, v = ring("u,v", QQ)
U = s.Symbol("u")
DEG = 21
BOUND = 2*DEG*DEG
T = s.Poly(432*U**6-1440*U**5-160*U**4+4840*U**3-6300*U**2+3250*U-625, U, domain=ZZ)
B = s.Poly((U-1)**36*(8*U-5)**9*T.as_expr()**9, U, domain=ZZ)

def determinant(A):
    n = len(A)
    return sum(
        (-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n)) *
        math.prod(A[i][p[i]] for i in range(n))
        for p in itertools.permutations(range(n))
    )

def build():
    M = [[u**i*QQ(1,i+j+2) for i in range(5)] for j in (0,1)]
    M += [[sum((-v)**k*math.comb(i,k)*QQ(1,j+k+2) for k in range(i+1))
            for i in range(5)] for j in (0,1)]
    Q = [((-1)**i*determinant([[row[k] for k in range(5) if k!=i] for row in M])).exquo(u*v)
         for i in range(5)]
    z = 1-v
    beta = lambda j: QQ(1,(j+2)*(j+3))
    d = [sum(c*(beta(i+j+2)-(u+z)*beta(i+j+1)+u*z*beta(i+j))
             for i,c in enumerate(Q)) for j in range(8)]
    minors = [determinant([[d[i+j] for j in range(3)] for i in a])
              for a in itertools.combinations(range(6),3)]
    normalized = []
    paid103 = True
    for f in minors:
        scale = math.lcm(*(int(c.denominator) for c in f.values()))
        coeffs = {ij:int(c*scale) for ij,c in f.items()}
        content = math.gcd(*coeffs.values())
        assert content > 0
        paid103 = paid103 and scale%103!=0 and content%103!=0
        normalized.append({ij:c//content for ij,c in coeffs.items()})
    support = {ij for h in normalized for ij in h}
    assert max(i for i,j in support)<=DEG and max(j for i,j in support)<=DEG
    mats = []
    for exponent in (2,3,5):
        mat = [[0]*(DEG+1) for _ in range(DEG+1)]
        for i,j in support:
            mat[j][i] = sum((k+1)**exponent*h.get((i,j),0) for k,h in enumerate(normalized))
        mats.append(mat)
    return mats,paid103

def horner_ascending(coeffs, a):
    x = 0
    for c in reversed(coeffs):
        x = a*x+c
    return x

def fixed_resultant(A, B):
    # Input lists are in descending powers at nominal degree DEG.
    m = next((i for i,z in enumerate(A) if z), DEG+1)
    n = next((i for i,z in enumerate(B) if z), DEG+1)
    if (m and n) or m==DEG+1 or n==DEG+1:
        return 0
    # Homogenizing the dropped factors contributes Y^m or Y^n.
    correction = ((-1)**DEG*B[0])**m if m else A[0]**n
    return int(ET.dup_resultant(A[m:], B[n:], ZZ))*correction

def interpolate(vals):
    vals = vals[:]
    c = []
    factorial = 1
    for k in range(len(vals)):
        a,r = divmod(vals[0],factorial)
        assert r==0
        c.append(a)
        vals = [b-a for a,b in zip(vals, vals[1:])]
        factorial *= k+1
    while c[-1]==0:
        c.pop()
    h = [c[-1]]
    for k in reversed(range(len(c)-1)):
        h = [a-k*b for a,b in zip([0]+h,h+[0])]
        h[0] += c[k]
    return s.Poly.from_list(h[::-1], U, domain=ZZ)

def sample(mats,a):
    A,B,C = [[horner_ascending(row,a) for row in reversed(mat)] for mat in mats]
    return fixed_resultant(A,B), fixed_resultant(A,C)

def digest(f):
    return hashlib.sha256(",".join(map(str,f.all_coeffs())).encode("ascii")).hexdigest()

mats, paid103 = build()
print("filter construction: 20 minors; separate degree <=21; normalization unit at 103",paid103, flush=True)
V = tuple(zip(*(sample(mats,a) for a in range(BOUND+1))))
rs = [interpolate(list(v)) for v in V]
assert [f.eval(-1) for f in rs] == list(sample(mats,-1))
assert [f.eval(BOUND+1) for f in rs] == list(sample(mats,BOUND+1))
qs = []
for f in rs:
    assert f.degree()==630
    h,r = s.div(f,B)
    assert r.is_zero and h.degree()==531
    h = h.set_domain(ZZ)
    qs.append(h)
    print("exact degrees 630,531; filter/quotient SHA256",digest(f),digest(h))
for p in (2003,2011):
    pols = [f.set_modulus(p) for f in qs]
    assert all(f.degree()==531 for f in pols)
    h = s.gcd(*pols)
    assert h.is_one
    print("coprime quotients modulo",p,"degree preserved")
at103 = s.gcd(*(f.set_modulus(103) for f in qs))
print("mod 103 quotient gcd degree",at103.degree(),"and value",at103.as_expr())
print("OK: the two exact integer resultants have gcd equal to the stated filter over QQ")
