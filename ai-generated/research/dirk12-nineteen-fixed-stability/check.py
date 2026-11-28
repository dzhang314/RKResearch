#!/usr/bin/env python3
"""Exact scalar stability degree and modular coprimality for the literal DIRK12."""
from fractions import Fraction as Q
from hashlib import sha256
from json import loads
from pathlib import Path
from sys import argv

raw = Path(argv[1]).read_bytes()
assert sha256(raw).hexdigest() == "247ec203cb0084dc10b776029d1fc647f2cf9f1baa2bedf22715c1e34411dc23"
tab = loads(raw)
A = [list(map(Q, row)) for row in tab["A"]]
b = list(map(Q, tab["b"]))
n = len(A)
assert n == 19 and all(not any(row[i+1:]) for i, row in enumerate(A))
def dot(a,c):
    return sum(x*y for x,y in zip(a,c,strict=True))

# Q = det(I-zA) by lower triangularity.
den = [Q(1)]
for i, row in enumerate(A):
    if row[i]:
        den = [x-row[i]*y for x,y in zip(den+[Q(0)],[Q(0)]+den,strict=True)]
# R coefficients are 1, b*1, b*A*1, ... . The universal adjugate
# formula gives degree(P) <= n, so the first n+1 coefficients fix P.
f = [Q(1)]*n
R = [Q(1)]
for _ in range(n+2):
    R.append(dot(b,f))
    f = [dot(row,f) for row in A]
P = [sum(c*R[k-j] for j,c in enumerate(den[:k+1])) for k in range(n+3)]
assert P[n+1:] == [0,0]
P = P[:n+1]
assert len(den)-1 == 17 and P[-1]
print("rational numerator and denominator degrees:",len(P)-1,len(den)-1)
print("leading coefficients:",P[-1],den[-1])

def cut(f):
    while f and not f[-1]:
        f.pop()
    return f

def reduce(f,p):
    return cut([a.numerator*pow(a.denominator,-1,p)%p for a in f])

def gcd_degrees(f,g,p):
    f,g = reduce(f,p),reduce(g,p)
    degrees = [len(f)-1,len(g)-1]
    while g:
        d = pow(g[-1],-1,p)
        while len(f) >= len(g):
            q,k = f[-1]*d%p,len(f)-len(g)
            for j,a in enumerate(g):
                f[j+k] = (f[j+k]-q*a)%p
            cut(f)
        degrees.append(len(f)-1)
        f,g = g,f
    return degrees

for p in (23,31):
    seq = gcd_degrees(P,den,p)
    assert seq[:2] == [19,17] and seq[-2:] == [0,-1]
    print("prime",p,"Euclidean degree sequence",seq)
