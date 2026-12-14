#!/usr/bin/env python3
"""Exact compressed SDIRK affine-word checks on the published constructor data.

Pass the path to generated SDIRK8ACWordWitnessData.lean. Requires python-flint.
"""
import ast
import hashlib
from math import factorial
from pathlib import Path
import re
import sys

from flint import fmpq as Q, fmpq_poly as F

DATA_SHA = "c46942bad653539cbddce811cdb915b872ce21a8c6f3008b0ba99724c246365c"
raw = Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(raw).hexdigest() == DATA_SHA
source = raw.decode()
P = F(ast.literal_eval(re.search(r"def P : ZP := (\[.*?\])", source, re.S)[1]))
assert P.degree() == 28 and P[28] == 1
def seed(name):
    den, coeff = re.search(r"def " + name + r" : QP := fractions\s+(\d+) (\[.*?\])",
                           source, re.S).groups()
    return F([Q(c, int(den)) for c in ast.literal_eval(coeff)])

a, m, lam = map(seed, ("aSeed", "mSeed", "lambdaSeed"))
z = F([0,Q(1,13)])
x = [F([1]),F([4]),F([7]),a,m,z-m,z-a,z-7,z-4,z-1]
O,I = F([]),F([1])
def mul(u,v):
    return u*v % P
def prod(seq):
    out = I
    for q in seq:
        out = mul(out,q)
    return out
def read(poly,t):
    out = O
    for q in reversed(poly):
        out = mul(out,t) + q
    return out
zpow = [I]
for _ in range(9):
    zpow.append(mul(zpow[-1],z))
L0 = []
for i in range(5):
    coeff = [I]
    for j in range(10):
        if j != i:
            coeff = [-mul(x[j],coeff[0])] + [
                h-mul(x[j],k) for h,k in zip(coeff,coeff[1:])] + [coeff[-1]]
    L0.append(sum((mul(t,zpow[j])/(j+1) for j,t in enumerate(coeff)),O))
L = [v+mul(x[i]-z/2,lam) for i,v in enumerate(L0)]
A3 = lambda t: prod(t-u for u in x[:3])
ell = Q(17,6)*a-9
N = -read(list(map(F,([-18],[33],[Q(-19,2)],[Q(2,3)]))),a)
K = mul(ell,A3(a))
h = [K,-2*K,Q(11,5)*K,mul(N,A3(a))]
rates = [Q(1,18), Q(2,9), Q(11,90)]
def p3(t,L):
    return sum((rates[i]*mul(L[i],prod(t-x[j] for j in range(3) if j!=i))
                for i in range(3)),O)
def pstar(t,L):
    return mul(K,p3(t,L))+mul(mul(N,L[3])-mul(ell,p3(a,L)),A3(t))

w = [2*t-z for t in x[:5]]
s = [mul(t,t) for t in w]
pairs = [(i,j,s[j]-s[i]) for i in range(4) for j in range(i+1,4)]
delta = prod(w[:4]+[v for _,_,v in pairs])
def cubic_head_terms(L):
    pp = [pstar(t,L) for t in x]
    assert all(pp[i] == mul(h[i],L[i]) for i in range(4))
    head = []
    for i in range(4):
        other = [j for j in range(4) if j != i]
        factor = (-1)**(3-i)*prod(
            [w[j] for j in other]+[v for j,k,v in pairs if j!=i and k!=i])
        assert prod([w[i],factor]+[s[i]-s[j] for j in other]) == delta
        head.append(prod([factor,h[i],pp[9-i]]))
    at5 = sum((mul(head[i],prod(s[4]-s[j] for j in range(4) if j!=i))
               for i in range(4)),O)
    return pp, at5, sum(head,O)

pp, at5, lead = cubic_head_terms(L)
assert mul(delta,mul(pp[4],pp[5])) == mul(mul(w[4],L[4]),at5)
assert lead == O
bad, bad_at5, bad_lead = cubic_head_terms(L0)
assert mul(delta,mul(bad[4],bad[5])) != mul(mul(w[4],L0[4]),bad_at5)
assert bad_lead != O

# Reuse pstar at the middle head. The rank-one check is denominator-cleared.
H = [18,-15,2]
F0 = [-18,33,Q(-19,2),Q(2,3)]
G = [-18*a,18+15*a,-15-2*a,2]
def gap(f,g):
    return sum((mul(mul(ci,cj),
                   zpow[i+j+1]*Q(factorial(i)*factorial(j),factorial(i+j+2)) -
                   zpow[i+j]*Q(factorial(i)*factorial(j),factorial(i+j+1)))
                for i,ci in enumerate(f) for j,cj in enumerate(g)),O)

A,B,C = gap(F0,F0),gap(F0,G),gap(G,G)
assert gap(G,F0)==B
common = mul(K,L[4])
U = mul(read(F0,m),common)+mul(Q(17,6)*m-9,pp[4])
V = mul(m-a,mul(read(H,m),common)-5*pp[4])
assert mul(A,C)-mul(B,B)==O
assert mul(A,V)-mul(B,U)==O
assert prod([seed("xiSeed"),U,U]) == prod([A,common,common])
for factor in (K,A,U,*L,*w,*(s[j]-s[i] for j in range(5) for i in range(j))):
    gcd, inv, _ = factor.xgcd(P)
    assert gcd==I and mul(factor,inv)==I

print("PASS: actual selector; two shared double-defect moment identities")
print("PASS: exact denominator-cleared rank-one central block; all needed factors are units")

# The order-five fork reads the unreflected defect square, not G0.
fork = O
for i in range(5):
    di = prod(x[i]-x[j] for j in range(10) if i!=j)
    d, inv, _ = prod([K,K,L[i],di]).xgcd(P)
    assert d==I
    fork += mul(mul(pp[i],pp[i])+mul(pp[9-i],pp[9-i]),inv)
d, inv, _ = fork.xgcd(P)
assert d==I and mul(fork,inv)==I
print("PASS: unreflected defect square is nonzero at every selector root")
