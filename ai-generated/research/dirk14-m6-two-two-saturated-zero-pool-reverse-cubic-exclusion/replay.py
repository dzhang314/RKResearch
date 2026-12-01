#!/usr/bin/env python3
"""Exact universal third-read determinant and all 105 extended Lobatto triples."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, isqrt, prod

# Independent multivariate Q identity, with no symbolic package or specialization.
A={(1,0,0):F(1)}
B={(0,1,0):F(1)}
Z={(0,0,1):F(1)}
one={(0,0,0):F(1)}
def add(*pp):
    f={}
    for g in pp:
        for e,c in g.items():
            f[e]=f.get(e,F(0))+c
    return {e:c for e,c in f.items() if c}
def scale(c,f):
    return {e:c*d for e,d in f.items() if c*d}
def mul2(f,g):
    h={}
    for e,c in f.items():
        for d,b in g.items():
            z=tuple(i+j for i,j in zip(e,d))
            h[z]=h.get(z,F(0))+c*b
    return {e:c for e,c in h.items() if c}
def mul(*args):
    h=one
    for g in args:
        h=mul2(h,g)
    return h
def power(f,k):
    return mul(*[f]*k)
def difference(f,g):
    return add(f,scale(-1,g))
p=(0,mul(A,B),scale(-1,add(A,B)),one)
def symbolic_primitive(t,shift):
    return add(*(scale(F(1,i+shift+1),mul(v,power(t,i+shift+1)))
                 for i,v in enumerate(p) if i))
def signed_permutations():
    for sigma in permutations(range(3)):
        odd=sum(sigma[i]>sigma[j] for i in range(3) for j in range(i+1,3))
        yield (-1)**odd,sigma
M=[(symbolic_primitive(t,0),mul(t,symbolic_primitive(t,0)),
    symbolic_primitive(t,1)) for t in (A,B,Z)]
det=add(*(scale(s,mul(*(M[i][sigma[i]] for i in range(3))))
          for s,sigma in signed_permutations()))
C=add(mul(Z,add(power(A,2),power(B,2),scale(-4,mul(A,B)))),mul(A,B,add(A,B)))
div=mul(power(A,3),power(B,3),power(Z,2),difference(Z,A),difference(A,B),difference(Z,B))
assert det==scale(F(1,1440),mul(div,C))
print(f"universal rational signed determinant identity ({len(det)} terms): PASS")

# Reconstruct the polynomial and its reflection exactly over Z.
L=tuple((-1)**(7-k)*comb(7,k)*comb(7+k,k) for k in range(8))
assert all((i+1)*L[i+1]%56==0 for i in range(7))
D=tuple((i+1)*L[i+1]//56 for i in range(7))
assert D==(1,-27,225,-825,1485,-1287,429)
assert tuple((-1)**i*sum(comb(j,i)*D[j] for j in range(i,7)) for i in range(7))==D
def ev(f,x,p):
    z=0
    for a in reversed(f):
        z=(z*x+a)%p
    return z
def res(f,p):
    return f.numerator*pow(f.denominator,-1,p)%p
def integ(coeff,x,shift):
    return sum((F(c*x**(i+shift+1),i+shift+1)
                for i,c in enumerate(coeff)),F(0))
def direct_det(a,b,z):
    # Exact integrals at the integer representatives before any reduction.
    p=(0,a*b,-(a+b),1)
    values=[(integ(p,t,0),t*integ(p,t,0),integ(p,t,1)) for t in (a,b,z)]
    return sum((s*prod(values[i][sigma[i]] for i in range(3))
                for s,sigma in signed_permutations()),F(0))
for prime in (1237,1361,202751,202987):
    assert all(prime%i for i in range(2,isqrt(prime)+1))
    assert 1440%prime and D[-1]%prime
    roots=[x for x in range(prime) if ev(D,x,prime)==0]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    labels=roots+[1]
    out={False:[],True:[]}
    visited=set()
    for a,b in combinations(labels,2):
        for z in labels:
            if z in (a,b):
                continue
            cubic=z*(a*a+b*b-4*a*b)+a*b*(a+b)
            f=a**3*b**3*z**2*(z-a)*(a-b)*(z-b)
            expected=cubic%prime
            assert f%prime and expected
            # Independently integrate and take the exact signed determinant in both orders.
            assert res(direct_det(a,b,z),prime)==f*expected*pow(1440,-1,prime)%prime
            assert res(direct_det(b,a,z),prime)==-f*expected*pow(1440,-1,prime)%prime
            visited.update(((a,b,z),(b,a,z)))
            out[1 in (a,b,z)].append(expected)
    assert len(visited)==7*6*5 and tuple(map(len,out.values()))==(60,45)
    ordinary=prod(out[False])%prime
    endpoint=prod(out[True])%prime
    print(f"{prime}: 60 proper, 45 endpoint; direct 210 determinants; "
          f"products {ordinary}, {endpoint}, total {ordinary*endpoint%prime}")
