#!/usr/bin/env python3
"""Fixed proper cross-cardinal and small, independent signed anomaly checks."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import isqrt, prod
from sys import argv

assert argv[1:] in ([], ["direct"])
direct = argv[1:] == ["direct"]
D = (1, -27, 225, -825, 1485, -1287, 429)

def ev(f, x, p):
    if direct:
        return sum(c * pow(x, i, p) for i, c in enumerate(f)) % p
    v = 0
    for c in reversed(f):
        v = (v*x+c) % p
    return v

def hull(xs, p):
    if direct:
        return tuple((-1)**(len(xs)-i)*sum(prod(z) for z in combinations(xs,len(xs)-i))
                     for i in range(len(xs)+1))
    h = [1]
    for x in xs:
        h = [((h[i-1] if i>0 else 0)-(x*h[i] if i<len(h) else 0)) % p
             for i in range(len(h)+1)]
    return h

for prime in (1237,202751):
    assert prime > 13 and 429 % prime and all(prime % i for i in range(2,isqrt(prime)+1))
    roots = tuple(x for x in range(prime) if ev(D,x,prime)==0)
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert tuple(429*c % prime for c in hull(roots,prime)) == tuple(c % prime for c in D)
    made=[]
    for a,b in permutations(roots,2):
        f=hull((0,)+tuple(x for x in roots if x!=b),prime)
        denominator=ev(f,b,prime)
        assert denominator
        if direct:
            value=sum(Q(c*a**(i+1),i+1) for i,c in enumerate(f))
            assert value.denominator % prime
            n=value.numerator*pow(value.denominator,-1,prime)%prime
        else:
            n=sum(c*pow(a,i+1,prime)*pow(i+1,-1,prime) for i,c in enumerate(f)) % prime
        assert n
        made.append(n)
    assert len(made)==30
    print(prime,"fixed proper cross-cardinal numerators",len(made),prod(made)%prime)

def det(a):
    n=len(a)
    if direct:
        m=[list(map(Q,row)) for row in a]
        out=Q(1)
        for i in range(n):
            j=next((k for k in range(i,n) if m[k][i]),None)
            if j is None:
                return Q(0)
            m[i],m[j]=m[j],m[i]
            if i!=j:
                out=-out
            out*=m[i][i]
            for j in range(i+1,n):
                u=m[j][i]/m[i][i]
                for k in range(i,n):
                    m[j][k]-=u*m[i][k]
        return out
    return sum((-1)**sum(z[i]>z[j] for i in range(n) for j in range(i+1,n))*
               prod(a[i][z[i]] for i in range(n)) for z in permutations(range(n)))

cases=0
nonzero=0
for p,q in product((-2,-1,1,2),repeat=2):
    for u,v in permutations(range(-2,3),2):
        a,b,c=[p*u**j + q*v**j for j in (1,2,3)]
        left=det(((a,b),(b,c))) if direct else a*c-b*b
        assert left==p*q*u*v*(u-v)**2
        if a:
            w=Q(b,a)
            xi=c-w*w*a
            assert a*xi==left
            if not xi:
                assert {u,v}=={0,w}
            nonzero+=bool(xi)
        cases+=1
print("signed two-class moment checks",cases,"nonzero anomalies",nonzero)

cases=0
for n in (2,3):
    for clocks in combinations(range(-2,4),n):
        v=prod(clocks[j]-clocks[i] for i in range(n) for j in range(i+1,n))
        assert det(tuple(tuple(t**j for t in clocks) for j in range(n)))==v
        for a in range(-2,4):
            if a in clocks:
                continue
            m=tuple(tuple(Q(t**j,t-a) for t in clocks) for j in range(n))
            assert det(m)==Q(v,prod(t-a for t in clocks))
            cases+=1
print("weighted two/three-site Vandermondes",cases)
