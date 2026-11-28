#!/usr/bin/env python3
"""Exact last-row and collapsed-support checks for four fixed DIRK12 prefixes."""
from fractions import Fraction as Q
from itertools import product
from math import gcd, prod
from pathlib import Path
import json
import sys

SMALL = (2, 3, 5, 7, 11)
CENSUS_SIZE = 190  # Complete von Känel–Matschke positive primitive census
OPENINGS = (
    ("reflected a=-1/2", Q(-5,4), Q(-1,8), Q(-1,4), Q(-5,4), 214, 42),
    ("reflected a=2/3", Q(1,9), Q(5,9), Q(10,9), Q(1,9), 256, 40),
    ("reflected a=4/5", Q(5,9), Q(7,9), Q(14,9), Q(5,9), 242, 46),
    ("released mini", Q(-3,5), Q(1,5), Q(-1), Q(1,5), 262, 64),
)

def strip(n):
    n = abs(n)
    assert n
    for p in SMALL:
        while n % p == 0:
            n //= p
    return n

def paid(x):
    return strip(x.denominator) == 1

def unit(x):
    return x != 0 and paid(x) and strip(x.numerator) == 1

def s_numbers(bound):
    v = {1}
    for p in SMALL:
        R = set(v)
        for x in v:
            while x * p <= bound:
                x *= p
                R.add(x)
        v = R
    return sorted(v)

def signed_census():
    base = s_numbers(18225)
    member = set(base)
    triples = [(a,b,a+b) for j,a in enumerate(base) for b in base[j:]
               if a+b in member and gcd(a,b) == 1]
    assert len(triples) == CENSUS_SIZE and max(c for _,_,c in triples) == 18225
    # The independently obtained count equals the published complete count.
    out = {x for a,b,c in triples for x in
           (Q(a,c),Q(b,c),Q(c,a),Q(c,b),Q(-a,b),Q(-b,a))}
    assert len(out) == 1137 and all(unit(x) and unit(1-x) for x in out)
    return out

def pol(xs):
    p = [Q(1)]
    for x in xs:
        r = [Q(0)] * (len(p)+1)
        for j,y in enumerate(p):
            r[j] -= x*y
            r[j+1] += y
        p = r
    return p

def I(p, u=1, grade=0):
    return sum(c * u**(j+grade+1) / (j+grade+1) for j,c in enumerate(p))

def taps(nodes,U):
    return [I(pol([z for z in nodes if z != b]),U)/prod(b-z for z in nodes if z!=b)
            for b in nodes]

def outside(n):
    n = strip(n)
    out = []
    d = 13
    while d*d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 2
    return out+[n] if n>1 else out

def det(M):
    M = [r[:] for r in M]
    d = Q(1)
    for j in range(len(M)):
        p = next(i for i in range(j,len(M)) if M[i][j])
        if p!=j:
            M[p],M[j]=M[j],M[p]
            d=-d
        q=M[j][j]
        d*=q
        for i in range(j+1,len(M)):
            t=M[i][j]/q
            for k in range(j+1,len(M)):
                M[i][k]-=t*M[j][k]
    return d

def main():
    Q5 = (Q(-1,132),Q(5,33),Q(-10,11),Q(25,11),Q(-5,2),Q(1))
    for j in range(5):
        assert I(Q5,grade=j+1)-I(Q5,grade=j+2) == 0
    assert det([[Q(1,(i+j+2)*(i+j+3)) for i in range(5)] for j in range(5)]) == Q(1,31052236723200000)
    for x in map(Q, (0,1,2,3,4,5)):
        v=2*x-1
        assert sum(c*x**i for i,c in enumerate(Q5))==v*(33*v**4-30*v**2+5)/1056
    print("Jacobi quintic and unit degree-four Hankel determinant verified")
    signed=signed_census()
    ans={}
    for name,t,s,Z,b,n1,n2 in OPENINGS:
        J=pol((0,1,t,s,Z))
        assert unit(I(J,1)) and unit(I(J,b)) and unit(1-b)
        U0={b+(1-b)*x for x in signed}.difference({0,1,t,s,Z})
        assert len(U0)==1134
        good=[]
        ext=set()
        for U in U0:
            a=taps((0,1,t,s,Z,U),U)
            if all(map(paid,a)):
                assert all(sum(y*x**j for x,y in zip((0,1,t,s,Z,U),a))==U**(j+1)/(j+1) for j in range(6))
                req=sorted(set(outside(U.numerator)+outside((U-Z).numerator)))
                ext.update(req)
                good.append((U,req))
        assert len(good)==n1
        def split(p):
            squares={i*i%p for i in range(1,p)}
            disc=900-4*33*5
            t=[r for r in range(p) if (33*r*r-30*r+5)%p==0]
            assert len(t)==2 or pow(disc%p,(p-1)//2,p)!=1
            return len(t)==2 and all(r in squares for r in t)
        both=[(U,req) for U,req in sorted(good) if all(map(split,req))]
        assert len(both)==n2
        print(name,"pins",(str(I(J,1)),str(I(J,b))),"after paid row",n1,
              "distinct outside primes",len(ext),"after split-collapse",n2)
        print(" nonunit U or U-Z",[(str(U),req) for U,req in both if req])
        ans[name]=[{"U":str(U),"requires_full_split_primes":req} for U,req in both]
    if len(sys.argv)>1:
        Path(sys.argv[1]).write_text(json.dumps(ans,indent=2)+"\n")


if __name__ == "__main__":
    main()
