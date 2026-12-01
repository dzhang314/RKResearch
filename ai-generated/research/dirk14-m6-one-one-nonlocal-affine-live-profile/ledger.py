#!/usr/bin/env python3
from fractions import Fraction
from itertools import combinations
from math import isqrt,prod
from sys import argv
assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
D=(1,-27,225,-825,1485,-1287,429)
for p in (1237,1361,202751,202987):
    assert 429%p and p>17 and all(p%d for d in range(2,isqrt(p)+1))
    def ev(f,x):
        y=0
        for a in reversed(f):y=(a+x*y)%p
        return y
    def hull(rs):
        f=[1]
        for r in rs:
            c=[0]*(len(f)+1)
            for i,d in enumerate(f):
                c[i]=(c[i]-r*d)%p;c[i+1]=(c[i+1]+d)%p
            f=c
        return f
    roots=tuple(t for t in range(p) if ev(D,t)==0)
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert [429*d%p for d in hull(roots)]==[d%p for d in D]
    vals=[]
    for a in roots:
        for rs in combinations(tuple(t for t in roots if t!=a),3):
            rs=(0,)+rs
            if direct:
                f=[(-1)**(4-i)*sum(prod(c) for c in combinations(rs,4-i))%p for i in range(5)]
                moments=[]
                for j in range(3):
                    t=sum(Fraction(c*pow(a,i+1+j,p),i+1+j) for i,c in enumerate(f))
                    moments.append(t.numerator*pow(t.denominator,-1,p)%p)
            else:
                f=hull(rs)
                moments=[sum(c*pow(a,i+1+j,p)*pow(i+1+j,-1,p) for i,c in enumerate(f))%p for j in range(3)]
            J0,J1,J2=moments
            v=(J0*J2-J1*J1)%p
            assert v
            vals.append(v)
    assert len(vals)==60
    print(p,"all 60 anchored quartic two-primitive determinants; product",prod(vals)%p)
