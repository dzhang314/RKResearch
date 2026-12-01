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
    out=[]
    for deg,shift,anchor in ((3,1,False),(4,1,False),(4,0,True),(5,0,True)):
        vals=[]
        for a in roots:
            for rs in combinations((0,)+tuple(t for t in roots if t!=a),deg):
                if anchor and 0 not in rs:continue
                if direct:
                    f=[(-1)**(deg-i)*sum(prod(c) for c in combinations(rs,deg-i))%p
                       for i in range(deg+1)]
                    total=sum(Fraction(c*pow(a,i+1+shift,p),i+1+shift) for i,c in enumerate(f))
                    val=total.numerator*pow(total.denominator,-1,p)%p
                else:
                    f=hull(rs)
                    val=sum(c*pow(a,i+1+shift,p)*pow(i+1+shift,-1,p) for i,c in enumerate(f))%p
                assert val,(p,a,rs,deg,shift)
                vals.append(val)
        out.append((len(vals),prod(vals)%p))
    print(p,"literal degree-three/four and already-anchored degree-four/five primitives",out)
