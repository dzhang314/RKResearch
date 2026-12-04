#!/usr/bin/env python3
"""Fixed ordered interior Lobatto cardinal primitives at two split primes."""
from itertools import product
from fractions import Fraction as Q
from math import prod
import sys

D=[1,-27,225,-825,1485,-1287,429]
P={1237:([184,435,507,731,803,1054],263),
   1493:([175,300,338,1156,1194,1319],969)}
mode=sys.argv[1]
if mode=="direct":
    import sympy as s
    x=s.symbols("x")
    F=sum(a*x**i for i,a in enumerate(D))

def ev(f,a,p):
    q=0
    for t in reversed(f):q=(q*a+t)%p
    return q

def div(f,a,p):
    out=[]
    t=0
    for c in f[:0:-1]:
        t=(t*a+c)%p;out.append(t)
    assert (a*t+f[0])%p==0
    return out[::-1]

for p,(z,expected) in P.items():
    assert len(set(z))==6 and 0 not in z and 1 not in z and p>7 and D[-1]%p
    if mode=="fast":
        assert all(ev(D,t,p)==0 for t in z)
        vals=[sum(c*pow(a,i+2,p)*pow(i+2,-1,p) for i,c in enumerate(div(D,b,p)))%p
              for a,b in product(z,repeat=2) if a!=b]
    elif mode=="direct":
        R=s.Poly(F,x,modulus=p)
        assert R==prod((s.Poly(x-t,x,modulus=p) for t in z),start=s.Poly(D[-1],x,modulus=p))
        vals=[]
        for a,b in product(z,repeat=2):
            if a==b: continue
            w=s.Poly(x,x,modulus=p)*R.exquo(s.Poly(x-b,x,modulus=p))
            q=sum(Q(int(c),int(i[0])+1)*a**(int(i[0])+1) for i,c in w.terms())
            vals.append(q.numerator*pow(q.denominator,-1,p)%p)
    else: raise AssertionError(mode)
    assert len(vals)==30 and all(vals) and prod(vals)%p==expected
    print(f"p={p}: 30 ordered proper Lobatto cardinals have nonzero primitive product {expected}.")
