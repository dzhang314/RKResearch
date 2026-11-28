#!/usr/bin/env python3
"""Exact coefficient-field degree of the literal Q3 tower, if all gates pass."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import json,sys,sympy as S
z=S.Symbol("z")
def val(p,x):
    a=0
    for q in p[::-1]:a=a*x+q
    return a
def red(x,p):
    x=F(x);return x.numerator*pow(x.denominator,-1,p)%p
def square(x):
    x=F(x)
    return x>=0 and isqrt(x.numerator)**2==x.numerator and isqrt(x.denominator)**2==x.denominator
def main(d):
    U=list(map(F,d['relations']['R']))
    p=next(p for p in S.primerange(5,200)if all(u.denominator%p for u in U)
           and all(val([red(u,p)for u in U],r)%p for r in range(p)))
    u=S.Poly(sum(e*z**i for i,e in enumerate(U)),z)
    B=F(u.discriminant())
    assert not square(B)
    print('outer cubic irreducible mod',p,'and discriminant nonsquare in Q',flush=True)
    a0,a1,a2=d['relations']['a']
    assert all(F(v)==0 for w in (a0,a1)for v in w[1])
    P,S0=(S.Poly(sum(F(q)*z**i for i,q in enumerate(r[0])),z)for r in (a0,a1))
    H=(S0*S0-4*P)%u
    norm=F(u.resultant(H))
    tests=[norm,norm/B**3]
    print("head discriminant norm squares in Q (direct / outer disc factor):",
          list(map(square,tests)),flush=True)
    for q in tests:
        p=next((p for p in S.primerange(3,2000)if q.denominator%p and q.numerator%p and
          pow(red(q,p),(p-1)//2,p)!=1),None)
        print("nonsquare norm certificate",p,flush=True)
    assert not any(map(square,tests))
    print("tower is a field of degree 3*2*2=12 over Q",flush=True)
    for stage,degree in ((5,(0,0,1)),(7,(0,1,0)),(14,(1,0,0))):
        expect=[[[F((i,j,k)==(0,0,0))-F((i,j,k)==degree)for k in range(3)]
                  for j in range(2)]for i in range(2)]
        got=[[list(map(F,m))for m in w]for w in d['clocks'][stage-1]]
        assert expect==got
    print("literal clocks 5,7,14 recover R,g,a exactly",flush=True)
if __name__=="__main__":main(json.loads(Path(sys.argv[1]).read_text()))
