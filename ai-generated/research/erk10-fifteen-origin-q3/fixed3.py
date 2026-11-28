#!/usr/bin/env python3
"""Stable Q3 nonsquare discriminants for five fixed-c slices, including poles."""
from pathlib import Path
from math import comb,gcd
from functools import reduce
import sys,sympy as S
sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
import replay as O
f=O.f
def normalize(c):
    q=[S.Poly(p.as_expr().subs(O.c,c),f,domain=S.QQ) for p in O.mn]
    D=S.ilcm(*[S.denom(a)for p in q for a in p.all_coeffs()])
    content=reduce(gcd,[int(a*D)for p in q for a in p.all_coeffs()])
    return [S.Poly(p.as_expr()*D/content,f,domain=S.ZZ)for p in q]
def discr(v):
    a,b,c,d=v
    return b*b*c*c-4*a*c**3-4*d*b**3-27*d*d*a*a+18*d*c*b*a
def translate(P,r,q):
    return [q**j*sum(int(P.nth(i))*comb(i,j)*r**(i-j)
                      for i in range(j,int(P.degree())+1))
            for j in range(int(P.degree())+1)]
def v3(n):
    assert n
    v=0
    while n%3==0:n//=3;v+=1
    return v
def valu(c):
    U=normalize(c)
    Upole=[S.Poly(sum(p.nth(i)*f**(2-i)for i in range(3)),f,domain=S.ZZ)for p in U]
    D,E=discr(U),discr(Upole)
    out=[]
    for P,z in ((D,0),(D,1),(D,2),(E,0)):
        v=translate(P,z,3)
        k=v3(v[0])
        assert all(x%3**(k+1)==0 for x in v[1:])
        unit=v[0]//3**k%3
        assert k%2 or unit!=1
        out.append((k,unit))
    return out
if __name__=='__main__':
    print('fixed c, (v3, unit mod3) for f=0,1,2 mod3 and pole f:')
    for c in (S.Integer(2),S.Rational(3,11),S.Rational(11,2),S.Rational(5,16),S.Rational(7,11)):
        print(c,valu(c))
