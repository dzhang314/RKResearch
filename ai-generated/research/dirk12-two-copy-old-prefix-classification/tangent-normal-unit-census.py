#!/usr/bin/env python3
"""Exhaustive finite simultaneous S-unit census for normalized tangent prefixes."""
from fractions import Fraction as Q
from itertools import combinations,product
from math import gcd,prod,isqrt
from tangent import s_pr,strip,prefix,screen_impl
# Binary homogeneous forms with coefficients ordered by descending powers of m:
# n, m, m−n, 2m−n, 5m−2n, 5m−3n, 5m²−mn−n², 10m²−10mn+3n²
F=((0,1),(1,0),(1,-1),(2,-1),(5,-2),(5,-3),(5,-1,-1),(10,-10,3))
def value(f,m,n):
    d=len(f)-1
    return sum(a*m**(d-i)*n**i for i,a in enumerate(f))
def at(x,m,n):return value(F[x],m,n)
def valuation_bounds():
    E=[]
    for p in s_pr:
        k=1
        while True:
            q=p**k
            assert q<1000000
            zeros=[]
            for m,n in tuple((a,1) for a in range(q))+tuple((1,a) for a in range(0,q,p)):
                hit=tuple(i for i in range(len(F)) if at(i,m,n)%q==0)
                if len(hit)>1:zeros.append((m,n,hit))
            if not zeros:break
            k+=1
        E.append(k-1)
        print(p,'exponent cutoff',k-1,'tested projective classes',q+q//p,flush=True)
    return E
def particular(a,b):
    assert gcd(a,b)==1
    return next((m,n) for m in range(-6,7) for n in range(-6,7) if a*m+b*n==1)
def solve(i,j,k,l):
    a,b=F[i]
    if j<6:
        c,d=F[j]
        det=a*d-b*c
        m,n=d*k-b*l,a*l-c*k
        if m%det or n%det:return
        yield m//det,n//det
    else:
        w=particular(a,b);m0,n0=k*w[0],k*w[1]
        q0=at(j,m0,n0)
        q2=at(j,b,-a)
        q1=at(j,m0+b,n0-a)-q0-q2
        assert q2
        d=q1*q1-4*q2*(q0-l)
        if d<0:return
        rt=isqrt(d)
        if rt*rt!=d:return
        for z in {-q1-rt,-q1+rt}:
            if z%(2*q2)==0:
                t=z//(2*q2)
                yield m0+b*t,n0-a*t

def run():
    E=valuation_bounds()
    D=prod(p**e for p,e in zip(s_pr,E,strict=True))
    M=tuple(sign*prod(p**u for p,u in zip(s_pr,n,strict=True))
        for n in product(*(range(e+1) for e in E)) for sign in (1,-1))
    print('D',D,'signed divisors',len(M),flush=True)
    N=[]
    tried=set()
    for i in range(6):
        for j in range(i+1,len(F)):
            for k in M:
                for l in M:
                    for m,n in solve(i,j,k,l):
                        if n<=0 or gcd(m,n)!=1 or (m,n) in tried:continue
                        tried.add((m,n))
                        r=tuple(at(t,m,n) for t in range(len(F)))
                        if any(strip(a)!=1 for a in r):continue
                        z=Q(m,n);N.append(z)
                        print('all eight unit tests:',z,r,flush=True)
    print('primitive rational candidates',len(tried),'all eight tests',len(N))
    direct=[]
    for a in sorted(N):
        h=screen_impl(a)
        if h is not None:
            print(a,'literal prefix denominator outside part',strip(h),flush=True)
            if strip(h)==1:direct.append(a)
    print('regular S-paid normalized tangent prefixes',len(direct),direct,flush=True)
    return direct
if __name__=='__main__':run()
