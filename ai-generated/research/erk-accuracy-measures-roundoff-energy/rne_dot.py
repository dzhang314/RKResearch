#!/usr/bin/env python3
"""Independent exact RNE dyadic constant-slope accumulation limits.
Uniform q-bit mantissas, fixed output summation order, no coefficient error."""
from fractions import Fraction as F
from itertools import accumulate,permutations
import math
def rn(n,g):
    q,r=divmod(n,g)
    return g*(q+int(2*r>g or (2*r==g and q%2!=0)))
def grid(x):
    a=abs(x)
    return 1 if not a else 1<<max(0,a.numerator.bit_length()-a.denominator.bit_length()-int(a < F(1<<max(0,a.numerator.bit_length()-a.denominator.bit_length()))))
def knots(B):
    C=list(B)+list(accumulate(B));X={F(1),F(2)}
    for c in C:
        c=abs(c)
        if c:
            e=c.bit_length()
            v=F(1<<e,c)
            if 1<v<2:X.add(v)
    return sorted(X)
def limit(B,M):
    S=list(accumulate(B));a=knots(B);mean=F(0);prob=F(0)
    for l,r in zip(a,a[1:]):
        x=(l+r)/2;g=[grid(c*x)for c in B];h=[grid(c*x)for c in S];P=2*max(g+h)
        er=[]
        for m in range(P):
            z=0
            for c,u,v in zip(B,g,h):z=rn(z+rn(c*m,u),v)
            er.append(z-S[-1]*m)
        assert sum(er)==0
        mean+=F(4,M*M)*F(sum(v*v for v in er),P)*(1/l-1/r)
        prob+=F(sum(v!=0 for v in er),P)*(r-l)
    return mean,prob
def two_formula(a,M):
    a=min(a,M-a);lo=F(M,M-a);v=F(0);prob=F(0)
    xs=sorted({lo,F(2)}|{x for x in knots([a,M-a])if lo<x<2})
    for x,y in zip(xs,xs[1:]):
        g=grid(a*(x+y)/2)
        c=0 if g==1 or g==2==M//2 else 2 if g==2 else g//2
        p=F(c,M);v+=4*p*(1/x-1/y);prob+=p*(y-x)
    return v,prob
def finite(B,M,q):
    N=1<<(q-1);S=sum(B);v=0.;p=0
    for m in range(N,2*N):
        z=0
        for c in B:
            x=c*m;g=1<<max(0,abs(x).bit_length()-q)
            zz=z+rn(x,g);gg=1<<max(0,abs(zz).bit_length()-q);z=rn(zz,gg)
        e=z-S*m;p+=int(bool(e));v+=(2*N*e/(M*m))**2
    return v/N,p/N
def main():
    known={(1,1,3,3):(F(9,16),F(3,10)),(1,3,1,3):(F(1,8),F(1,10)),(1,3,3,1):(F(3,16),F(3,28)),
           (3,1,1,3):(F(1,8),F(1,10)),(3,1,3,1):(F(3,16),F(3,28)),(3,3,1,1):(F(3,8),F(3,14))}
    for b,v in sorted(known.items()):
        assert limit(b,8)==v
        f=finite(b,8,16);assert max(abs(a-float(c))for a,c in zip(f,v))<.001
        print('3/8 permutation',b,'limit',str(v[0]),str(v[1]),'q16',f)
    a,b=limit((1,1,2,4),8),limit((4,2,1,1),8)
    assert a[0]==0 and b[0]==F(3,8)
    print('same positive dyadic weights forward/reverse',a,b)
    count=0
    for k in range(1,9):
        M=1<<k
        for a in range(1,M,2):
            v,p=limit((a,M-a),M);vv,pp=two_formula(a,M)
            assert (v,p)==(vv,pp),(M,a,v,p,vv,pp)
            assert (v==0)==(min(a,M-a)==1)
            count+=1
    print('Exact two-weight zero classification and residue-count formula checked on',count,'positive reduced ordered pairs')
if __name__=='__main__':main()
