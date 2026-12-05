#!/usr/bin/env python3
"""Exact zero-output singleton Hermite profile; no empirical data."""
from pathlib import Path
from fractions import Fraction as F
from functools import cache
from math import comb
import importlib.util
import sympy as S

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
if not (ROOT/'erk-near-order-balanced-hermite-confluent').exists():
    ROOT=HERE.parents[1]/'rk-main'/'ai-generated'/'research'
BASE=ROOT/'erk-near-order-balanced-hermite-confluent'
spec=importlib.util.spec_from_file_location('balanced_extension',BASE/'extensions'/'verify.py')
ext=importlib.util.module_from_spec(spec);spec.loader.exec_module(ext)

def construct(p):
    r=(p-2)//2;s=r+1;n=p+1;a=S.Rational(r+1,n);d=S.Rational(1,2)
    A,b,C,e=ext.tail_one_split(r,s,a,d)
    T=S.eye(p);o=r+1
    for i in range(s):
        for j in range(s):T[o+i,o+j]=0
    T[o,o]=1
    for k in range(s-1):
        if k==0:T[o+k+1,o]=1
        else:T[o+k+1,o+k]=1
        T[o+k+1,o+k+1]=1-d
    A,b,C,e=T*A*T.inv(),b*T.inv(),T*C*T.inv(),T*e
    assert all(A[i,j]==0 for i in range(p) for j in range(i,p))
    assert b[r]==0 and b[r+1]!=0 and b[-1]!=0
    assert A*e==C*e
    P=[C**j*e for j in range(p+2)]
    assert all((b*P[j])[0]==S.Rational(1,j+1) for j in range(p))
    assert all(A*P[j]==P[j+1]/(j+1) for j in range(r))
    assert all((b*C**j)*A==(b-b*C**(j+1))/(j+1) for j in range(r))
    assert ((b*C**r*A-(b-b*C**(r+1))/(r+1))*P[r])[0]==0
    q=A*P[r]-P[r+1]/(r+1)
    assert all(q[j]==0 for j in range(p) if j!=r)
    assert q[r]==-a**(r+1)/(r+1)
    blocks=(r,1,1,r)
    def mult(x,y):
        out=[];off=0
        for m in blocks:
            out.extend(sum((x[off+j]*y[off+k-j] for j in range(k+1)),F(0)) for k in range(m))
            off+=m
        return tuple(out)
    AA=tuple(tuple(F(A[i,j]) for j in range(p)) for i in range(p));bb=tuple(F(x) for x in b)
    def av(v):return tuple(sum((AA[i][j]*v[j] for j in range(i)),F(0)) for i in range(p))
    def bv(v):return sum((w*x for w,x in zip(bb,v)),F(0))
    pv=[tuple(F(x) for x in z) for z in P]
    qv=tuple(F(x) for x in q)
    assert bv(mult(qv,qv))==0
    ac=av(pv[r]);ac1=av(pv[r+1]);aac=av(ac)
    ec=F((-1)**(r+1),comb(p,r));g=ec/(2*(r+2))
    terms=(n*bv(pv[p])-1,
           n*(r+1)*bv(mult(pv[r+1],ac))-1,
           n*(r+2)*bv(mult(pv[r],ac1))-1,
           n*(r+1)*(r+2)*bv(mult(pv[r],aac))-1,
           n*(r+1)**2*bv(mult(ac,ac))-1)
    assert terms==(g,g,F(0),ec,g),(p,terms)
    if p<=10:
        @cache
        def phi(t):
            v=pv[0]
            for u in t:v=mult(v,av(phi(u)))
            return v
        def pred(t):
            mlt=F(1)
            while True:
                h=[u for u in t if ext.n(u)>r]
                if not h:return mlt*g,False
                if len(h)==2:
                    assert len(t)==2 and all(ext.n(u)==r+1 for u in h)
                    return mlt*g,False
                assert len(h)==1
                u=h[0];m=ext.n(u)
                if m==r+1:return mlt*g,False
                if m==r+2:
                    if any(ext.n(v)>r for v in u):return mlt*ec,True
                    return F(0),False
                mlt*=-F(m,n-m); t=u
        for k in range(1,p+1):
            for t in ext.trees(k):assert ext.fac(t)*bv(phi(t))==1
        mx=F(0);cnt=0
        for t in ext.trees(n):
            R=ext.fac(t)*bv(phi(t))-1;Tval,fixed=pred(t)
            assert R==Tval
            if not fixed:mx=max(mx,abs(R));cnt+=1
        assert mx==F(1,2*(r+2))
        print(f'p={p}: all {len(ext.trees(n))} principal trees verified; flexible {cnt}, max {mx}.')
    else:
        print(f'p={p}: exact five terminals, zero-weight defect support and guards verified.')
    return terms

# Algebraic checks independent of matrix construction.
A,t,x,y=S.symbols('A t x y',positive=True); B=A+1; n=A+B;k=A/(B*n)
a=A*(1-x)/n;d=B*(1-y)/n
z=1-n*(a+d-2*a*d)/B
assert S.cancel(z-(k*(1-x)+y/n+2*A*x*y/n))==0
zm=z.subs({x:t,y:-t})
assert S.cancel(B*n*(t-zm)-(2*A*B*t*t+(B+1)*n*t-A))==0
for xx,yy in ((-t,-t),(t,t),(-t,t)):
    diff=S.cancel(z.subs({x:xx,y:yy})-zm)
    num,den=S.fraction(diff)
    assert all(v>=0 for v in S.Poly(num,A,t).coeffs()) and all(v>=0 for v in S.Poly(den,A,t).coeffs())
aa=A*(1-t)/n;dd=B*(1+t)/n
beta=B/(2*(2*A-1))-(aa+dd)*A/(2*A-1)+aa*dd
assert S.cancel(2*(2*A-1)*n*n*beta-(2*A*A+A+1-2*A*n*t-2*(2*A-1)*A*B*t*t))==0
print('Exact terminal ratio, corner minimax and beta guard identities verified.')
for p in range(6,21,2):construct(p)
