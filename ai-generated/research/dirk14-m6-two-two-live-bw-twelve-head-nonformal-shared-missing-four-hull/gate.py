#!/usr/bin/env python3
"""Exact placed fixed-mass interpolation and rational split residue checks."""
from fractions import Fraction as F
from itertools import product
import sys
assert sys.argv[1:] in ([],["fast"],["direct"])
direct=sys.argv[1:]==["direct"]
D=[1,-27,225,-825,1485,-1287,429]
L=[-1,56,-756,4200,-11550,16632,-12012,3432]

def poly_ops(p):
    norm=lambda u:u%p
    def trim(a):
        a=[norm(t) for t in a]
        while a and not a[-1]: a.pop()
        return a
    def add(a,b):
        return trim((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
                    for i in range(max(len(a),len(b))))
    def scale(a,c): return trim(c*x for x in a)
    def mul(a,b):
        w=[0]*max(0,len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): w[i+j]+=x*y
        return trim(w)
    def inv(t):
        assert norm(t)!=0
        return pow(norm(t),-1,p)
    def divrem(a,b):
        a=trim(a); b=trim(b)
        q=[0]*max(0,len(a)-len(b)+1)
        while len(a)>=len(b):
            i=len(a)-len(b)
            c=norm(a[-1]*inv(b[-1]))
            q[i]=c
            a=add(a,[0]*i+scale(b,-c))
        return trim(q),a
    def at(a,x):
        out=0
        for y in reversed(a): out=norm(out*x+y)
        return out
    def productpoly(roots):
        k=[1]
        for r in roots: k=mul(k,[-r,1])
        return k
    return norm,trim,add,scale,mul,inv,divrem,at,productpoly

count=0
for p in (1237,1361):
    norm,trim,add,scale,mul,inv,divrem,at,prodpoly=poly_ops(p)
    roots=[k for k in range(p) if at(D,k)==0]
    assert len(roots)==6 and all(k not in (0,1) for k in roots)
    assert trim(D)==scale(prodpoly(roots),429)
    for a in roots:
        f,zero=divrem(D,[-a,1])
        assert not zero and len(f)==6
        rs=[r for r in roots if r!=a]
        df=[i*f[i] for i in range(1,len(f))]
        for th0 in (-17,-9,7,19):
            th=next(norm(th0+j) for j in range(p) if norm(th0+j) not in roots+[0,1])
            heads=[v for v in (norm(j) for j in range(-23,p-23))
                   if v not in roots+[th]][:8]
            K0=prodpoly(heads)
            N=scale(mul(mul(mul(mul([0,1],[1,-1]),[-a,1]),L),
                        mul([-th,1],[-th,1])),-56)
            if direct:
                mm=[]
                for r in rs:
                    ell=at(L,r)
                    beta=inv(56*ell*ell)
                    value=norm((r-th)**2*inv(beta*at(df,r)*at(K0,r)))
                    other=[x for x in rs if x!=r]
                    basis=prodpoly(other)
                    mm=add(mm,scale(basis,value*inv(at(basis,r))))
            else:
                a0,a1=f,divrem(K0,f)[1]; b0,b1=[],[1]
                while a1:
                    q,r=divrem(a0,a1)
                    a0,a1=a1,r
                    b0,b1=b1,add(b0,scale(mul(q,b1),-1))
                assert len(a0)==1
                k_inv=scale(b0,inv(a0[0]))
                assert divrem(mul(K0,k_inv),f)[1]==[1]
                mm=divrem(mul(N,k_inv),f)[1]
            assert len(mm)<=5
            assert not divrem(add(mul(K0,mm),scale(N,-1)),f)[1]
            for r in rs:
                ell=at(L,r); fp=at(df,r)
                assert norm(56*r*(1-r)*(r-a)*ell*inv(56*ell*ell)*fp)==p-1
                assert at(mm,r)!=0
            count+=1
assert count==48
print("48 exact fixed split-place controls: signed missing masses equal inverse-hull modular interpolation.")

def pval(roots,x):
    k=F(1)
    for r in roots: k*=x-r
    return k
P=list(map(F,[-14,-11,-8,-6,3]))
K=list(map(F,[-12,-9,-5,-3,-2,-1,2,4,7,9,11,14]))
n=0
for th,m4,g in product([F(-5,2),F(1,2),F(25,4)],[F(-2,7),F(5,11)],[F(-3,13),F(2,3)]):
    assert th not in P+K
    ws=[]; v=[]; dx=[]
    for x in K:
        q=pval([k for k in K if k!=x],x)
        f=pval(P,x)
        ws.append(-(x-th)**2/(m4*f*q))
        v.append(-f/(g*(x-th)))
        dx.append(q)
    expected=pval(P,th)**2/(m4*g**3*pval(K,th))
    if direct:
        qp=sum((pval(P,t)**2-pval(P,th)**2)/((t-th)*k) for t,k in zip(K,dx))
        pf=sum(1/((th-t)*k) for t,k in zip(K,dx))
        assert qp==0 and pf==1/pval(K,th)
        G=(pval(P,th)**2*pf-qp)/(m4*g**3)
    else:
        G=-sum(w*r**3 for w,r in zip(ws,v))
    assert G==expected
    A=list(map(F,[0,-2,1,7]))
    bt=[G/pval([q for q in A if q!=a],a) for a in A]
    assert [sum(b*a**k for a,b in zip(A,bt)) for k in range(4)]==[0,0,0,G]
    n+=1
assert n==12
print("12 independent exact rational residue controls: raw shared-block cubic mass and four signed weights.")
