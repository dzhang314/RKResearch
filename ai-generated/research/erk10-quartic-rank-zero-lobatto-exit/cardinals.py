#!/usr/bin/env python3
from fractions import Fraction as F

def L(x): return 42*x**4-84*x**3+56*x*x-14*x+1
def pt(x): return F(x),F(x)
def add(A,B): return A[0]+B[0],A[1]+B[1]
def neg(A): return -A[1],-A[0]
def sub(A,B): return add(A,neg(B))
def mul(A,B):
    t=[u*v for u in A for v in B]
    return min(t),max(t)
def inv(A):
    assert A[0]*A[1]>0
    return 1/A[1],1/A[0]

raw=[(F(1,10),F(1,8)),(F(1,3),F(3,8)),(F(5,8),F(2,3)),(F(7,8),F(9,10))]
roots=[]
for lo,hi in raw:
    assert 0<lo<hi<1 and L(lo)*L(hi)<0
    for _ in range(70):
        m=(lo+hi)/2
        if L(m)==0:
            lo=hi=m
            break
        if L(lo)*L(m)<0: hi=m
        else: lo=m
    roots.append((lo,hi))
assert all(roots[i][1]<roots[i+1][0] for i in range(3))
nodes=[pt(0)]+roots
def cardinal_j_interval(target,j):
    coeff=[pt(1)]
    den=pt(1)
    for k,g in enumerate(nodes):
        if k==j: continue
        den=mul(den,sub(nodes[j],g))
        nex=[pt(0)]*(len(coeff)+1)
        for n,x in enumerate(coeff):
            nex[n]=sub(nex[n],mul(x,g))
            nex[n+1]=add(nex[n+1],x)
        coeff=nex
    x=pt(1)
    val=pt(0)
    for n,c in enumerate(coeff,1):
        x=mul(x,target)
        val=add(val,mul(mul(x,c),pt(F(1,n))))
    return mul(val,inv(den))

def outward(A):
    M=10**8
    return M*A[0]//1, -((-M*A[1])//1)
for y in roots:
    row=[cardinal_j_interval(y,j) for j in range(5)]
    assert all(x[0]*x[1]>0 for x in row)
    print("intervals / 10^8",*[outward(A) for A in row])

p=251
nodes=[0]+[i for i in range(p) if L(i)%p==0]
assert nodes==[0,15,94,158,237]
for y in nodes[1:]:
    out=[]
    for i,s in enumerate(nodes):
        c=[1]
        den=1
        for j,t in enumerate(nodes):
            if i==j: continue
            den=den*(s-t)%p
            w=[0]*(len(c)+1)
            for k,v in enumerate(c):
                w[k]=(w[k]-t*v)%p
                w[k+1]=(w[k+1]+v)%p
            c=w
        val=sum(v*pow(y,k+1,p)*pow(k+1,-1,p) for k,v in enumerate(c))
        out.append(val*pow(den,-1,p)%p)
    assert all(out)
    print("split251",y,*out)
