#!/usr/bin/env python3
"""Small exact algebra for the virtual-pole clean-sixth determinant."""
from fractions import Fraction as Q
from sys import argv
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
def ev(a,z):
    r=Q(0)
    for t in reversed(a):r=r*z+t
    return r
def mul(a,b):
    r=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):r[i+j]+=x*y
    return r
def solve(a,b):
    r=[list(x)+[z] for x,z in zip(a,b)];n=len(a)
    for j in range(n):
        i=next(i for i in range(j,n) if r[i][j])
        r[i],r[j]=r[j],r[i];d=r[j][j]
        r[j]=[x/d for x in r[j]]
        for i in range(n):
            if i!=j:
                d=r[i][j];r[i]=[u-d*v for u,v in zip(r[i],r[j])]
    return [t[-1] for t in r]
def divide(M,p):
    return [sum((M[j]*p**(j-i-1) for j in range(i+1,len(M))),Q(0))
            for i in range(len(M)-1)]
def det(m):
    a,b,c=m
    return sum(a[j]*(b[(j+1)%3]*c[(j+2)%3]-b[(j+2)%3]*c[(j+1)%3]) for j in range(3))
lam,tau=Q(1,13),Q(1,11)
B0=lambda M:sum(c/Q(i+1) for i,c in enumerate(M))-lam*sum(M)-tau*M[0]
B1=lambda M:sum(c/Q(i+2) for i,c in enumerate(M))-lam*sum(M)
F=[Q(-3),Q(2),Q(5),Q(-7),Q(-2),Q(1)]
n=0
for p,repeat in [(Q(0),True),(Q(1),False),(Q(-2),True),(Q(7,4),False)]:
    rr=[Q(-1,3),Q(2,7),Q(5,11),Q(13,17),Q(1) if repeat else Q(12,11)]
    P=[Q(1)];Q3=[Q(1)]
    for j,t in enumerate(rr):
        P=mul(P,[-t,1])
        if j<3:Q3=mul(Q3,[-t,1])
    a=Q(4,7)
    assert ev(P,p)!=0 and ev(F,p)!=0 and (ev(P,Q(1))==0)==repeat
    c=ev(F,p)/ev(P,p)
    U=divide([x-c*y for x,y in zip(F,P)],p)
    U=[x/a for x in U]
    Y=[ev(F,t)/(a*(t-p)) for t in rr]
    if direct:U=solve([[t**j for j in range(5)] for t in rr],Y)
    assert [ev(U,t) for t in rr]==Y
    if not direct:assert mul(U,[-a*p,a])==[x-c*y for x,y in zip(F,P)]
    B=B0 if p==0 else B1
    L=lambda x:ev(x,p)*B(divide(F,p))-ev(F,p)*B(divide(x,p))
    assert L(P)==a*ev(P,p)*B(U)
    f=[]
    for J in (B0,B1,L):f.append([J([Q(0)]*j+Q3) for j in range(3)])
    e,d=rr[3]+rr[4],rr[3]*rr[4]
    expected=[B0(P),B1(P),L(P)]
    assert [z[0]*d-z[1]*e+z[2] for z in f]==expected
    for j in range(3):
        x=[list(row) for row in f]
        for i in range(3):x[i][j]=expected[i]
        assert det(x)==det(f)*[d,-e,Q(1)][j]
    n+=1
print(f"Exact true-repeat/virtual-pole and three-coefficient determinant identities: {n} cases.")
