#!/usr/bin/env python3
"""Independent rational checks for the terminal and low-prefix adapters."""
from fractions import Fraction as Q
from itertools import product
from sys import argv
assert len(argv)==2 and argv[1] in ('fast','direct')
direct=argv[1]=='direct'
def ev(f,x):
    a=Q(0)
    for v in reversed(f): a=a*x+v
    return a
def mul(a,b):
    v=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): v[i+j]+=x*y
    return tuple(v)
def add(a,b):
    return tuple((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
                 for i in range(max(len(a),len(b))))
def scale(a,c): return tuple(c*x for x in a)
def hull(xs):
    f=(Q(1),)
    for x in xs: f=mul(f,(-x,Q(1)))
    return f
def integral(a,x):
    return sum(Q(v)*Q(x)**(i+1)/(i+1) for i,v in enumerate(a))
def solve(rows):
    m=[list(map(Q,r)) for r in rows]; n=len(m)
    for i in range(n):
        j=next(j for j in range(i,n) if m[j][i])
        m[i],m[j]=m[j],m[i]
        k=m[i][i]; m[i]=[x/k for x in m[i]]
        for j in range(n):
            if i!=j:
                k=m[j][i]
                m[j]=[y-k*x for x,y in zip(m[i],m[j])]
    return tuple(r[-1] for r in m)
def divide_monic_linear(a,root,lead):
    a=list(a); q=[Q(0)]*(len(a)-1)
    for i in range(len(a)-1,0,-1):
        q[i-1]=a[i]/lead
        a[i-1]+=root*a[i]
    assert not a[0]
    return tuple(q)

roots=tuple(Q(i,7) for i in range(1,7))
cases=0
for rho,theta in product(roots,repeat=2):
    if rho==theta: continue
    W0=hull(tuple(t for t in roots if t not in (rho,theta)))
    P5=mul((-theta,1),W0)
    P=(0,)+P5
    D=hull(roots); D=scale(D,1/ev(D,1))
    for x in (0,rho,theta,Q(9,8)):
        j=lambda a:integral(a,1)-integral(a,x)
        if direct:
            b=add(P,scale(D,-ev(P,1)))
            a=j(b)
        else:
            a=j(P)-ev(P,1)*j(D)
        assert a==rho/(1-rho)*j(mul((1,-1),P5))
        cases+=1
print("terminal-corrected scalar primitive checks",cases)

W0=hull(tuple(Q(t) for t in (1,2,3,4)))
cases=0; zero=0
for theta,u,l,v,Z in product(
    (Q(5),Q(6)),[(Q(2),),(Q(-7),Q(1)),(Q(-9),Q(2))],
    (Q(0),Q(1),Q(2)),(Q(1),Q(-2),Q(3)),
    [(Q(1),),hull((5,)),hull((7,8)),hull((0,7,8,9,10))]):
    ut=ev(u,theta); f=theta*ev(W0,theta)
    if not ut or len(u)==2 and not ev(W0,-u[0]/u[1]):
        continue
    W=-f/ut; Kap=1-l*W/v
    if not Kap: continue
    if direct:
        a=[]
        for j in range(6):
            row=[u[j-i] if 0<=j-i<len(u) else 0 for i in range(5)]
            row += [-W0[j-i] if 0<=j-i<len(W0) else 0 for i in range(2)]
            a.append(row+[Z[j] if j<len(Z) else 0])
        a.append([l*theta**(j+1) for j in range(5)]+[v,v*theta,0])
        rr=solve(a); r,Qf=rr[:5],rr[5:]
    else:
        qt=-l*theta*ev(Z,theta)/(v*ut*Kap)
        if len(u)==2:
            root=-u[0]/u[1]; qa=-ev(Z,root)/ev(W0,root)
            m=(qt-qa)/(theta-root)
            Qf=(qt-m*theta,m)
            r=divide_monic_linear(add(Z,mul(W0,Qf)),root,u[1])
        else:
            m=-(Z[5] if len(Z)>5 else 0)
            Qf=(qt-m*theta,m)
            r=scale(add(Z,mul(W0,Qf)),1/u[0])
    eq=add(add(mul(u,r),scale(mul(W0,Qf),-1)),scale(Z,-1))
    assert not any(eq) and not any(r[5:])
    assert l*theta*ev(r,theta)+v*ev(Qf,theta)==0
    assert theta*ev(r,theta)==theta*ev(Z,theta)/(ut*Kap)
    for t in (1,2,3,4):
        assert t*ev(r,t)==t*ev(Z,t)/ev(u,t)
    cases+=1; zero+=not l
print("prefix adapter checks, zero early weighted sums",cases,zero)
