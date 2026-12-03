#!/usr/bin/env python3
"""Rational symbolic fixtures for the two degree-six correction cancellations."""
from fractions import Fraction as Q
from math import prod
from sys import argv
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
def trim(a):
    a=list(a)
    while a and not a[-1]:a.pop()
    return a
def add(a,b):
    c=[Q(0)]*max(len(a),len(b))
    for i,x in enumerate(a):c[i]+=x
    for i,x in enumerate(b):c[i]+=x
    return trim(c)
def sc(a,c):return trim(x*c for x in a)
def sub(a,b):return add(a,sc(b,-1))
def mul(a,b):
    if not a or not b:return []
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return trim(c)
def ev(a,x):
    z=Q(0)
    for v in reversed(a):z=z*x+v
    return z
def intg(a):return [Q(0)]+[v/Q(i+1) for i,v in enumerate(a)]
def hull(u):
    a=[Q(1)]
    for v in u:a=mul(a,[-v,Q(1)])
    return a
def qr(a,b):
    a=list(a);c=[Q(0)]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        j=len(a)-len(b);c[j]=a[-1]/b[-1]
        a=sub(a,[Q(0)]*j+sc(b,c[j]))
    return trim(c),a
def itr(z,w):
    if not direct:
        ans=[]
        for i,u in enumerate(z):
            q=hull(z[:i]+z[i+1:])
            ans=add(ans,sc(q,w[i]/ev(q,u)))
        return ans
    n=len(z);a=[[x**j for j in range(n)]+[v] for x,v in zip(z,w)]
    for j in range(n):
        k=next(i for i in range(j,n) if a[i][j])
        a[j],a[k]=a[k],a[j];d=a[j][j];a[j]=[x/d for x in a[j]]
        for i in range(n):
            if i!=j:
                s=a[i][j];a[i]=[x-s*y for x,y in zip(a[i],a[j])]
    t=trim(row[-1] for row in a)
    assert [ev(t,x) for x in z]==w
    return t
I2=lambda a:intg(intg(a))
for ts in ([1,2,3,4,5],[-2,3,4,5,1],[2,1,-1,-5,3]):
    nodes=list(map(Q,ts))
    H5=hull(nodes);p6=[Q(0)]+H5
    y=nodes[-1]; p5=[Q(0)]+hull(nodes[:-1])
    W5=[Q(0)]*5+[Q(1)];W4=sub(W5,p5);j=Q(1)
    S5=add([Q(0)]+W4,sc(p5,y*j))
    assert len(W4)<=5 and len(S5)<=6 and len(W5)==6
    assert S5==sub([Q(0)]+W5,sc(p6,j))
    rhos=[ev(W5,x) for x in nodes]
    g=[ev(intg(S5),x)/r for x,r in zip(nodes,rhos)]
    b1=itr(nodes,g);b2=itr(nodes,[x*v for x,v in zip(nodes,g)])
    den=[prod(x-z for z in nodes if z!=x) for x in nodes]
    L0=sum(v/d for v,d in zip(g,den));L1=sum(x*v/d for x,v,d in zip(nodes,g,den))
    assert L0==(b1[4] if len(b1)>4 else 0) and L1==(b2[4] if len(b2)>4 else 0)
    ell=[L1,-L0];assert any(ell) and all(ev(ell,x) for x in nodes)
    F=sub(mul(ell,W5),sc([Q(0)]+H5,ell[1]));assert len(F)<=6
    fit=lambda S:itr(nodes,[ev(ell,x)*ev(S,x)/r for x,r in zip(nodes,rhos)])
    Gamma=fit(intg(W5));U5=fit(intg(S5));V6=fit(intg(p6));J2=fit(I2(W5));Jx=fit(I2(S5))
    Vx=fit(intg([Q(0)]+W5));Vxx=fit(intg([Q(0)]+S5))
    assert len(Gamma)<=4 and len(U5)<=4
    assert Vx==sub([Q(0)]+Gamma,J2)
    assert U5==sub(Vx,sc(V6,j))
    assert Vxx==sub([Q(0)]+U5,Jx)
    for S,V,q0 in ((S5,U5,1),(p6,V6,1),(S5,Jx,2)):
        value=lambda x:ev(intg(S) if q0==1 else I2(S),x)
        t=sum(-H5[0]*ev(ell,x)*value(x)/(x*r*d) for x,r,d in zip(nodes,rhos,den))
        assert t==ev(V,Q(0))
    for S,J in ((W5,J2),(S5,Jx)):
        ff,er=qr(sub(mul(mul(ell,ell),I2(S)),mul(F,J)),H5)
        assert not er and len(ff)<=5
    G1=sub(mul(mul(ell,ell),intg(W5)),mul(F,Gamma))
    G2=sub(mul(mul(ell,ell),intg(p6)),mul(F,V6))
    q,er=qr(add(mul(mul(ell,p6),G1),mul(sub(F,mul(ell,W5)),G2)),mul(H5,H5))
    assert not er and len(q)<=6
    for x in (Q(9,7),Q(-8,9)):
        l=ev(ell,x);rho=ev(F,x)/l
        m=(rho-ev(W5,x))/ev(p6,x)
        c=l*ev(intg(p6),x)-rho*ev(V6,x)
        E0=l*ev(intg(W5),x)-rho*ev(Gamma,x)+m*c
        E1=l*ev(intg([Q(0)]+W5),x)-rho*ev(Vx,x)+x*m*c
        E2=l*ev(intg([Q(0)]+S5),x)-rho*ev(Vxx,x)+(x*j+x*x*m)*c
        assert E1-x*E0==-(l*ev(I2(W5),x)-rho*ev(J2,x))
        assert E2-x*E1==-(l*ev(I2(S5),x)-rho*ev(Jx,x))
print("Three independent rational interpolation fixtures: true cubic fifth model, post-fifth intercepts, and degree-six quintic/quartic/quartic bounds.")
