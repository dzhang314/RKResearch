#!/usr/bin/env python3
"""Independent rational controls for the two true fourth exterior contacts."""
from fractions import Fraction as F
from itertools import product
from sys import argv

direct=argv[1]=='direct'
def pad(p,n):return list(p)+[F(0)]*(n-len(p))
def T(p):
    q=list(p)
    while len(q)>1 and q[-1]==0:q.pop()
    return tuple(q)
def C(*p):return tuple(map(F,p))
def add(p,q):
    n=max(len(p),len(q))
    return T(x+y for x,y in zip(pad(p,n),pad(q,n)))
def sc(p,x):return T(t*x for t in p)
def mul(p,q):
    a=[F(0)]*(len(p)+len(q)-1)
    for i,t in enumerate(p):
        for j,y in enumerate(q):a[i+j]+=t*y
    return T(a)
def h(*roots):
    p=C(1)
    for x in roots:p=mul(p,C(-x,1))
    return p
def J(p):return (F(0),)+tuple(c/(i+1) for i,c in enumerate(p))
def E(p,x):
    y=F(0)
    for t in p[::-1]:y=x*y+t
    return y
def inter(xs,ys,direct):
    if direct:
        Q=C(0)
        for a,A in zip(xs,ys):
            P=h(*(b for b in xs if a!=b))
            Q=add(Q,sc(P,A/E(P,a)))
        return Q
    # Newton interpolation with repeated difference updates on the data.
    q=C(0);P=C(1)
    for k,(a,A) in enumerate(zip(xs,ys)):
        q=add(q,sc(P,(A-E(q,a))/E(P,a)))
        P=mul(P,C(-a,1))
    return q
def remainder(p,q):
    while any(p) and len(p)>=len(q):
        pp=(F(0),)*(len(p)-len(q))+q
        p=add(p,sc(pp,-p[-1]/q[-1]))
    return p
def gcd(p,q):
    while any(q):p,q=q,remainder(p,q)
    return sc(p,1/p[-1]) if any(p) else p

triples=nonzero=zero=slope=0
for a,b in product(map(F,('-2','-1/3','1/6','1/3','2/3','1')),
                   map(F,('-3/2','-1/2','1/5','2/5','4/9','1','2'))):
    d=a*a+b*b-4*a*b
    if not d or a==b:continue
    c=-a*b*(a+b)/d
    if c in {0,a,b}:continue
    xs=(a,b,c)
    p4=h(0,a,b,c)
    phi=J(h(0,a,b)); psi=J(phi); chi=J(psi); B=J(J(p4))
    assert all(E(phi,x) for x in xs)
    ell=inter(xs,tuple(E(psi,x)/E(phi,x) for x in xs),direct)
    mu=inter(xs,tuple(E(chi,x)/E(phi,x) for x in xs),direct)
    eta=inter(xs,tuple(E(B,x)/E(phi,x) for x in xs),direct)
    assert len(ell)<=2 and len(mu)<=3 and len(eta)<=3
    assert mul(C(-c,1),ell)==add(eta,sc(mu,2))
    assert mul(C(-c,1),psi)==add(B,sc(chi,2))
    eps=ell[0]/(2*c)
    assert ell[0] and eps and add(psi,sc(mul(ell,phi),-1))==sc(mul(C(0,0,1),h(*xs)),eps)
    if len(ell)==2:
        X0=-ell[0]/ell[1]
        if X0 not in xs and X0!=0:slope+=1
    else:X0=F(0)
    for X in (*map(F,('-2','-1/2','1/2','3/5','1','3/2','2')),X0):
        if X in xs or X==0:continue
        fx,px=E(phi,X),E(p4,X)
        ps,el=E(psi,X),E(ell,X)
        P=C(ps,-el)                    # Ψ−fℓ
        s1=C(E(chi,X),-E(mu,X))        # exact fourth head advance
        s2=C(E(B,X),-E(eta,X))         # independent fourth ordinary read
        assert add(s2,sc(s1,2))==sc(P,X-c)
        D=C(-fx,1)
        G=add(mul(add(C(px),sc(D,-1)),P),sc(mul(D,D),c-X))
        assert add(G,sc(mul(add(C(px),sc(D,-1)),P),-1))==sc(mul(D,D),c-X)
        # Common f-root of the two true reads and the degree-four contact
        # is impossible even at an affine slope root.
        assert gcd(gcd(s1,s2),G)==C(1)
        for f,Ai in ((F(2,3),F(-3,5)),(F(-1,2),F(4,7))):
            local=(F(0),F(0),F(0),F(0),fx-f)
            row=(F(19,3),F(-1,9),F(2,7),F(3,4),Ai)
            y=(F(0),a,b,c,X)
            first=X*sum(t*v for t,v in zip(row,local))
            second=sum(t*v*p for t,v,p in zip(row,local,y))
            assert first==second
        nonzero+=1
    assert E(phi,0)==E(psi,0)==E(chi,0)==E(B,0)==0
    assert add(C(0,-E(eta,0)),sc(C(0,-E(mu,0)),2))==C(0,c*ell[0])
    zero+=1
    triples+=1
print(f"exact distinct three-debut primitive and dual quadratic fits = {triples}")
print(f"nonzero true fourth clock commutator/gcd controls = {nonzero}, affine slope roots {slope}")
print(f"inverse-zero exact exclusions, without exceptional root division = {zero}")
print("Entire exterior raw14 fork excluded in the stated chart. Earlier true shared returns and other charts untouched.")
