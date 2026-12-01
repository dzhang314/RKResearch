#!/usr/bin/env python3
"""Paid primitive guards and cubic-tail contacts, two independent backends."""
from itertools import combinations, permutations
from math import isqrt,lcm
import sys

D=[1,-27,225,-825,1485,-1287,429]
L=[-1,56,-756,4200,-11550,16632,-12012,3432]
P=(1237,1361,202751,202987)
assert [(k+1)*L[k+1] for k in range(7)] == [56*c for c in D]

def ev(f,a,p):
    z=0
    for c in reversed(f): z=(z*a+c)%p
    return z

def cut(f,a,p):
    q=[0]*(len(f)-1)
    q[-1]=f[-1]%p
    for i in range(len(q)-2,-1,-1): q[i]=(f[i+1]+a*q[i+1])%p
    assert (f[0]+a*q[0])%p==0
    return q

def integ(f,a,p):
    return sum(c*pow(a,i+2,p)*pow(i+2,-1,p) for i,c in enumerate(f))%p

def ad(a,b,p):
    c=[0]*max(len(a),len(b))
    for i,x in enumerate(a): c[i]=(c[i]+x)%p
    for i,x in enumerate(b): c[i]=(c[i]+x)%p
    while c and c[-1]==0: c.pop()
    return c

def pr(a,b,p):
    if not a or not b:return []
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]=(c[i+j]+x*y)%p
    while c and c[-1]==0: c.pop()
    return c

def sc(a,b,p):
    return ad([x*b for x in a],[],p)

def shift(a,p):
    c=[]
    for t in reversed(a): c=ad(pr(c,[1,-1],p),[t],p)
    return c

def interp(x,y,p):
    c=[]
    for i,a in enumerate(x):
        q=[1]
        for z in x:
            if z!=a: q=pr(q,[-z,1],p)
        c=ad(c,sc(q,y[i]*pow(ev(q,a,p),-1,p),p),p)
    assert [ev(c,a,p) for a in x]==[t%p for t in y]
    return c

def rem(a,b,p):
    a=a[:]
    while len(a)>=len(b):
        a=ad(a,[0]*(len(a)-len(b))+sc(b,-a[-1]*pow(b[-1],-1,p),p),p)
    return a

def norm(f,g,p):
    n=len(g)-1
    columns=[]
    for i in range(n):
        r=rem([0]*i+f,g,p)
        columns.append(r+[0]*(n-len(r)))
    a=[list(row) for row in zip(*columns)]
    det=1
    for i in range(n):
        k=next((j for j in range(i,n) if a[j][i]),None)
        if k is None:return 0
        if k!=i: a[k],a[i]=a[i],a[k];det=-det
        z=a[i][i]; det=det*z%p
        for j in range(i+1,n):
            s=a[j][i]*pow(z,-1,p)
            a[j]=[(x-s*y)%p for x,y in zip(a[j],a[i])]
    return det%p

def third(x,y,z):
    return z*(x*x+y*y-4*x*y)+x*y*(x+y)

def contacts(g,u,p):
    # g is the true monic reflected cubic. y encodes the unselected
    # root for the last two classes and the third root in the all-tail class.
    assert len(g)==4 and g[-1]==1
    s1,s2=-g[2]%p,g[1]
    t=[s1,-1]
    xy=[s2,-s1,1]
    diff=ad(pr(t,t,p),sc(xy,-6,p),p)
    alld=ad(pr([0,1],diff,p),pr(xy,t,p),p)
    extra3=ad(sc(diff,u,p),pr(xy,t,p),p)
    k=ad(sc(t,u**2,p),sc(xy,-5*u,p),p)
    ell=ad(sc(t,u,p),xy,p)
    extra12=ad(ad(pr(k,k,p),pr(pr(k,ell,p),t,p),p),pr(pr(ell,ell,p),xy,p),p)
    return (norm(alld,g,p),norm(extra3,g,p),norm(extra12,g,p))

def flint_contacts(g,u,p):
    from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
    R=fmpz_mod_poly_ctx(p)
    pol=R(g)
    q0,fac=pol.factor()
    check=R([int(q0)])
    for f,k in fac:
        assert f.is_irreducible() and k==1
        check*=f
    assert check==pol and sum(f.degree() for f,k in fac)==3
    F=fq_default_ctx(p,lcm(*(f.degree() for f,k in fac)))
    S=fq_default_poly_ctx(F)
    hf=S(g)
    c,fac=hf.factor()
    check=S([c]); ys=[]
    for f,k in fac:
        assert f.degree()==1 and k==1
        check*=f
        ys.append(-f[0]/f[1])
    assert check==hf and len(ys)==3
    assert all(not (a-b).is_zero() for a,b in combinations(ys,2))
    assert all(not a.is_zero() and not (a-F(u)).is_zero() for a in ys)
    vals=[]
    for tests in ([third(x,y,z) for x,y in combinations(ys,2) for z in ys if z not in (x,y)],
                  [third(x,y,F(u)) for x,y in combinations(ys,2)],
                  [third(F(u),x,y) for x,y in permutations(ys,2)]):
        prod=F(1)
        for a in tests: prod*=a
        vals.append(prod)
    return tuple(vals),F

assert len(sys.argv)<=2
backend=sys.argv[1] if len(sys.argv)>1 else "stdlib"
assert backend in {"stdlib","both"}
for p in P:
    assert all(p%d for d in range(2,isqrt(p)+1)) and 429%p
    roots=[a for a in range(p) if ev(D,a,p)==0]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    hull=pr(D,[0,-1,1],p)
    prod=[1]*8; diagonal=1; success=0; fails=[]
    for a in roots:
        pa=cut(D,a,p)
        diagonal=diagonal*integ(pa,a,p)%p
        fixed=[b for b in roots if b!=a]
        trs={b:integ(pa,b,p) for b in fixed}
        assert all(trs.values())
        for v in trs.values():prod[0]=prod[0]*v%p
        val={}
        for b in fixed:
            card=cut(hull,b,p)
            wt=sum(t*pow(i+1,-1,p) for i,t in enumerate(card))*pow(ev(card,b,p),-1,p)%p
            assert wt and wt*56*ev(L,b,p)**2%p==1
            val[b]=pow(wt*ev(cut(pa,b,p),b,p)*trs[b],-1,p)
        for theta in fixed:
            # W3 interpolates W4 of the regular chart on the four
            # shared evaluation labels. Those values equal the desired
            # quartic residues after dividing by x−theta.
            sub=[b for b in fixed if b!=theta]
            w=interp(sub,[val[b] for b in sub],p)
            if len(w)!=4:
                fails.append((a,theta,"degree"));continue
            g=shift(w,p)
            g=sc(g,pow(g[-1],-1,p),p)
            derv=[i*g[i]%p for i in range(1,4)]
            u=(1-theta)%p
            guards=(w[-1],ev(g,0,p),ev(g,u,p),norm(derv,g,p))
            if not all(guards):
                fails.append((a,theta,"guard"));continue
            tests=contacts(g,u,p)
            if backend=="both":
                vals,F=flint_contacts(g,u,p)
                assert all(z==F(t) for z,t in zip(vals,tests))
            if not all(tests):
                fails.append((a,theta,"contact"));continue
            for i,v in enumerate(guards+tests,1): prod[i]=prod[i]*v%p
            success+=1
    assert diagonal and success==30 and not fails and all(prod)
    print(p,"diagonal6",diagonal,"primitive30 and full cubic-tail guards/products",prod,"successful",success,"failed",fails)
