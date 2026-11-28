#!/usr/bin/env python3
"""Eight-label F=0, exact mixed (2 D, 1 D) literal prefix census."""
from itertools import permutations
from sympy import QQ, sqrt
from sympy.polys.fields import field

K = QQ.algebraic_field(sqrt(15))
cK = K.convert(sqrt(15)/5)
zK, oK = K.zero, K.one
KF, v = field("v", K)
KR = KF.ring
z, one = KF.zero, KF.one

def phase(star):
    return (0,1,-1 if star else 2), (1,1,3 if star else 1)

def measured(u,star):
    """Three actual normalized defects and their nonvanishing phase guards."""
    kap=1+2*u-u*u
    if star:
        guards=(u,u-1,u-2,kap)
        q=kap
    else:
        den=-2+u+4*u*u-u**3
        if not den:
            return None
        r=2*u*(3*u-2)/den
        q=1+4*u-4*u*u+2*r*u
        guards=(u,3*u-2,den,kap,q)
    if not all(guards):
        return None
    return ((one/2,kap/2,q/2),guards)

def forward(missing):
    D=tuple(q for q in (zK,cK,-cK) if q!=missing)
    for roles in permutations((*D,None)):
        fixed=[(i,b) for i,b in enumerate(roles) if b is not None]
        for star in (False,True):
            aa,bb=phase(star)
            (i,b),(j,d)=fixed
            fi,fj=oK+b,oK+d
            det=aa[i]*fj-aa[j]*fi
            assert det
            m=oK*(aa[i]*bb[j]-aa[j]*bb[i])/det
            u=(fi*bb[j]-fj*bb[i])/det
            if not m:
                continue
            p=measured(KF(u),star)
            if p is None:
                continue
            gs,_=p
            ts=[KF(oK*bb[i]+aa[i]*u-m) for i in range(3)]
            si=roles.index(None)
            if any(not (ts[si]-KF(b*m)) for b in (zK,cK,-cK)):
                continue
            assert all(not (ts[i]-KF(b*m)) for i,b in fixed)
            yield KF(m),ts,gs,si,dict((b,i) for i,b in fixed),(roles,star)

def L4(t,m):
    return t**4-6*m*m*t*t/7+3*m**4/35

def interpolate(xs, ys):
    """Coefficients in increasing degree, by exact Lagrange interpolation."""
    n=len(xs)
    ans=[z]*n
    for i,(xi,yi) in enumerate(zip(xs,ys)):
        p=[yi]
        for j,xj in enumerate(xs):
            if j == i:
                continue
            inv=one/(xi-xj)
            n0=len(p)
            pp=[z]*(n0+1)
            for k,ck in enumerate(p):
                pp[k]-=ck*xj*inv
                pp[k+1]+=ck*inv
            p=pp
        ans=[x+y for x,y in zip(ans,p)]
    return ans

def evaluate(poly,t):
    val=z
    for h in reversed(poly):
        val=val*t+h
    return val

def strip(P,factors):
    if not P:
        return P
    for g in factors:
        while P.degree()>0:
            h=P.gcd(g)
            if h.degree()==0:
                break
            P=P.exquo(h)
    return P.monic()

def audit_denominators(guards,vals):
    gn=[q.numer for q in guards]
    assert all(gn)
    for q in vals:
        assert strip(q.denom,gn).degree()==0

def trace(m,a,rho,M,A):
    return ((4-m)*M[1]+10*a*(1-m/9)*evaluate(M,rho)/m
              -35*((6-m)*A[0]+m*m*(6-5*m/3)*A[2])/(12*m**4))

def certify(m,a,ts,gs,si,share,gd,rt,rg):
    """Here rt,rg list rear singleton observations only; gd is the shared D read."""
    rho=a*m
    J=-L4(ts[share],m)/(gs[share]*gd)    # J = B lambda
    M=interpolate(rt,[(t-rho)/g for t,g in zip(rt,rg)]) # lambda*M
    lam=evaluate(M,ts[si])*gs[si]/(ts[si]-rho)
    # Physical and graph guards, not extra branch assumptions.
    guards=(lam,gs[share]-lam*gd,M[1],evaluate(M,rho))
    A=interpolate(ts,[lam*L4(t,m)/g-J*g for t,g in zip(ts,gs)])  # lambda*A2
    rows=[evaluate(A,t)-L4(t,m)/g+J*lam*g for t,g in zip(rt,rg)]
    rows.append(trace(m,a,rho,M,A))
    return guards,rows,(*M,*A,J,lam)

for a0 in (zK,cK):
    name="central" if not a0 else "noncentral"
    a=KF(a0)
    D=tuple(q for q in (zK,cK,-cK) if q!=a0)
    # Counts: admissible forward prefixes, finite rear frames, finite survivors,
    # free D-first arithmetic frames, free genuine guard failures, free survivors.
    census=[0]*6
    for m,ts,gs,si,fd,label in forward(a0):
        census[0]+=1
        rh=a*m
        for b in D:
            share=fd[b]
            for j in range(3):
                for star in (False,True):
                    aa,bb=phase(star)
                    free=(j==0)
                    if free:
                        if star or (1-KF(b))*m-1:
                            continue  # two later S in a star would have equal defects
                        u=v
                    else:
                        u=((1-KF(b))*m-bb[j])/aa[j]
                    data=measured(u,star)
                    if data is None:
                        continue
                    arr,phase_guards=data
                    rt=[m-(aa[k]*u+bb[k]) for k in range(3) if j!=k]
                    rg=[arr[k] for k in range(3) if j!=k]
                    assert not (m-(aa[j]*u+bb[j])-KF(b)*m)
                    role_guards=tuple(t-KF(d)*m for t in rt for d in (zK,cK,-cK))
                    role_guards+=tuple(t-ts[si] for t in rt)+(rt[1]-rt[0],)
                    if not all(role_guards):
                        continue
                    census[3 if free else 1]+=1
                    real,rows,vals=certify(m,a,ts,gs,si,share,arr[j],rt,rg)
                    if not all(real):
                        if free:
                            census[4]+=1
                        continue
                    if not free:
                        if not any(rows):
                            print("FINITE SURVIVOR", name,label,b,j,star,vals,flush=True)
                            census[2]+=1
                        continue
                    g0=(*phase_guards,*role_guards)
                    audit_denominators(g0,(*real,*rows,*vals))
                    P=KR.zero
                    for q in rows:
                        if q:
                            P=P.gcd(q.numer) if P else q.numer
                    if not P:
                        print("ALL THREE ROWS ZERO",name,label,b,flush=True)
                        census[5]+=1
                        continue
                    keep = strip(P,[q.numer for q in (*g0,*real)])
                    print("free",name,"raw",P.degree(),"genuine",keep.degree(),flush=True)
                    if keep.degree()>0:
                        print("FREE SURVIVOR",name,label,b,keep,flush=True)
                        census[5]+=1
    print("census",name,census,flush=True)
    assert census[2]==census[5]==0
