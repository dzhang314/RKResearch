#!/usr/bin/env python3
"""Exact both-ends 2D+1S frame over Q(sqrt(15))."""
from itertools import permutations
from sympy import QQ, sqrt

K=QQ.algebraic_field(sqrt(15))
c=K.convert(sqrt(15)/5)
half=K.one/2
one,zero=K.one,K.zero

def quad(t,m):
    return t**4-6*m*m*t*t/7+3*m**4/35

def prefixes(missing,side):
    D=tuple(q for q in (zero,c,-c) if q!=missing)
    for label_order in permutations((*D,None)):
        ds=[(i,b) for i,b in enumerate(label_order) if b is not None]
        j=label_order.index(None)
        for star in (False,True):
            aa=(0,1,-1 if star else 2)
            bb=(1,1,3 if star else 1)
            (i,b),(k,d)=ds
            ai,ak,bi,bk=aa[i],aa[k],bb[i],bb[k]
            fi,fk=one+side*b,one+side*d
            det=ai*fk-ak*fi
            assert det
            m=one*(ai*bk-ak*bi)/det
            u=(fi*bk-fk*bi)/det
            if not m or not u:
                continue
            kap=1+2*u-u*u
            if star:
                if u==one or u==2*one:
                    continue
                q=kap
            else:
                den=-2+u+4*u*u-u**3
                if not den or 3*u==2*one:
                    continue
                r=2*u*(3*u-2)/den
                q=1+4*u-4*u*u+2*r*u
            if not kap or not q:
                continue
            defects=(half,kap/2,q/2)
            singleton=side*(bb[j]+aa[j]*u-m)
            if singleton in (zero,c*m,-c*m):
                continue
            yield (m,singleton,defects[j],dict((b,defects[i]) for i,b in ds),
                   (label_order,star))

def poly_value(deg, xs, ys, t):
    p=zero
    for i in range(deg+1):
        pi=ys[i]
        for j in range(deg+1):
            if i!=j:
                pi=pi*(t-xs[j])/(xs[i]-xs[j])
        p+=pi
    return p

def top(xs,ys):
    p=zero
    for i,x in enumerate(xs):
        v=ys[i]
        for j,y in enumerate(xs):
            if i!=j:
                v=v/(x-y)
        p+=v
    return p

for a in (zero,c):
    Fs=list(prefixes(a,1))
    Rs=list(prefixes(a,-1))
    D=tuple(q for q in (zero,c,-c) if q!=a)
    counts=[len(Fs),len(Rs),0,0,0,0]
    for m,s,g,front,fkind in Fs:
        for n,t,h,rear,rkind in Rs:
            if n!=m or s==t:
                continue
            counts[2]+=1
            x,y=(d*m for d in D)
            P0,P1=(-quad(d*m,m)/(front[d]*rear[d]) for d in D)
            if P0!=P1:
                continue
            counts[3]+=1
            P=P0
            rho=a*m
            # Values of lambda * A2, first constant then lambda coefficient.
            vals=[(-P*front[d],-P*rear[d]) for d in D]
            vals.extend(((-P*g,quad(s,m)/g),(quad(t,m)/h,-P*h)))
            xs=(x,y,s,t)
            def A_eval(j,z):
                return poly_value(2,xs,[v[j] for v in vals],z)
            def tr(j):
                M=[(zero,(s-rho)/g),((t-rho)/h,zero)]
                MP=top((s,t),[v[j] for v in M])
                MR=poly_value(1,(s,t),[v[j] for v in M],rho)
                A0=A_eval(j,zero)
                A2=top(xs[:3],[v[j] for v in vals])
                return ((4-m)*MP+10*a*(1-m/9)*MR/m
                        -35*((6-m)*A0+m*m*(6-5*m/3)*A2)/(12*m**4))
            rows=((vals[3][0]-A_eval(0,t),vals[3][1]-A_eval(1,t)),(tr(0),tr(1)))
            lams=[-q/r for q,r in rows if r]
            if lams:
                lam=lams[0]
                if not lam or any(q+r*lam for q,r in rows):
                    continue
                counts[4]+=1
                if any(front[d]==lam*rear[d] for d in D):
                    continue
                if not top((s,t),(lam*(s-rho)/g,(t-rho)/h)):
                    continue
                if not poly_value(1,(s,t),(lam*(s-rho)/g,(t-rho)/h),rho):
                    continue
                print('SURVIVOR:', fkind,rkind,m,lam)
                counts[5]+=1
            elif not any(q for q,r in rows):
                print('RANK-ZERO SURVIVOR:', fkind,rkind,m)
                counts[5]+=1
    print(('central' if not a else 'noncentral'),counts,flush=True)
    assert counts[5]==0
