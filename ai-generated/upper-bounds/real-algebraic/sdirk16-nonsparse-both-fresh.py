#!/usr/bin/env python3
"""Tap-free third-live filter when neither endpoint is a distinguished label."""
from pathlib import Path
from runpy import run_path

assert __debug__
base=Path(__file__).resolve().parent
prior=run_path(str(base/"sdirk16-nonsparse-terminal.py"))
seal=prior["prior"]
Ball,one,zero,sep=map(prior.__getitem__,("Ball","one","zero","sep"))
peval,hull,m,fresh_last_penul=map(seal.__getitem__,("peval","hull","m","fresh_last_penul"))
def M(p):
    assert len(p)<=len(m)
    return sum(a*b for a,b in zip(m,p))
def J(p):
    return [zero]+[a/(i+1) for i,a in enumerate(p)]
def mu(p,x):
    return peval(J(p),x)-peval(p,x)
def margin(t):
    sep(t)
    return min(abs(t.lo),abs(t.hi))

second=third=0
low_second,low_third=None,None
for a in prior["roots2"]:
    for b,T in prior["fresh"]:
        tau=fresh_last_penul(one,b,T)
        fixed=[one,a,b,T,tau]
        B5=hull(fixed)
        w=M([zero]+B5)/sep(M(B5))
        clocks=fixed+[w]
        for i,x in enumerate(clocks):
            for t in clocks[:i]:sep(x-t)
        Q=hull([one,b])
        A0,B0=J([zero]+Q),J(Q)
        for y,z in ((a,w),(w,a)):
            K=hull([y,one,b])
            JK=J(K)
            Ds=[sep(M(hull([t for t in clocks if t is not x])))for x in (y,z)]
            Dy,Dz=Ds
            qy,qz=peval(Q,y),peval(Q,z)
            ls=[(-(b)/(one-b),one/(one-b)),(-one/(b-one),one/(b-one))]
            ell_y,ell_z=[[peval(l,t)for l in ls]for t in (y,z)]
            E0=-Dy*qz*mu(K,y)+Dz*qy*mu(K,z)
            E1,Eb=[(qz*u-qy*v)*peval(JK,r)
                   for u,v,r in zip(ell_y,ell_z,(one,b))]
            sites=[y,z,one,b]
            cls=[hull(sites[:i]+sites[i+1:])for i in range(4)]
            Ds_c=[sep(peval(l,t))for l,t in zip(cls,sites)]
            for r in (one,b):
                # r as second live: the first tap sees K=0 at y.
                delta=margin(peval(A0,r)-y*peval(B0,r))
                low_second=delta if low_second is None else min(low_second,delta)
                second+=1

                # r as third live: use cubic Lagrange coefficients of mu_r.
                cy,cz,c1,cb=[mu(l,r)/d for l,d in zip(cls,Ds_c)]
                d1,db=[cy*u*Dz+cz*v*Dy for u,v in zip(ell_y,ell_z)]
                gate=E0*d1*db-(E1*c1*db+Eb*cb*d1)*Dy*Dz
                delta=margin(gate)
                low_third=delta if low_third is None else min(low_third,delta)
                third+=1
assert (second,third)==(48,48)
print("Both endpoints nonlabelled: 48 second-root and 48 third-root exclusions.")
print("Interval lower bounds:",low_second*10**12//Ball.unit,low_third*10**12//Ball.unit,
      "in units of 1e-12.")
