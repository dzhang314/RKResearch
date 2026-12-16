#!/usr/bin/env python3
"""Early-row cuts for a paid mean kernel on the third old SDIRK10 clock."""
from math import isqrt
from pathlib import Path
from runpy import run_path
from sys import argv

assert __debug__
base=Path(__file__).resolve().parent
p=run_path(str(base/"sdirk16-nonsparse-one-fresh.py"))
Ball,one,zero,add,scale,mul,peval,hull,M,JN,mu,sep,cover,margin,endpoint_fibers,onefresh_cases,defrow=[
 p[k]for k in ("Ball","one","zero","add","scale","mul","peval","hull","M","JN","mu",
                "sep","cover","margin","endpoint_fibers","onefresh_cases","defrow")]

def xp(a):
    return [-a,one]

def g2(a):
    return 2*a-one-a*a/2

def moments_with_free_factor(F):
    return [[M([zero]*(j+1)+F),-M([zero]*j+F)]for j in range(3)]

def det2(a,b,c,d):
    return add(mul(a,d),scale(mul(b,c),-1))

def fresh_penultimate(a,T):
    H=hull([one,a,T])
    m=[M([zero]*i+H)for i in range(4)]
    d=defrow(hull([one,a]),T)
    for i,j in ((0,1),(0,2),(1,2)):
        denom=m[i]*d[j]-m[j]*d[i]
        if not denom.contains0():
            return (m[i+1]*d[j]-m[j+1]*d[i])/denom
    raise AssertionError("fresh terminal normalization")

def second_labelled(a,r):
    Q=hull([one,a])
    y=peval(JN([zero]+Q),r)/sep(peval(JN(Q),r))
    sites=[y,one,a]
    cs=[]
    for j,t in enumerate(sites):
        C=hull(sites[:j]+sites[j+1:])
        cs.append(peval(mu(C),r)/sep(peval(C,t)))
    _,c1,ca=cs
    return c1*(y-one)/(2*(a-one))-ca*g2(a)*(y-a)/(one-a)

def rows(a,s,m0,m1,m2):
    # Theta_j and L_j on the dimension-two scalar hull.
    Q=hull([one,a])
    F0,F1=peval(mu([zero]+Q),s),peval(mu(Q),s)
    def theta(j):
        return add(scale(m0,F0*j),scale(m1,-F0-F1*j),scale(m2,F1))
    L1,La=[[peval(mu([zero]*j+xp(o)),s)for j in range(3)]for o in (a,one)]
    return F0,F1,theta(one),theta(a),L1,La

def roots(h,v):
    disc=h*h-4*v
    if disc.hi<0:return ()
    assert disc.lo>0
    d=Ball(isqrt(disc.lo*Ball.unit),isqrt(disc.hi*Ball.unit)+1)
    return (h-d)/2,(h+d)/2

def last_cut(a,y,z,theta,lambda_,Dy,Dz,*,scales=None):
    clock_hull=hull([one,a])
    K=hull([one,a,y])
    JK=JN(K)
    Qy,Qz=peval(clock_hull,y),peval(clock_hull,z)
    E0=-Dy*Qz*peval(mu(K),y)+Dz*Qy*peval(mu(K),z)
    l1=lambda x:(x-a)/(one-a)
    la=lambda x:(x-one)/(a-one)
    E1=(Qz*l1(y)-Qy*l1(z))*peval(JK,one)
    Ea=(Qz*la(y)-Qy*la(z))*peval(JK,a)
    if scales is None:
        scales=2*lambda_,lambda_/sep(g2(a))
    return E0+E1*scales[0]+Ea*scales[1]

def cards(a,y,z,other):
    clocks=[one,a,y,z]+other
    assert len(clocks)==6
    for i,x in enumerate(clocks):
        for t in clocks[:i]:sep(x-t)
    Dy=sep(M(hull([t for t in clocks if t is not y])))
    Dz=sep(M(hull([t for t in clocks if t is not z])))
    return Dy,Dz

def both_fresh(a,T,tau,s):
    G=hull([one,a,T,tau])
    m0,m1,m2=[M([zero]*j+G)for j in range(3)]
    sep(m0)
    _,_,Theta1,Thetaa,L1,La=rows(a,s,[m0],[m1],[m2])
    th1,tha=Theta1[0],Thetaa[0]
    def scalar_sub(L):
        return [L[2]-L[0]*m2/m0,L[0]*m1/m0-L[1]]
    L1,La=scalar_sub(L1),scalar_sub(La)
    ratio=add(scale(La,g2(a)*th1),scale(L1,-tha/2))
    h=-ratio[0]/sep(ratio[1])
    pair=roots(h,(m1*h-m2)/m0)
    cuts=[]
    if pair:
        for y,z in (pair,pair[::-1]):
            Dy,Dz=cards(a,y,z,[T,tau])
            lambda_=-peval(L1,h)*Dy*Dz/(2*sep(th1))
            cuts.append(last_cut(a,y,z,th1,lambda_,Dy,Dz))
    return cuts

def one_fresh_third(a,T,tau,r,s,e,Rr):
    G=hull([one,a,e])
    m0,m1,m2=moments_with_free_factor(G)
    F0,F1,Th1,Tha,L1,La=rows(a,s,m0,m1,m2)
    l0,l1,l2=[add(scale(Th1,g2(a)*x),scale(Tha,-y/2))for x,y in zip(La,L1)]
    d=det2(m0,m1,l0,l1)
    hn=det2(m0,m2,l0,l2)
    pn=det2(m1,m2,l1,l2)

    gamma=moments_with_free_factor(hull([s,e]))
    gfac=(r-s)*(r-e)/Rr
    gamma=[add(v,scale([r,-one],-gfac*r**i))for i,v in enumerate(gamma)]
    Lr,Theta=(L1,Th1) if r is one else (La,Tha)
    P=add(scale(mul(m0,m0),F0),scale(mul(m0,m1),-F1),
          mul(Theta,gamma[0]),scale(det2(m1,m0,m2,m1),Lr[0]))
    assert len(d)==len(P)==3
    singular=[max(margin(peval(hn,w)),margin(peval(pn,w)))for w in cover(d,100)]
    assert all(x>0 for x in singular)
    proj=cover(P,104)
    cuts=[]
    for w in proj:
        den=sep(peval(d,w))
        h,pi=peval(hn,w)/den,peval(pn,w)/den
        pair=roots(h,pi)
        if not pair:continue
        endpoint_scale=sum(peval(c,w)*k for c,k in zip(gamma,(pi,-h,one)))
        lambda_=(one/2 if r is one else g2(a))*endpoint_scale
        for y,z in (pair,pair[::-1]):
            Dy,Dz=cards(a,y,z,[e,w])
            cuts.append(last_cut(a,y,z,Theta,lambda_,Dy,Dz))
    return len(proj),cuts,singular

def ratio_free_both_outside():
    # d is the other distinguished clock, literally b for support at a.
    guards=[]; cuts=[]
    _,fresh=endpoint_fibers()
    assert len(fresh)==6
    for d,T in fresh:
        tau=fresh_penultimate(d,T)
        Q=hull([one,d])
        W=hull([one,d,T,tau])
        A0,A1,A2=[M([zero]*j+W)for j in range(3)]
        for r,s,j in ((one,d,1),(d,one,0)):
            # Both initial sites outside: s is fourth, r third.
            _,_,*xr=rows(d,r,[A0],[A1],[A2])
            _,_,*xs=rows(d,s,[A0],[A1],[A2])
            theta_r,theta_s=xr[j][0],xs[j][0]
            E0,E1,_=[u*theta_s-v*theta_r for u,v in zip(xr[j+2],xs[j+2])]
            guards.append(tuple(margin(sep(b))for b in (A1-s*A0,A0*E1-A1*E0)))
            # Otherwise a distinguished second r requires an outside third w.
            f1=sep(peval(mu(Q),r))
            y=peval(mu([zero]+Q),r)/f1
            Dw=sep(A1-y*A0)
            w=(A2-y*A1)/Dw
            Dy=sep(A1-w*A0)
            clocks=(one,d,T,tau,y,w)
            for i,x in enumerate(clocks):
                for e in clocks[:i]:
                    sep(x-e)
            deltas=tuple(Dy*peval(mu(hull([y,j0])),r)/f1 for j0 in (d,one))
            cuts.append(margin(last_cut(d,y,w,None,None,Dy,Dw,scales=deltas)))
    assert len(guards)==len(cuts)==12
    floors=(min(a for a,b in guards),min(b for a,b in guards),min(cuts))
    assert all(x>1<<(Ball.bits+k) for x,k in zip(floors,(-11,-13,-4)))
    print("Paid second-old kernel, both endpoints outside: 12 third/fourth Cramer checks,",
          "12 third-read cuts; strict bounds 2^-11, 2^-13, 2^-4.",flush=True)


if __name__=="__main__" and argv[1:]==["--ratio-free-outside"]:
    ratio_free_both_outside()
elif __name__=="__main__":
    fibers=endpoint_fibers()
    old,fresh=fibers
    second=[margin(second_labelled(a,r))for a,T in old+fresh for r in (one,a)]
    bf=[margin(x)for a,T in fresh for r in (one,a)
        for x in both_fresh(a,T,fresh_penultimate(a,T),r)]
    nproj=0;cuts=[];sing=[]
    for data in onefresh_cases(fibers):
        n,c,d=one_fresh_third(*data)
        nproj+=n;cuts.extend(map(margin,c));sing.extend(d)
    assert (len(second),len(bf),len(cuts))==(24,24,88)
    print("Paid third-old kernel:",len(second),"labelled-second cuts;",
          len(bf),"both-fresh cuts;",nproj,"one-fresh projected fourth clocks;",
          len(cuts),"strict late cuts;",len(sing),"singular-clock cuts.")
    print("Certified powers-of-two lower bounds:",
          [min(a).bit_length()-1-Ball.bits for a in (second,bf,cuts,sing)])
