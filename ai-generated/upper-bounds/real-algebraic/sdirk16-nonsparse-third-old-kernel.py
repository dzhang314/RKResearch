#!/usr/bin/env python3
"""Early-row cuts for a paid mean kernel on the third old SDIRK10 clock."""
from itertools import combinations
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

P_RT,P_VT=p["RT"],p["VT"]

def xp(a):
    return [-a,one]

def g2(a):
    return 2*a-one-a*a/2

def moments_with_free_factor(F):
    return [[M([zero]*(j+1)+F),-M([zero]*j+F)]for j in range(3)]

def det2(a,b,c,d):
    return add(mul(a,d),scale(mul(b,c),-1))

def outside_penultimate(first,second,T):
    H=hull([first,second,T])
    m=[M([zero]*i+H)for i in range(4)]
    d=defrow(hull([first,second]),T)
    for i,j in ((0,1),(0,2),(1,2)):
        denom=m[i]*d[j]-m[j]*d[i]
        if not denom.contains0():
            return (m[i+1]*d[j]-m[j+1]*d[i])/denom
    raise AssertionError("fresh terminal normalization")

def fresh_penultimate(a,T):
    return outside_penultimate(one,a,T)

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

def pair_rows(first,second,site,m0,m1,m2):
    # Theta_j and L_j on the dimension-two scalar hull.
    Q=hull([first,second])
    F0,F1=peval(mu([zero]+Q),site),peval(mu(Q),site)
    def theta(j):
        return add(scale(m0,F0*j),scale(m1,-F0-F1*j),scale(m2,F1))
    L1,L2=[[peval(mu([zero]*j+xp(o)),site)for j in range(3)]for o in (second,first)]
    return F0,F1,theta(first),theta(second),L1,L2

def rows(a,s,m0,m1,m2):
    return pair_rows(one,a,s,m0,m1,m2)

def roots(h,v):
    disc=h*h-4*v
    if disc.hi<0:return ()
    assert disc.lo>0
    d=Ball(isqrt(disc.lo*Ball.unit),isqrt(disc.hi*Ball.unit)+1)
    return (h-d)/2,(h+d)/2

def pair_cut(first,second,y,z,Dy,Dz,scales):
    clock_hull=hull([first,second])
    K=hull([first,second,y])
    JK=JN(K)
    Qy,Qz=peval(clock_hull,y),peval(clock_hull,z)
    E0=-Dy*Qz*peval(mu(K),y)+Dz*Qy*peval(mu(K),z)
    l1=lambda x:(x-second)/(first-second)
    l2=lambda x:(x-first)/(second-first)
    E1=(Qz*l1(y)-Qy*l1(z))*peval(JK,first)
    E2=(Qz*l2(y)-Qy*l2(z))*peval(JK,second)
    return E0+E1*scales[0]+E2*scales[1]

def last_cut(a,y,z,theta,lambda_,Dy,Dz,*,scales=None):
    if scales is None:
        scales=2*lambda_,lambda_/sep(g2(a))
    return pair_cut(one,a,y,z,Dy,Dz,scales)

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

def one_outside_third_pair_model(first,second,r,s,e,Rr):
    m0,m1,m2=moments_with_free_factor(hull([first,second,e]))
    F0,F1,Th1,Tha,L1,La=pair_rows(first,second,s,m0,m1,m2)
    gamma=moments_with_free_factor(hull([s,e]))
    gfac=(r-s)*(r-e)/Rr
    gamma=[add(v,scale([r,-one],-gfac*r**i))for i,v in enumerate(gamma)]
    Lr,Theta=(L1,Th1) if r is first else (La,Tha)
    Delta=det2(m1,m0,m2,m1)
    core=(scale(mul(m0,m0),F0),scale(mul(m0,m1),-F1))
    P=add(*core,mul(Theta,gamma[0]),scale(Delta,Lr[0]))
    return (m0,m1,m2),(Th1,Tha,L1,La),gamma,Delta,core,P

def one_fresh_third(a,T,tau,r,s,e,Rr):
    moment,rows0,gamma,_,_,P=one_outside_third_pair_model(one,a,r,s,e,Rr)
    m0,m1,m2=moment
    Th1,Tha,L1,La=rows0
    l0,l1,l2=[add(scale(Th1,g2(a)*x),scale(Tha,-y/2))for x,y in zip(La,L1)]
    d=det2(m0,m1,l0,l1)
    hn=det2(m0,m2,l0,l2)
    pn=det2(m1,m2,l1,l2)
    Theta=Th1 if r is one else Tha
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

def both_outside_pair_cases(pairs):
    guards=[]; cuts=[]
    for first,second,T,tau in pairs:
        Q=hull([first,second])
        W=hull([first,second,T,tau])
        A0,A1,A2=[M([zero]*j+W)for j in range(3)]
        for r,s,j in ((first,second,1),(second,first,0)):
            # Both initial sites outside: s is fourth, r third.
            _,_,*xr=pair_rows(first,second,r,[A0],[A1],[A2])
            _,_,*xs=pair_rows(first,second,s,[A0],[A1],[A2])
            theta_r,theta_s=xr[j][0],xs[j][0]
            E0,E1,_=[u*theta_s-v*theta_r for u,v in zip(xr[j+2],xs[j+2])]
            guards.append(tuple(margin(sep(b))for b in (A1-s*A0,A0*E1-A1*E0)))
            # Otherwise a distinguished second r requires an outside third w.
            f1=sep(peval(mu(Q),r))
            y=peval(mu([zero]+Q),r)/f1
            Dw=sep(A1-y*A0)
            w=(A2-y*A1)/Dw
            Dy=sep(A1-w*A0)
            clocks=(first,second,T,tau,y,w)
            for i,x in enumerate(clocks):
                for e in clocks[:i]:
                    sep(x-e)
            deltas=tuple(Dy*peval(mu(hull([y,j0])),r)/f1 for j0 in (second,first))
            cuts.append(margin(pair_cut(first,second,y,w,Dy,Dw,deltas)))
    return guards,cuts

def ratio_free_both_outside():
    _,fresh=endpoint_fibers()
    assert len(fresh)==6
    guards,cuts=both_outside_pair_cases((one,d,T,fresh_penultimate(d,T))for d,T in fresh)
    assert len(guards)==len(cuts)==12
    floors=(min(a for a,b in guards),min(b for a,b in guards),min(cuts))
    assert all(x>1<<(Ball.bits+k) for x,k in zip(floors,(-11,-13,-4)))
    print("Paid second-old kernel, both endpoints outside: 12 third/fourth Cramer checks,",
          "12 third-read cuts; strict bounds 2^-11, 2^-13, 2^-4.",flush=True)


def one_outside_early_pair_cases(cases):
    second_pivots=[]; nonreal=[]; second_cuts=[]; third_pivots=[]; third_cuts=[]
    for first,second,r,s,e,Pr in cases:
        Q=hull([first,second])
        # Distinguished second s: the actual endpoint r pays the other hull equation.
        f1=sep(peval(mu(Q),s))
        y=peval(mu([zero]+Q),s)/f1
        dr=peval(mu(hull([y,s])),s)/f1
        W=hull([first,second,e])
        A0,A1,A2=[M([zero]*j+hull([first,second,e,y]))for j in range(3)]
        C=[M([zero]*j+hull([s,e,y]))-r**j*(r-s)*(r-e)*(r-y)/Pr
           -dr*M([zero]*j+W)for j in range(3)]
        den=sep(A0*C[1]-A1*C[0])
        second_pivots.append(margin(den))
        h=(A0*C[2]-A2*C[0])/den
        pi=(A1*C[2]-A2*C[1])/den
        pair=roots(h,pi)
        if not pair:
            nonreal.append(margin(sep(h*h-4*pi)))
        else:
            for w,v in (pair,pair[::-1]):
                clocks=(first,second,e,y,w,v)
                for j,x in enumerate(clocks):
                    for z in clocks[:j]:
                        sep(x-z)
                Dy=sep(M(hull([first,second,e,w,v])))
                Dw=sep(M(hull([first,second,e,y,v])))
                deltas=tuple(Dy*peval(mu(hull([y,j0])),s)/f1 for j0 in (second,first))
                second_cuts.append(margin(pair_cut(first,second,y,w,Dy,Dw,deltas)))
        # Distinguished third s: cancel H(j) for each j, then use the actual
        # endpoint equation for r and recover the free compensation at s.
        moment,rows0,gamma,Delta,core,P=one_outside_third_pair_model(first,second,r,s,e,Pr)
        Th1,Thd,L1,Ld=rows0
        Ths,Ls=(Thd,Ld) if r is first else (Th1,L1)
        assert len(P)==3
        for w in cover(P,114):
            A0,A1,A2=(peval(x,w)for x in moment)
            Wr,Ws=hull([s,e,w]),hull([r,e,w])
            Nr0=peval(gamma[0],w)
            Nr1=M([zero]+Wr)-r*peval(Wr,r)/Pr
            theta=sep(peval(Ths,w))
            third_pivots.append(margin(theta))
            Ns0=-peval(add(*core,scale(Delta,Ls[0])),w)/theta
            Ns1=M([zero]+Ws)-s*(M(Ws)-Ns0)
            def part(K):
                B=mu(K)
                return (peval(B,r)*Nr0-peval(B,s)*Ns0)/(r-s)
            S,P0=r+s,r*s
            f=part([one])
            g=part([zero,one])+A0/2
            c=part(Q)+A1/3-(one+S/6)*A0
            C0=part([zero]+Q)+A2/4-(one+S/12)*A1+(P0/4-S*S/12)*A0
            u1,v1=(Nr1-Ns1)/(r-s),(Nr0-Ns0)/(r-s)
            ux,vx=(r*Nr1-s*Ns1)/(r-s),(r*Nr0-s*Ns0)/(r-s)
            D,V,Z=A1*A1-A0*A2,c*A1-C0*A0,c*A2-C0*A1
            third_cuts.append(max(margin(f*D-u1*V+v1*Z),margin(g*D-ux*V+vx*Z)))
    return second_pivots,nonreal,second_cuts,third_pivots,third_cuts

def ratio_free_one_outside_early():
    cases=[(one,d,r,s,e,Pr)for d,T,tau,r,s,e,Pr in onefresh_cases(endpoint_fibers())]
    assert len(cases)==24
    data=one_outside_early_pair_cases(cases)
    second_pivots,nonreal,second_cuts,third_pivots,third_cuts=data
    assert tuple(map(len,data))==(24,2,44,44,44)
    floors=tuple(min(a)for a in (second_pivots,second_cuts,third_pivots,third_cuts))
    assert all(x>1<<(Ball.bits+k)for x,k in zip(floors,(-16,-8,-10,-26)))
    assert min(nonreal)>1<<(Ball.bits+6)
    print("Paid second-old kernel, one endpoint distinguished, labelled second/third:",
          "24 Cramer (2^-16), 2 discriminants below -2^6, 44 third cuts (2^-8);",
          "44 quadratic projected clocks, 44 Theta guards (2^-10) and 44 cubic cuts (2^-26); strict bounds.",
          flush=True)


def support_one_terminal_one():
    RT,VT=P_RT,P_VT
    F=RT(one)
    assert len(F)==5
    nodes=cover(F,144)
    assert len(nodes)==4
    for j,r in enumerate(nodes):
        sep(r-one)
        sep(peval([k*F[k]for k in range(1,len(F))],r))
        for s in nodes[:j]:
            sep(r-s)
    pairs=list(combinations(nodes,2))
    guards,cuts=both_outside_pair_cases((r,s,one,outside_penultimate(r,s,one))for r,s in pairs)
    assert len(guards)==len(cuts)==12
    bounds=(min(a for a,b in guards),min(b for a,b in guards),min(cuts))
    assert all(x>1<<(Ball.bits+k)for x,k in zip(bounds,(-7,-15,-8)))
    cases=[]
    for first,second in pairs:
        V=VT(one)
        for r,s in ((first,second),(second,first)):
            R=RT(r)
            Pr=sep(peval(add(R,scale(V,-peval(R,s)/sep(peval(V,s)))),r))
            cases.append((first,second,r,s,one,Pr))
    data=one_outside_early_pair_cases(cases)
    assert tuple(map(len,data))==(12,0,24,24,24)
    parts=(data[0],*data[2:])
    assert all(min(x)>1<<(Ball.bits+k)for x,k in zip(parts,(-22,-5,-9,-28)))
    print("Paid first-old kernel, terminal 1, outside penultimate:",
          "12 Cramer pairs and 12 third cuts (strict 2^-7, 2^-15, 2^-8).",flush=True)
    print("Paid first-old kernel, terminal 1, distinguished penultimate:",
          "12 Cramer, 24 actual third cuts, 24 Theta guards and 24 cubic cuts",
          "(strict 2^-22, 2^-5, 2^-9, 2^-28).",flush=True)


if __name__=="__main__" and argv[1:]==["--support-one-terminal-one"]:
    support_one_terminal_one()
elif __name__=="__main__" and argv[1:]==["--ratio-free-one-outside-early"]:
    ratio_free_one_outside_early()
elif __name__=="__main__" and argv[1:]==["--ratio-free-outside"]:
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
