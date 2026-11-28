#!/usr/bin/env python3
"""Nonzero finite projection for a literal new singleton at the forward fourth."""
from itertools import combinations,product
from flint import nmod,nmod_poly
from arithmetic_high_regular import fold,project,normalized_line
from check_other_star_rank import primitive
from check_high_middle_bridge import scalar,at

def meet(A,B):
    return A.degree()==2 and B.degree()==2 and A.gcd(B).degree()==0

def value(phase,l,h,r,s):
    assert phase in ('A2','A3')
    I=lambda n:nmod(n,l); X=nmod_poly([0,1],l)
    h,r,s=map(I,(h,r,s)); m=1+h; a=-h; b=h
    if r==0 or s==0:return None
    u,v=1+I(1)/r,1+I(1)/s
    if u==0 or v==0:return None
    L3=X**3-(3*m**2/5)*X;L4=X**4-(6*m**2/7)*X**2+3*m**4/35
    FS=(a,a+u,a+2*u);RS=(b,b-v,b-2*v)
    if any(c==d for c,d in combinations(FS+RS,2)):return None
    def defect(w):
        _,_,_,k,D,_=scalar(w,I(0))
        if k==0 or D==0:return None
        tau=-k*(4*w**3-12*w*w+3*w+2)/D
        if tau==0:return None
        return (I(1)/2,k/2,tau/2)
    ff,rr=defect(u),defect(v)
    if ff is None or rr is None:return None
    i,j=(1,2) if phase=='A2' else (2,1)
    d,y,ry=RS[i],RS[j],rr[j]; _,x,z=FS
    if L4(a)==0 or L4(d)==0:return None
    def fit(c,z):
        V=nmod_poly([],l)
        for i,a0 in enumerate(c):
            p=nmod_poly([z[i]],l)
            for j,a1 in enumerate(c):
                if i!=j:p=p*(X-a1)/(a0-a1)
            V+=p
        return V
    f=fit((a,d),(L3(a)/L4(a),L3(d)/L4(d)))
    N,rem=divmod(L3-f*L4,(X-a)*(X-d));assert rem.is_zero()
    M=fit((b,y),(2*N(b),N(y)/ry))
    ld=N(x)
    if ld==0:return None
    lam=ff[1]*M(x)/ld
    T,R=fit(FS,ff),fit(RS,rr)
    P=fit(FS,tuple(L4(c)/g for c,g in zip(FS,ff)))
    Q=fit(RS,tuple(L4(c)/g for c,g in zip(RS,rr)))
    K=T[1]*R[2]-T[2]*R[1]
    if K==0:return None
    e=P[1]*R[2]-P[2]*R[1]; f=Q[1]*R[2]-Q[2]*R[1]
    J=(lam*e-f)/K
    barA=lam*P-J*T
    Kx,Gx,_,k,*_=scalar(u,X-a)
    V,rem=divmod(2*lam*Kx*N-k*Gx*M,(X-x)*(X-z))
    S,rem=divmod(L4*M**2-barA*M*N-J*lam*N**2,(X-x)*(X-z)*(X-b)*(X-y))
    if not meet(V,S):return None
    return V,S

def integer_line(A,B):
    from math import gcd,lcm
    aa,bb=A.to_dict(),B.to_dict()
    m=lcm(*(int(x.denominator) for x in (*aa.values(),*bb.values())))
    aa={k:m*int(a.numerator)//int(a.denominator) for k,a in aa.items()}
    bb={k:m*int(a.numerator)//int(a.denominator) for k,a in bb.items()}
    g=gcd(*aa.values(),*bb.values())
    return {k:a//g for k,a in aa.items()},{k:b//g for k,b in bb.items()}

def check(A,B,W,U,V,phase):
    W,U,V=map(primitive,(W,U,V));A,B=integer_line(A,B)
    for l in (11,13,17,19,23,29,31,37,41,43,47,53):
        for r,s in combinations(range(2,l-1),2):
            p,q=(r+s)%l,r*s%l
            if at(W,0,p,q,l):continue
            b=at(B,0,p,q,l)
            if not b:continue
            h=-at(A,0,p,q,l)*pow(b,-1,l)%l
            if at(U,h,p,q,l) or at(V,h,p,q,l):continue
            F=value(phase,l,h,r,s);G=value(phase,l,h,s,r)
            if F is None or G is None:continue
            print('new front S finite projection',phase,'prime',l,'(p,q,h)',(p,q,h),
                  'ordered roots',(r,s),(s,r),'degree-two pairs',list(map(str,F)),list(map(str,G)),flush=True)
            return
    raise AssertionError(phase)

if __name__=='__main__':
    U,V=fold();_,_,I,gs,W=project();A,B=normalized_line(U,V,W)
    for phase in ('A2','A3'):check(A,B,W,U,V,phase)
