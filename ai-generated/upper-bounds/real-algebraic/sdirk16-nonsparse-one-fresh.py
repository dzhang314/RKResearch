#!/usr/bin/env python3
"""One fresh endpoint in the nonzero-mean singleton SDIRK10 chart."""
from math import factorial, isqrt
from json import loads
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError('Run the exact replay with assertions enabled.')
base=Path(__file__).resolve().parent
head=run_path(str(base/"sdirk16-triple-port.py"))
head["triple"].setup()
from witness import Ball,hull,integ,peval,prod,replay_root

from witness import eq, eye, jac, matmul, matvec

outer=replay_root(head["packet"]/"root.json")
data=loads((head["packet"]/"root.json").read_text())
scale_bits=1<<(Ball.bits-data["bits"])
mid=[Ball(v*scale_bits) for v in data["center"]]
pre=[[Ball(v*scale_bits) for v in row] for row in data["preconditioner"]]
rad=1<<(Ball.bits-300)
box=[Ball(x.lo-rad,x.hi+rad) for x in mid]
assert all(y.lo<x.lo<=x.hi<y.hi for x,y in zip(box,outer))
assert 2*max(v.bound() for v in matvec(pre,eq(*mid)))<rad
E=matmul(pre,jac(box))
assert 2*max(sum((a-b).bound() for a,b in zip(row,t)) for row,t in zip(E,eye(7,box[0])))<Ball.unit
_,v,w,p3,gamma,_,_=box
hull_head=hull([1-gamma*x for x in (v,w,p3)])
moments=[integ(hull_head,j)/gamma**j for j in range(7)]
zero,one=Ball.fromval(0),Ball.fromval(1)
det=head["det"]

def sep(v):
    assert not v.contains0()
    return v

rows=[[moments[i+j] for j in range(5)] for i in range(3)]+[
    [moments[i+j+1]/(j+1) for j in range(5)] for i in range(2)]
den=sep(det(rows))
def solve(b):
    return [det([[b[i] if j==k else rows[i][j] for j in range(5)]
                  for i in range(5)])/den for k in range(5)]
R0,R1,R2,V0,V1=map(solve,([one,zero,zero,one,zero],[zero,one,zero,zero,one],
                        [zero,zero,one,zero,zero],[zero,zero,zero,one,zero],
                        [zero,zero,zero,zero,one]))
def RT(t):
    return [a+t*b+t*t*c for a,b,c in zip(R0,R1,R2)]
def VT(t):
    return [a+t*b for a,b in zip(V0,V1)]

def M(f):
    assert len(f)<=len(moments)
    return sum(a*b for a,b in zip(moments,f))
def JN(f):
    return [zero]+[a/(j+1) for j,a in enumerate(f)]
def cover(co, depth=73):
    sep(co[-1])
    n=len(co)-1
    out=[]
    for sign in (-1,1):
        bs=[a*factorial(i)*factorial(n-i)*sign**i for i,a in enumerate(co)]
        stack=[(bs,0,0)]
        while stack:
            row,k,h=stack.pop()
            if all(v.lo>0 for v in row) or all(v.hi<0 for v in row):continue
            if h==depth or all(v.contains0() for v in row):
                assert k+1<1<<h
                st=Ball.unit>>h
                t=Ball(k*st,(k+1)*st)
                out.append(sign*t/(one-t))
                continue
            left,right=[row[0]],[row[-1]]
            while len(row)>1:
                row=[Ball((u.lo+v.lo)//2,(u.hi+v.hi+1)//2)
                     for u,v in zip(row,row[1:])]
                left.append(row[0]);right.append(row[-1])
            stack.extend(((left,2*k,h+1),(right[::-1],2*k+1,h+1)))
    merged=[]
    for t in sorted(out,key=lambda v:v.lo):
        if merged and merged[-1].hi>=t.lo:
            merged[-1]=Ball(merged[-1].lo,max(merged[-1].hi,t.hi))
        else:merged.append(t)
    return merged

# Monic quotient in X; divisibility follows from the prescribed two old values.
def scale(A,v):
    return [v*a for a in A]
def add(*rows):
    return [sum(row[i] for row in rows if i<len(row))
            for i in range(max(map(len,rows)))]
def mul(p,q):
    out=[zero]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            out[i+j]+=a*b
    return out
k=isqrt(2*Ball.unit**2)
assert k*k<2*Ball.unit**2<(k+1)*(k+1)
root2=Ball(k,k+1)
pairs=((2-root2,2+root2),(2-root2,3-2*root2),(2+root2,3+2*root2))




def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def xp(a):
    return [-a,one]

def mu(A):
    return add(JN(A),scale(A,-1))

def through(p,n):
    assert len(p)>=n and all(x.contains0()for x in p[n:])
    return p[:n]

def margin(x):
    return min(abs(x.lo),abs(x.hi)) if not x.contains0() else 0

roots2=pairs[0]
Drows=[[moments[i+j+1]/(j+1)-moments[i+j]for j in range(5)]for i in (0,1)]
def defrow(Q,T):
    return [sum(c*(Drows[1][k+j]-T*Drows[0][k+j]) for k,c in enumerate(Q))for j in range(3)]
def penul(a,b,T,p):
    H=hull([a,b,p])
    return det([[dot(moments[i+j:],H)for j in range(3)]for i in (0,1)]+[defrow(hull([a,b]),T)])
def endpoint_fibers():
    ts=cover([peval(R,one)for R in (R0,R1,R2)],165)
    assert len(ts)==2
    old=[(b,one)for b in cover(RT(one),144)]
    fresh=[]
    for T in ts:
        old.append((T,T))
        r=RT(T); q=[r[-1]]
        for u in r[-2:0:-1]:q.append(u+q[-1])
        assert (r[0]+q[-1]).contains0()
        fresh.extend((b,T)for b in cover(q[::-1],144))
    assert len(old)==len(fresh)==6
    return old,fresh

def quad(f):
    c=f(zero)
    a=(f(one)+f(-one))/2-c
    b=(f(one)-f(-one))/2
    sep(a)
    disc=b*b-4*a*c
    assert disc.lo>0
    d=Ball(isqrt(disc.lo*Ball.unit),isqrt(disc.hi*Ball.unit)+1)
    return ((-b-d)/(2*a),(-b+d)/(2*a))

def onefresh_cases(fibers):
    old,fresh=fibers
    for b,T in old:
        r=one if T is one else b
        o=b if r is one else one
        rc=sep(peval(RT(T),r))
        for tau in quad(lambda p:penul(one,b,T,p)):
            yield b,T,tau,r,o,tau,rc
    for b,T in fresh:
        for tau,o in ((one,b),(b,one)):
            V=VT(T)
            R=RT(tau)
            K=add(R,scale(V,-peval(R,o)/sep(peval(V,o))))
            rc=sep(peval(K,tau))
            yield b,T,tau,tau,o,T,rc


def dd(p,a,b):
    assert len(p)<=4
    p=p+[zero]*(4-len(p))
    return p[1]+p[2]*(a+b)+p[3]*(a*a+a*b+b*b)
def ddd(p,a,b,c):
    p=p+[zero]*(4-len(p))
    return p[2]+p[3]*(a+b+c)
def two_eval(a,b,T,tau,r,o,e,rc,mode):
    fixed=(one,b,a,e)
    Bs=hull(fixed)
    m0,m1,m2=(M([zero]*j+Bs)for j in range(3))
    u,v=m1/sep(m0),m2/m0
    f1=[-o/3,one]
    f2=[-o*o/6,zero,one]
    p1=add(f1,[zero,o/3,-one/3])
    p2=add(f2,[zero,o*o/6,o/12,-one/4])

    def sample(t,w):
        y,z,extra=((a,t,w),(t,a,w),(t,w,a))[mode]
        W=hull([o,e,extra]) if mode<2 else hull([o,a,e])
        # If both unknowns are early, e and a remain; otherwise the remaining node is w.
        U=M(W)
        V=M(mul(xp(r),W))
        S=M([zero]+mul(xp(r),W))
        Wr=peval(W,r)/rc
        G=[]
        H=[]
        for f,p in ((f1,p1),(f2,p2)):
            G.append((S-z*V)*dd(f,y,r)+(M([zero]+W)-z*U-(r-z)*Wr)*peval(f,r))
            pp=p+[zero]*(4-len(p))
            H.append(S*ddd(p,y,z,r)+V*(pp[1]+pp[2]*r+pp[3]*(r*r-y*z))
                     +(U-Wr)*peval(p,r))
        return G+H
    z0,zt,zw,ztw=[sample(t,w)for t,w in ((zero,zero),(one,zero),(zero,one),(one,one))]
    Arr=[]
    for a0,at,aw,atw in zip(z0,zt,zw,ztw):
        c11=atw-at-aw+a0
        c00=a0-v*c11
        c10=at-a0+u*c11
        c01=aw-a0+u*c11
        Arr.append(([c00,c01],c10-c01))
    def Pmul(A,B):
        p,r=A;q,s=B
        return add(mul(p,q),scale([-v,u],-r*s)),add(scale(p,s),scale(q,r),[zero,r*s])
    f0,f1=Pmul(Arr[0],Arr[3])
    g0,g1=Pmul(Arr[1],Arr[2])
    R0,R1=add(f0,scale(g0,-1)),add(f1,scale(g1,-1))
    H=add(mul(R0,R0),[zero]+mul(R0,R1),mul([-v,u],mul(R1,R1)))
    return H,R0,R1,u,v
def early_candidates(a,b,T,tau,r,o,e,rc,mode,depth):
    H,R0,R1,u,v=two_eval(a,b,T,tau,r,o,e,rc,mode)
    numH=through(H,4-mode)
    # The analytic degree bound is 3, 2, or 1.
    hits=[]
    for q in cover(numH,depth):
        disc=q*q-4*(u*q-v)
        if disc.hi<0:continue
        assert disc.lo>0
        d=Ball(isqrt(disc.lo*Ball.unit),isqrt(disc.hi*Ball.unit)+1)
        ts=[(q-d)/2,(q+d)/2]
        for t,w in (ts,ts[::-1]):
            if not (peval(R0,q)+peval(R1,q)*t).contains0():continue
            hits.append((t,w))
    return hits


def second_check(a,b,T,tau,r,o,e,rc):
    Q=hull([one,b])
    y=peval(JN([zero]+Q),o)/sep(peval(JN(Q),o))
    for c in (one,a,b,e):sep(y-c)
    B5=hull([one,a,b,e,y])
    w=M([zero]+B5)/sep(M(B5))
    for c in (one,a,b,e,y):sep(w-c)
    D_r=M(hull([x for x in (one,a,b,e,y,w)if x is not r]))
    Bprime=prod(r-x for x in (one,a,b,e,y,w) if x is not r)
    ar=D_r-Bprime/rc
    dy=M(hull([one,a,b,e,w]))
    ell=(y-o)/(r-o)
    basis=[y,r,o]
    cs=[]
    for i,k in enumerate(basis):
        f=hull(basis[:i]+basis[i+1:])
        cs.append(peval(mu(f),o)/sep(peval(f,k)))
    return cs[1]*dy+cs[0]*ar*ell



def early_gate(a,b,r,o,e,rc,t,w,mode):
    sites=[one,a,b,e,t,w]
    y,z=((a,t),(t,a),(t,w))[mode]
    for i,c in enumerate(sites):
        for x in sites[:i]:sep(c-x)

    def Mx(x):
        hull_nodes=[t for t in sites if t is not x]
        assert len(hull_nodes)==5
        return sep(M(hull(hull_nodes)))
    Dr,Dy,Dz=Mx(r),Mx(y),Mx(z)
    ar=Dr-prod(r-x for x in sites if x is not r)/rc
    Q=hull([one,b])
    qy,qz=peval(Q,y),peval(Q,z)
    labelled=[-o/(r-o),one/(r-o)]
    unlabelled=[-r/(o-r),one/(o-r)]

    def F(K,x,D):
        return D*peval(K,x)-ar*peval(labelled,x)*peval(K,r)

    def E(K):
        neg=scale(mu(K),-1)
        return qz*F(neg,y,Dy)-qy*F(neg,z,Dz)

    def C(K):
        return (qz*peval(unlabelled,y)-qy*peval(unlabelled,z))*peval(mu(K),o)

    K3=xp(o)
    K4=[one]
    F3,F4,E3,E4,C3,C4=F(K3,y,Dy),F(K4,y,Dy),E(K3),E(K4),C(K3),C(K4)
    cuts=[]
    for K in (hull([o,o/3]),mul(xp(o),[-o*o/6,zero,one])):
        f,e0=F(K,y,Dy),E(K)
        num=e0*F3-f*E3
        # Eliminate the scaled second tap and the remaining mean scale.
        cuts.append((f*E4-e0*F4)*f*C3+num*(f*C4+e0*peval(unlabelled,y)))
    result=max(map(margin,cuts))
    assert result>0,"unresolved early cut"
    return result

if __name__=="__main__":
    counts=[0,0,0]
    second=0
    low_second=low_first=None
    for b,T,tau,r,o,e,rc in onefresh_cases(endpoint_fibers()):
        for a in roots2:
            m2=margin(second_check(a,b,T,tau,r,o,e,rc))
            assert m2>0
            low_second=m2 if low_second is None else min(low_second,m2)
            second+=1
            for mode in range(3):
                for t,w in early_candidates(a,b,T,tau,r,o,e,rc,mode,98):
                    m0=early_gate(a,b,r,o,e,rc,t,w,mode)
                    low_first=m0 if low_first is None else min(low_first,m0)
                    counts[mode]+=1
    assert second==48 and sum(counts)==210
    print("One fresh endpoint:",second,"distinguished-second cuts and",counts,
          "nonlabelled-second cuts by placement of a.")
    print("Certified powers-of-two lower bounds:",
          low_second.bit_length()-1-Ball.bits,low_first.bit_length()-1-Ball.bits)
