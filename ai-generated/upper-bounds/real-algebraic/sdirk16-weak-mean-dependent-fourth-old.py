#!/usr/bin/env python3
"""Exact exclusions of all fourth-live missing-label placements."""
from itertools import permutations
from math import factorial, isqrt
from json import loads
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError('Run the exact replay with assertions enabled.')
base=Path(__file__).resolve().parent
head=run_path(str(base/"sdirk16-triple-port.py"))
head["triple"].setup()
from witness import Ball,hull,integ,peval,replay_root

import witness
Ball.bits=1024
Ball.unit=1<<Ball.bits
outer=replay_root(head["packet"]/"root.json")
data=loads((head["packet"]/"root.json").read_text())
st=1<<(Ball.bits-data["bits"])
mid=[Ball(v*st) for v in data["center"]]
pre=[[Ball(v*st)for v in row]for row in data["preconditioner"]]
for _ in range(4):
    change=witness.matvec(pre,witness.eq(*mid))
    mid=[Ball(x.lo-(u.lo+u.hi)//2) for x,u in zip(mid,change)]
rad=1<<(Ball.bits-870)
box=[Ball(x.lo-rad,x.hi+rad)for x in mid]
assert all(y.lo<x.lo<=x.hi<y.hi for x,y in zip(box,outer))
assert 2*max(v.bound() for v in witness.matvec(pre,witness.eq(*mid)))<rad
E=witness.matmul(pre,witness.jac(box))
assert 2*max(sum((a-b).bound()for a,b in zip(row,t)) for row,t in zip(E,witness.eye(7,box[0])))<Ball.unit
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
def transformed(K0,c0,d0,pc,pd,Q0,JQ):
    ac,ad=peval(K0,c0)/pc,peval(K0,d0)/pd
    L=[(c0*ad-d0*ac)/(c0-d0),(ac-ad)/(c0-d0)]
    rem=add(K0,mul(add(Q0,scale(JQ,-1)),L))
    ans=[zero]*3
    for j in (2,1,0):
        ans[j]=rem[j+2]
        for k,v in enumerate(Q0):
            rem[j+k]-=v*ans[j]
    assert all(v.contains0() for v in rem)
    return ans,L
def derivative(p):
    return [i*p[i] for i in range(1,len(p))]

k=isqrt(2*Ball.unit**2)
assert k*k<2*Ball.unit**2<(k+1)*(k+1)
root2=Ball(k,k+1)
pairs=((2-root2,2+root2),(2-root2,3-2*root2),(2+root2,3+2*root2))




def det3(A):
    terms=[]
    for i,j,k in permutations(range(3)):
        sign=(-1)**((i>j)+(i>k)+(j>k))
        terms.append(scale(mul(mul(A[0][i],A[1][j]),A[2][k]),sign))
    return add(*terms)

def through(p,n):
    assert all(t.contains0() for t in p[n:])
    return p[:n]

def cramer(mat,rhs):
    D=det3(mat)
    Ns=[det3([[rhs[i] if k==j else mat[i][k] for k in range(3)]
             for i in range(3)]) for j in range(3)]
    return D,Ns

def fixed_endpoints():
    counts=[]
    margin=None
    for pair in pairs:
        for c,d in (pair,pair[::-1]):
            Q=hull([c,d])
            JQ=JN(Q)
            pc,pd=map(sep,(peval(JQ,c),peval(JQ,d)))
            def model(K): return transformed(K,c,d,pc,pd,Q,JQ)
            f,beta=model(JN([zero]+Q))
            f=add(f,[zero,-one])
            for tau,T in ((d,one),(one,d)):
                R,S,V=RT(T),RT(tau),VT(T)
                rc=sep(peval(R,c))
                S0,V0=(add(K,scale(R,-peval(K,c)/rc)) for K in (S,V))
                s0,Ls=model(S0)
                v0,Lv=model(V0)
                r,Lr=model(R)
                u2=through(add(scale(v0,s0[2]),scale(s0,-v0[2])),2)
                lu=add(scale(v0,Ls[1]),scale(s0,-Lv[1]))
                upr=through(add(mul(v0,derivative(s0)),scale(mul(s0,derivative(v0)),-1)),3)
                mat=[[[f[2]],add(beta,scale(f,-2),[zero,-one]),add([beta[1]],f)],
                     [[r[2]],add(Lr,scale(r,-2)),add([Lr[1]],r)],
                     [u2,mul([-c,one],lu),lu]]
                rhs=[scale(w,-1) for w in (derivative(f),derivative(r),upr)]
                D,N=cramer(mat,rhs)
                P=through(add(mul(D,N[2]),scale(mul(N[0],N[1]),-1)),8)
                Ys=cover(P,110)
                for y in Ys:
                    divisor=sep(peval(D,y))
                    s,eta,theta=(peval(p,y)/divisor for p in N)
                    z=y+s
                    fixed=[y,z,c,d,one]
                    for i,w in enumerate(fixed):
                        for v in fixed[:i]:sep(w-v)
                    B5=hull(fixed)
                    u=M([zero]+B5)/sep(M(B5))
                    U=add(scale(s0,peval(v0,y)),scale(v0,-peval(s0,y)))
                    LU=add(scale(Ls,peval(v0,y)),scale(Lv,-peval(s0,y)))
                    bound=third_gate(y,z,u,s,eta,theta,Q,JQ,f,beta,r,Lr,U,LU,
                                     [y,z,u,c,d,one])
                    margin=bound if margin is None else min(margin,bound)
                counts.append(len(Ys))
    assert counts==[5,5,5,5,5,5,5,5,5,7,5,3]
    assert margin>=Ball.unit//64
    print("Fourth-old fixed endpoints:",sum(counts),"covered boxes, strict third-row cuts; counts",counts)

def third_gate(y,z,u,s,eta,theta,Q,JQ,f,beta,r,Lr,uhat,Lu,nodes):
    for t in nodes:
        if t is not u:sep(u-t)
    Dy,Dz,Du=[sep(M(hull(nodes[:i]+nodes[i+1:]))) for i in range(3)]
    q=lambda t:peval(Q,t)
    jp=lambda t:peval(JQ,t)
    my=q(y)-jp(y)
    mz=(one+theta)*q(z)-jp(z)
    mu=((z-u)*Dy*my+(u-y)*Dz*mz)/(s*Du)
    delta=(mu+jp(u)-q(u))/sep(q(u))
    G0=one+(one+eta)*peval(f,y)
    h=-one-(one+eta)*peval(f,u)+delta*(u-y-2-(one+eta)*(peval(beta,u)-y))
    gR=G0*(peval(r,u)+delta*peval(Lr,u))+peval(r,y)*h
    gU=peval(uhat,u)+delta*peval(Lu,u)
    margin=max(0 if g.contains0() else min(abs(g.lo),abs(g.hi)) for g in (gR,gU))
    assert margin>0,"unresolved third-row cut"
    return margin




def const_in_endpoint(K):
    return [[t] for t in K]
def bx_eval(arr,x):
    return add(*(scale(t,x**j)for j,t in enumerate(arr)))
def bx_scale(arr,t):
    return [mul(q,t) for q in arr]
def bx_add(*arrays):
    return [add(*(p[j] for p in arrays)) for j in range(len(arrays[0]))]
def make_c4(c,d,Q,JQ):
    pc,pd=map(sep,(peval(JQ,c),peval(JQ,d)))
    def model(K): return transformed(K,c,d,pc,pd,Q,JQ)
    lim=(R0,R1,R2)
    deg1=(V0,V1)
    rr,ll=zip(*(model(p)for p in lim))
    vr,vl=zip(*(model(p)for p in deg1))
    R=[list(a)for a in zip(*lim)]
    trace=lambda a:[list(v)for v in zip(*a)]
    f,beta=model(JN([zero]+Q));f=add(f,[zero,-one])
    return model,f,beta,R,trace(rr),trace(ll),[list(a)for a in zip(*deg1)],trace(vr),trace(vl)

def vals_at(arr,t):
    return [peval(x,t)for x in arr]
def divfactor(p,t):
    rem=p[:];q=[zero]*(len(p)-1)
    for j in range(len(q)-1,-1,-1):
        q[j]=rem[j+1]
        rem[j]+=t*q[j]
    assert rem[0].contains0()
    return q
def chol(c,d,Q,JQ,oldT,y):
    model,f,beta,R0s,r0s,Lr0s,V0s,v0s,Lv0s=make_c4(c,d,Q,JQ)
    if oldT:
        R,r,Lr,V,v,Lv=(const_in_endpoint(vals_at(A,d))for A in (R0s,r0s,Lr0s,V0s,v0s,Lv0s))
        B,b,Lb=R0s,r0s,Lr0s
    else:
        R,r,Lr,V,v,Lv=R0s,r0s,Lr0s,V0s,v0s,Lv0s
        B,b,Lb=(const_in_endpoint(vals_at(A,d))for A in (R0s,r0s,Lr0s))
    rc=bx_eval(R,c)
    vc=bx_eval(V,c)
    bc=bx_eval(B,c)
    ry=bx_eval(r,y)
    vy=bx_eval(v,y)
    by=bx_eval(b,y)
    a=add(mul(rc,vy),scale(mul(vc,ry),-1))
    bneg=add(mul(bc,ry),scale(mul(rc,by),-1))
    rcoef=add(mul(vc,by),scale(mul(bc,vy),-1))
    Uhat=bx_add(bx_scale(b,a),bx_scale(v,bneg),bx_scale(r,rcoef))
    Ul=bx_add(bx_scale(Lb,a),bx_scale(Lv,bneg),bx_scale(Lr,rcoef))
    Uhat,Ul=([divfactor(p,d) for p in arr]for arr in (Uhat,Ul))
    # Late U satisfies L_U(X)=L'_U(X-c).
    assert all(t.contains0() for t in add(Ul[0],scale(Ul[1],c)))
    m=[[ [f[2]], [peval(beta,y)-y-2*peval(f,y)], [beta[1]+peval(f,y)]],
       [r[2],add(bx_eval(Lr,y),scale(ry,-2)),add(Lr[1],ry)],
       [Uhat[2],scale(Ul[1],y-c),Ul[1]]]
    rhs=[[-peval(derivative(f),y)],scale(add(r[1],scale(r[2],2*y)),-1),
          scale(add(Uhat[1],scale(Uhat[2],2*y)),-1)]
    D,N=cramer(m,rhs)
    P=add(mul(D,N[2]),scale(mul(N[0],N[1]),-1))
    return f,beta,r,Lr,Uhat,Ul,D,N,P


# Write bivariates as lists in E of coefficient lists in y.
def za(*ps):
    return [add(*(p[j]for p in ps if j<len(p))) for j in range(max(map(len,ps)))]
def zs(ps,s):
    return [scale(q,s)for q in ps]
def zt(ps,ys):
    return [mul(q,ys)for q in ps]
def zn(ps):
    return [[q]for q in ps]
def lin_from(x0,x1):
    return [list(q)for q in zip(x0,add(x1,scale(x0,-1)))]
def quad_from(x0,x1,xm):
    v1=scale(add(x1,scale(xm,-1)),one/2)
    v2=add(scale(add(x1,xm),one/2),scale(x0,-1))
    return [list(q)for q in zip(x0,v1,v2)]

def res22(F,G):
    a,b,c=F;d,e,f=G
    A=add(mul(c,d),scale(mul(a,f),-1))
    B=add(mul(c,e),scale(mul(b,f),-1))
    C=add(mul(b,d),scale(mul(a,e),-1))
    return add(mul(A,A),scale(mul(B,C),-1))

def projections_z(c,d,Q,JQ,oldT,balanced):
    f,beta,r,Lr,U0,L0,*_=chol(c,d,Q,JQ,oldT,zero)
    _,_,_,_,U1,L1,*_=chol(c,d,Q,JQ,oldT,one)
    _,_,_,_,_,Lm,*_=chol(c,d,Q,JQ,oldT,-one)
    u0=lin_from(add(U0[1],U0[2]),add(U1[1],scale(U1[2],2)))
    u1=zs(quad_from(L0[1],L1[1],Lm[1]),one-c)
    r0=za(zn(r[1]),zt(zn(r[2]),[one,one]))
    r1=za(zn(add(*Lr)),zs(zt([list(t)for t in zip(*r)],[one,one]),-1))
    F0=[f[1]+f[2],f[2]]
    F1=add([peval(beta,one),-one],scale(mul(f,[one,one]),-1))
    if balanced:
        J,P=r0,u0
    else:
        sep(peval(F1,-F0[0]/sep(F0[1])))
        J=[through(q,3)for q in za(zt(r0,F1),zs(zt(r1,F0),-1))]
        P=za(zt(u0,F1),zs(zt(u1,F0),-1))
    return f,beta,J,P,F0,F1



def finish_early(y,z,t,c,d,Q,JQ,oldT,eta,theta):
    fixed=[y,z,c,d,t]
    for i,w in enumerate(fixed):
        for v in fixed[:i]:sep(w-v)
    B5=hull(fixed)
    u=M([zero]+B5)/sep(M(B5))
    f,beta,r,Lr,Uhat,Ul,*_=chol(c,d,Q,JQ,oldT,y)
    margin=third_gate(y,z,u,z-y,eta,theta,Q,JQ,f,beta,
                      vals_at(r,t),vals_at(Lr,t),vals_at(Uhat,t),vals_at(Ul,t),
                      [y,z,u,c,d,t])
    assert margin>=Ball.unit//16

def early_one():
    first=[]; second=[]
    for n,pair in enumerate(pairs):
        for c,d in (pair,pair[::-1]):
            Q=hull([c,d]); JQ=JN(Q)
            for oldT in (False,True):
                f,beta,r,Lr,Uhat,Ul,D,N,P=chol(c,d,Q,JQ,oldT,one)
                if n==0:
                    P=through(N[1], 2 if oldT else 5)
                assert len(P)==( (2 if oldT else 5) if n==0 else (3 if oldT else 9) )
                roots=cover(P,110)
                for t in roots:
                    divisor=sep(peval(D,t))
                    s,eta,theta=[peval(p,t)/divisor for p in N]
                    finish_early(one,one+s,t,c,d,Q,JQ,oldT,eta,theta)
                first.append(len(roots))

                f,beta,J,P,F0,F1=projections_z(c,d,Q,JQ,oldT,n==0)
                Jy=J[0] if oldT else res22(J,P)
                assert len(Jy)==( (2 if oldT else 5) if n==0 else (3 if oldT else 13) )
                count=0
                for y in cover(Jy,125):
                    ep=vals_at(P,y)
                    if oldT:
                        ts=cover(ep,100)
                    else:
                        ej=vals_at(J,y)
                        ts=cover(ej if not ej[-1].contains0() else ep,100)
                        ts=[t for t in ts if peval(ej,t).contains0() and peval(ep,t).contains0()]
                    for t in ts:
                        eta=zero if n==0 else -peval(F0,y)/sep(peval(F1,y))
                        finish_early(y,one,t,c,d,Q,JQ,oldT,eta,(one-y)*eta)
                        count+=1
                second.append(count)
    assert first==[2,1,2,1,4,2,6,2,4,2,6,2]
    assert second==[2,1,2,1,8,2,8,2,8,0,8,2]
    print("Fourth-old, first or second live 1:",sum(first),sum(second),"strict cuts")

def u_w(c,d,Q,JQ,oldT):
    f,beta,r,Lr,u0,l0,*_=chol(c,d,Q,JQ,oldT,zero)
    _,_,_,_,u1,l1,*_=chol(c,d,Q,JQ,oldT,one)
    _,_,_,_,_,lm,*_=chol(c,d,Q,JQ,oldT,-one)
    ws=[u0[1],u0[2],add(u1[2],scale(u0[2],-1))]
    ls=quad_from(l0[1],l1[1],lm[1])
    return f,beta,r,Lr,ws,ls

def pwr(p,k):
    out=[one]
    for _ in range(k):out=mul(out,p)
    return out
def composed(r,num,den):
    n=len(r)-1
    return add(*(scale(mul(pwr(num,i),pwr(den,n-i)),a) for i,a in enumerate(r)))
def c4_gate(y,z,t,c,d,Q,JQ,oldT,eta):
    nodes=[y,z,one,c,d,t]
    for i,x in enumerate(nodes):
        for v in nodes[:i]:sep(x-v)
    s=z-y
    f,beta,r,Lr,Uhat,Ul,*_=chol(c,d,Q,JQ,oldT,y)
    return third_gate(y,z,one,s,eta,s*eta,Q,JQ,f,beta,
            vals_at(r,t),vals_at(Lr,t),vals_at(Uhat,t),vals_at(Ul,t),nodes)

def sqball(v):
    assert v.lo>0
    return Ball(isqrt(v.lo*Ball.unit),isqrt(v.hi*Ball.unit)+1)


def balanced_third_one():
    counts=[]
    for c,d in (pairs[0],pairs[0][::-1]):
        Q=hull([c,d]); JQ=JN(Q)
        H=mul(Q,[-one,one])
        m0,m1,m2,m3=[M([zero]*i+H)for i in range(4)]
        for oldT in (False,True):
            f,beta,r,Lr,W,ls=u_w(c,d,Q,JQ,oldT)
            # eta=0: solve for y+z and yz first.
            dh,nh=r[2],scale(r[1],-1)
            dv=[m1,-m0]
            nv=add(scale(nh,m2),[zero]+scale(dh,m2),[zero]+scale(nh,-m1),scale(dh,-m3))
            P=add(mul(W[0],mul(dh,dv)),mul(W[1],mul(nh,dv)),mul(W[2],nv))
            eta_zero=0
            for t in cover(P,120):
                B0=sep(peval(dh,t))
                h=peval(nh,t)/B0
                v=peval(nv,t)/(B0*sep(peval(dv,t)))
                disc=h*h-4*v
                if disc.hi<0:continue
                gap=sqball(disc)
                yz=((h-gap)/2,(h+gap)/2)
                for y,z in (yz,yz[::-1]):
                    assert c4_gate(y,z,t,c,d,Q,JQ,oldT,zero)>=Ball.unit
                    eta_zero+=1

            # Linear clock relation z=(3y-1)/2.
            Z=[-one/2,3*one/2]
            h=[-one/2,5*one/2]
            v=[zero,-one/2,3*one/2]
            B=add([m2],scale(h,-m1),scale(v,m0))
            A=add([m3],scale(h,-m2),scale(v,m1))
            rt,lt=[[composed(q,A,B)for q in arr]for arr in (r,Lr)]
            ct=[composed(q,A,B)for q in W]
            ell=add(*([zero]*j+composed(p,A,B) for j,p in enumerate(ls)))
            rr=add(*([zero]*j+p for j,p in enumerate(rt)))
            rm0=add(rt[1],mul(rt[2],h))
            rm1=add(lt[0],mul(lt[1],Z),mul(rr,[-5*one/2,one/2]))
            um0=add(ct[0],mul(ct[1],h),mul(ct[2],v))
            um1=mul(ell,add(Z,[-c]))
            P=add(mul(rm0,um1),scale(mul(um0,rm1),-1))
            linear=0
            for y in cover(P,126):
                t=peval(A,y)/sep(peval(B,y))
                a0,a1,b0,b1=[peval(p,y)for p in (rm0,rm1,um0,um1)]
                eta=-a0/a1 if not a1.contains0() else -b0/sep(b1)
                if not ((a0+a1*eta).contains0() and (b0+b1*eta).contains0()):continue
                assert c4_gate(y,peval(Z,y),t,c,d,Q,JQ,oldT,eta)>=Ball.unit
                linear+=1
            counts.append((eta_zero,linear))
    assert counts==[(6,9),(4,5),(6,7),(4,5)]
    print("Fourth-old, third live 1 (balanced):",sum(a+b for a,b in counts),"strict cuts")

def dpivot(rows):
    A=[r[:] for r in rows]
    ans=one;n=len(A)
    for j in range(n):
        fol=max(range(j,n),key=lambda i:0 if A[i][j].contains0() else min(abs(A[i][j].lo),abs(A[i][j].hi)))
        if A[fol][j].contains0():
            m=ans.bound()
            for row in A[j:]:
                m=-((-m*sum(v.bound()for v in row[j:]))//Ball.unit)
            return Ball(-m,m)
        if fol!=j:
            ans=-ans;A[j],A[fol]=A[fol],A[j]
        pivot=A[j][j]
        ans*=pivot
        for i in range(j+1,n):
            if not A[i][j].bound():continue
            k=A[i][j]/pivot
            for l in range(j+1,n):
                A[i][l]-=k*A[j][l]
    return ans

def result(a,b):
    n,m=len(a)-1,len(b)-1
    return dpivot([[zero]*j+a+[zero]*(m-j-1)for j in range(m)]+[
                    [zero]*j+b+[zero]*(n-j-1)for j in range(n)])

def interp(vals,start):
    out=[zero]*len(vals)
    basis=[one]
    for i in range(len(vals)):
        w=vals[0]/factorial(i)
        for j,a in enumerate(basis):
            out[j]+=w*a
        basis=mul(basis,[-(start+i),one])
        vals=[b-a for a,b in zip(vals,vals[1:])]
    return out


def zm(a,b):
    out=[[zero] for _ in range(len(a)+len(b)-1)]
    for i,p in enumerate(a):
        for j,q in enumerate(b):
            out[i+j]=add(out[i+j],mul(p,q))
    return out
def yxtrans(a):
    return [list(p)for p in zip(*a)]
def make_rows(A,B,f,beta,r,Lr,W,ls,c):
    H=za(A,zt(B,[zero,one]))
    BZ=za(A,zs(zt(B,[2*one,one]),-1))
    j0=za(zs(B,f[1]),zs(H,f[2]))
    j1=za(zt(B,[beta[0],-one]),zs(A,beta[1]),zt(BZ,f))
    k0=za(zm(B,zn(r[1])),zm(H,zn(r[2])))
    k1=za(zm(B,zn(Lr[0])),zm(A,zn(Lr[1])),zm(BZ,yxtrans(r)))
    u0=za(zm(B,zn(W[0])),zm(H,zn(W[1])),zm(zt(A,[zero,one]),zn(W[2])))
    u1=zm(za(A,zs(B,-c)),ls)
    return (j0,j1),(k0,k1),(u0,u1)
def minors(rows):
    j0,j1=rows[0]
    k0,k1=rows[1]
    u0,u1=rows[2]
    return (za(zm(j0,k1),zs(zm(k0,j1),-1)),za(zm(j0,u1),zs(zm(u0,j1),-1)))
def eval_y(rows,y):
    return [peval(f,y)for f in rows]
def eval_Bi(rows,y,t):
    return peval(eval_y(rows,y),t)


def unbalanced_third_one():
    counts=[]
    for pair in pairs[1:]:
        for c,d in (pair,pair[::-1]):
            Q=hull([c,d]); JQ=JN(Q)
            base_hull=mul(Q,[-one,one])
            m0,m1,m2,m3=[M([zero]*j+base_hull)for j in range(4)]
            A=[[m3,-m2],[-m2,m1]]
            B=[[m2,-m1],[-m1,m0]]
            dm=sep(m0*m2-m1*m1)
            S0=(m0*m3-m1*m2)/dm
            N0=(m1*m3-m2*m2)/dm
            pole=[N0,-S0,one]
            gap=sqball(S0*S0-4*N0)
            yp,tp=(S0-gap)/2,(S0+gap)/2
            for oldT in (False,True):
                f,beta,r,Lr,W,ls=u_w(c,d,Q,JQ,oldT)
                args=(f,beta,r,Lr,W,ls,c)
                rows=make_rows(A,B,*args)
                p,h=minors(rows)
                p=[through(q,5)for q in p]
                assert (len(p),len(h))==((3,4) if oldT else (5,5))
                assert all(len(q)<=7 for q in h)

                # Degree loss at the simple scalar root at infinity.
                E_inf=m1/sep(m0)
                cross=add(scale(r[2],f[1]),scale(r[1],-f[2]))
                sep(peval(cross,E_inf)); sep(-m2+m1*E_inf)
                leading=[q[4] if len(q)>4 else zero for q in p]
                sep(leading[-1])

                # On the scalar-pole fibers p,h contain (E-E0)^2.
                for yy,tt in ((yp,tp),(tp,yp)):
                    a1=-m2+m1*yy; b1=sep(-m1+m0*yy)
                    p1,h1=minors(make_rows([[a1]],[[b1]],*args))
                    pp,hh=eval_y(p1,yy),eval_y(h1,yy)
                    assert (len(pp),len(hh))==(len(p)-2,len(h)-2)
                    sep(pp[-1]); sep(peval(pp,tt)); sep(result(pp,hh))

                degree=(len(p)-1)*6+(len(h)-1)*4-10
                def project(y):
                    return result(eval_y(p,y),eval_y(h,y))/sep(peval(pole,y))**4
                start=-one*31/2
                P=interp([project(start+j)for j in range(degree+1)],start)
                assert (peval(P,start+degree+1)-project(start+degree+1)).contains0()
                ys=cover(P,145)
                lifted=checked=0
                for y in ys:
                    py,hy=eval_y(p,y),eval_y(h,y)
                    for t in cover(py if not py[-1].contains0() else hy,106):
                        if not(peval(py,t).contains0() and peval(hy,t).contains0()):continue
                        lifted+=1
                        z=eval_Bi(A,y,t)/sep(eval_Bi(B,y,t))
                        coeffs=[[eval_Bi(x,y,t)for x in row]for row in rows]
                        pivots=[(a,b)for a,b in coeffs if not b.contains0()]
                        assert pivots
                        e0,e1=max(pivots,key=lambda q:min(abs(q[1].lo),abs(q[1].hi)))
                        eta=-e0/e1
                        if not all((a+b*eta).contains0()for a,b in coeffs):continue
                        assert c4_gate(y,z,t,c,d,Q,JQ,oldT,eta)>=Ball.unit//128
                        checked+=1
                counts.append((len(ys),lifted,checked))
    assert counts==[(22,22,19),(10,10,7)]*3+[(22,22,19),(14,14,11)]
    print("Fourth-old, third live 1 (unbalanced):",sum(a for a,b,c in counts),
          "projected boxes and",sum(c for a,b,c in counts),"strict cuts")

if __name__=="__main__":
    fixed_endpoints()
    early_one()
    balanced_third_one()
    unbalanced_third_one()
    print("All fourth-old placements: 292 strict third-row cuts.")
