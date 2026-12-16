#!/usr/bin/env python3
"""Fixed missing old second with exactly two nonzero old defects."""
from pathlib import Path
from runpy import run_path
from math import factorial

base=Path(__file__).resolve().parent
P=run_path(str(base/"sdirk16-weak-mean-nonproportional-fixed-missing.py"))
for name in ("Ball","hull","peval","prod","zero","one","model","RT","M","det","roots","root2",
             "P5","An","Fm","compile_F","interp","res","cover","sep","me","ee","mucheck"):
    globals()[name]=P[name]


def margin(H):
    sep(H)
    return min(abs(H.lo),abs(H.hi))


def endpoints(c):
    tc=RT(c)
    rT=[peval(K,c)for K in model]
    ts=roots(rT)
    assert len(ts)==2
    sep(ts[0]-ts[1])
    for t in ts:
        sep(t-c)
    return [(c,tc,True),*((t,RT(t),False)for t in ts)]


def degenerate(c,bank):
    y0=roots([2*c,-(c+4),one])
    assert len(y0)==2
    sep(y0[0]-y0[1])
    first=[]
    for z in y0:
        sep(z)
        sep(z-c)
        ky=-2*((c+1)*z-2*c)/sep(c*c-2*c+(4-c)*z)
        kz=((c-2)*z-2*c)/(c*c)
        sep(ky)
        for t,R,missing in bank:
            ry,rz,rc=R[0],peval(R,z),peval(R,c)
            H=(-c*ky*rz+z*ky*kz*rc-(z-c)*kz*ry if missing
               else (z-c)*kz*ry+c*ky*rz)
            first.append(margin(H))
    zs=cover([-24*c*c,30*c+6*c*c,-6-6*c,one],85)
    second=[margin(peval(R,z))for z in zs for t,R,missing in bank]
    return first,second


def mul(A,B):
    C=[zero]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):
            C[i+j]+=a*b
    return C


def complete(c,y,z,t,R,missing,ky,kz):
    def pi(x,dy,dz):
        return ky*dy+(x-y)*(kz*dz-ky*dy)/(z-y)
    if not missing:
        B5=hull([y,z,c,one,t])
        u=M([zero]+B5)/sep(M(B5))
        labels=[y,z,c,one,u,t]
        third=(3,4)
    else:
        fixed=[y,z,one,c]
        L=hull(fixed)
        def rows(Q):
            dy,dz,dc=[M(mul(hull(fixed[:i]+fixed[i+1:]),Q))for i in (0,1,3)]
            return (M(mul(L,Q)),(dc-pi(c,dy,dz))*peval(R,c)
                    -prod(c-v for v in fixed[:3])*peval(Q,c))
        a,b,d=[rows([zero]*j+[one])for j in range(3)]
        D=sep(a[0]*b[1]-a[1]*b[0])
        q0=(b[0]*d[1]-b[1]*d[0])/D
        q1=(a[1]*d[0]-a[0]*d[1])/D
        assert (q1*q1-4*q0).lo>0
        u,v=roots([q0,q1,one])
        labels=[y,z,one,u,v,c]
        third=(2,3,4)
    for i,x in enumerate(labels):
        for v in labels[:i]:
            sep(x-v)
    Ds=[sep(M(hull(labels[:i]+labels[i+1:])))for i in range(6)]
    K=hull([c,y,z])
    ans=[]
    for j in third:
        u=labels[j]
        ku=pi(u,Ds[0],Ds[1])/Ds[j]
        H=((y-c)*ky*mucheck(u,K)-(u-c)*ku*mucheck(y,K)
           +ky*ku*(u-y)*mucheck(c,K))
        ans.append(margin(H))
    return ans


def regular(c,bank,*,completion=complete,depth=85):
    projected=candidates=0
    counts=[[],[]]
    Pc=compile_F(P5,c,[zero]*5)
    for t,R,missing in bank:
        if missing:
            RR=R
            F=Fm
        else:
            F=An
            H=[zero]*4
            H[-1]=R[-1]
            for j in (2,1,0):
                H[j]=R[j+1]+c*H[j+1]
            RR=H+[zero]
        sep(RR[4]if missing else RR[3])
        Fc=compile_F(F,c,RR)
        pn=lambda y:[peval(f,y)for f in Pc]
        fn=lambda y:[peval(f,y)for f in Fc]
        nodes=[one*j/2 for j in range(-6,8)if j!=0]
        coeff=interp(lambda y:res(pn(y),fn(y))/(y**4*(y-c)**8),nodes)
        ys=cover(coeff,depth)
        projected+=len(ys)
        for y in ys:
            sep(y)
            sep(y-c)
            for z in roots(fn(y)):
                if not peval(pn(y),z).contains0():
                    continue
                sep(z-c)
                sep(z-y)
                candidates+=1
                mat=[me(y),me(c),ee(y),ee(c)]
                D=sep(det(mat))
                n=[det(mat[:i]+[me(z)]+mat[i+1:])for i in range(4)]
                kz=sep(-n[1]*(y-c)/(D*(z-y)))
                ky=sep(-n[1]*(z-c)/(n[0]*(z-y))if not n[0].contains0()else -n[3]/sep(n[2]))
                counts[missing]+=completion(c,y,z,t,R,missing,ky,kz)
    return projected,candidates,counts


if __name__=="__main__":
    assert __debug__
    counts=[[],[],[],[]]
    n=m=0
    for c in (2-root2,2+root2):
        bank=endpoints(c)
        a,b=degenerate(c,bank)
        x,y,(p,q)=regular(c,bank)
        n+=x;m+=y
        for C,D in zip(counts,(a,b,p,q)):
            C+=D
    print("Exactly one missing old defect at a:",n,m,"cuts",
          [len(a)for a in counts],"floors",[min(a).bit_length()-Ball.bits-1 for a in counts],flush=True)
    assert n==m==34 and [len(a)for a in counts]==[12,18,40,42]
    assert all(min(v)>1 << (Ball.bits+e)for v,e in zip(counts,(5,-2,-7,-26)))
