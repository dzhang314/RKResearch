#!/usr/bin/env python3
"""Finite regular old-penultimate projections and singular Hankel cuts."""
from itertools import permutations
from pathlib import Path
from runpy import run_path

assert __debug__
base=Path(__file__).resolve().parent
def hankel_guard():
    import sympy as S
    A=S.symbols("A0:5")
    z=S.Symbol("z")
    m=[A[j+1]-z*A[j] for j in range(4)]
    W=(m[1]**2-m[0]*m[2],m[1]*m[2]-m[0]*m[3],m[2]**2-m[1]*m[3])
    C=S.Matrix([[S.expand(v).coeff(z,j) for j in range(3)]for v in W])
    H=S.Matrix(3,3,lambda i,j:A[i+j])
    assert S.expand(C.det()+H.det()**2)==0

def sample(u):
    (Ball,one,zero,peval,sep,margin,hull,RT,VT,add,mul,scale,sub,quo,mu,M)=(
        u[k]for k in ("Ball","one","zero","peval","sep","margin","hull","RT","VT","add","mul","scale","sub","quo","mu","M"))
    a0=zero
    samples=[]
    old=(one,a0,2*a0-1)
    K,C=u["ap"]["old_data"](a0)
    f=mu(K)
    gamma=sep(K[2]*(C[1]+one/3))
    Q=hull(old)
    def model(P):
        F=add(*(scale(q,peval(P,x)/(sep(peval(K,x))*sep(peval(q,x))))
                  for i,x in enumerate(old) for q in [hull(old[:i]+old[i+1:])]))
        U=quo(sub(mul(K,F),P),Q)
        return F,sub(scale(mul(C,U),one/gamma),F)
    Xmodel=[zero,zero]+[v/(j+2)for j,v in enumerate(K)]
    FX,BX=model(Xmodel)
    UX=quo(sub(mul(K,FX),Xmodel),Q)
    PX=add([zero,one],BX)
    for i,j,l in permutations(range(3)):
        T,tau,d=(old[k]for k in (i,j,l))
        v=VT(T);r=RT(tau)
        vp=peval(v,d)
        P=sub(scale(r,vp),scale(v,peval(r,d)))
        F,B=model(P)
        k=peval(K,T)
        Q2=hull(tuple(x for n,x in enumerate(old)if n!=i))
        A0=[M([zero]*n+Q2) for n in range(5)]
        HD=u["ap"]["det"]([[A0[j+k] for k in range(3)]for j in range(3)])
        assert margin(vp)>8*Ball.unit and margin(B[2])>(1<<20)*Ball.unit
        assert margin(HD)>Ball.unit//256
        R=RT(T)
        FR,BR=model(R)
        UR=quo(sub(mul(K,FR),R),Q)
        r0,r1=-B[0]/sep(B[2]),-B[1]/sep(B[2])
        def const(k):return (k,zero)
        I,O=const(one),const(zero)
        def plus(a,b):return (a[0]+b[0],a[1]+b[1])
        def times(a,b):
            h=a[1]*b[1]
            return (a[0]*b[0]+h*r0,a[0]*b[1]+a[1]*b[0]+h*r1)
        def neg(a):return (-a[0],-a[1])
        Y=(zero,one)
        def eval_y(p):
            a=O
            for v in p[::-1]:
                a=plus(times(a,Y),const(v))
            return a
        def pscale(p,t):return [times(v,t)for v in p]
        def padd(p,q):return [plus(p[i]if i<len(p)else O,q[i]if i<len(q)else O)for i in range(max(len(p),len(q)))]
        mm=[[A0[n+1],-A0[n]]for n in range(4)]
        covA=sub(mul(mm[1],mm[1]),mul(mm[0],mm[2]))
        covB=sub(mul(mm[1],mm[2]),mul(mm[0],mm[3]))
        covC=sub(mul(mm[2],mm[2]),mul(mm[1],mm[3]))
        Oz=add(covC,scale(covB,-T),scale(covA,T*T))
        Cy=eval_y(C); fy=eval_y(f); Oy=eval_y(Oz)
        N=padd(list(map(const,covB)),pscale(list(map(const,covA)),(-T,-one)))
        Lambda=plus(times(const(gamma),eval_y(Q2)),neg(times(Cy,eval_y([K[1]+K[2]*T,K[2]]))))
        mask=padd(pscale(list(map(const,Oz)),Lambda),pscale(N,times(const(-k),Cy)))
        L=[plus(const(BR[1]),times(Y,const(BR[2]))),const(BR[2])]
        LX=[plus(const(PX[1]),times(Y,const(PX[2]))),const(PX[2])]
        nu=[(-2*one,-one),I]
        TR=padd(list(map(const,scale(UR,one/gamma))),pscale(nu,eval_y(BR)))
        HX=padd(padd([Y],list(map(const,scale(UX,one/gamma)))),pscale(nu,eval_y(PX)))
        def pmul(a,b):
            d=[O]*(len(a)+len(b)-1)
            for j,u0 in enumerate(a):
                for k,v0 in enumerate(b):
                    d[j+k]=plus(d[j+k],times(u0,v0))
            return d
        second=padd(pmul(LX,TR),pscale(pmul(HX,L),const(-one)))
        assert (len(mask),len(second))==(3,3)
        def wedge(j,k):
            return plus(times(mask[j],second[k]),neg(times(mask[k],second[j])))
        w20,w21,w10=wedge(2,0),wedge(2,1),wedge(1,0)
        h0,h1=plus(times(w20,w20),neg(times(w21,w10)))
        norm=h0*(h0+h1*r1)-h1*h1*r0
        samples.append(norm)
    assert len(samples)==6 and min(map(margin,samples))>(1<<23)*Ball.unit
    print("Affine sole terminal mask / old penultimate: six nonzero nested projections at a=0.")
def hankel_exceptional(u):
    (Ball,one,zero,peval,sep,margin,cover,hull,RT,VT,add,mul,scale,sub,M,
     tighten,xmul)=(u[k]for k in ("Ball","one","zero","peval","sep","margin","cover",
                                  "hull","RT","VT","add","mul","scale","sub","M","tighten","xmul"))
    ap=u["ap"]
    A=[zero,one]
    sites=([one],A,[-one,2*one])
    results=[]
    for j,T in enumerate(sites):
        Q2=[[one]]
        for i,x in enumerate(sites):
            if i!=j:
                Q2=xmul(Q2,[scale(x,-1),[one]])
        moments=[ap["xm"](Q2,i)for i in range(5)]
        H=ap["polynomial_det"]([[moments[r+c]for c in range(3)]for r in range(3)])
        degree=(6,2,2)[j]
        assert all(v.contains0()for v in H[degree+1:])
        H=H[:degree+1]
        sep(H[-1])
        aa=cover(H,95)
        assert len(aa)==(4,2,2)[j]
        ans=[]
        for ai in aa:
            a=tighten(H,ai)
            assert a is not None
            old=(one,a,2*a-1)
            K,_=ap["old_data"](a)
            gg=[sep(peval(K,x))for x in old]
            q=[peval(f,a)for f in moments]
            h=[[q[r+c]for c in range(3)]for r in range(3)]
            vecs=[[r[1]*t[2]-r[2]*t[1],r[2]*t[0]-r[0]*t[2],r[0]*t[1]-r[1]*t[0]]
                    for r,t in ((h[1],h[2]),(h[2],h[0]),(h[0],h[1]))]
            V=VT(old[j]);k=gg[j]
            def interpolate(P):
                return add(*(scale(q2,peval(P,x)/(gi*sep(peval(q2,x))))for i,(gi,x)in enumerate(zip(gg,old))
                             for q2 in (hull(old[:i]+old[i+1:]),)))
            for jj,tau in enumerate(old):
                if jj==j:
                    continue
                d=old[3-j-jj]
                R=RT(tau)
                P=sub(scale(R,peval(V,d)),scale(V,peval(R,d)))
                F=interpolate(P)
                cuts=[sub(scale(P,peval(p,old[j])),scale(mul(p,F),k))for p in vecs]
                cm=max(margin(v)for row in cuts for v in row)
                ans.append(cm)
        results.extend(ans)
    assert len(results)==16 and min(results)>5*Ball.unit
    print("Singular terminal Hankel: 4+2+2 old-parameter boxes, 16 old-penultimate coefficient cuts.")

if __name__=="__main__":
    run_path(str(base/"sdirk16-triple-port.py"))
    from witness import Ball
    saved=Ball.bits,Ball.unit
    try:
        Ball.bits=896
        Ball.unit=1<<Ball.bits
        p=run_path(str(base/"sdirk16-nonsparse-linked-one-old-penultimate.py"))
        p["prepare"]()
        u=p["prepare"].__globals__
        u["u"]["omega_guard"]()
        hankel_guard()
        sample(u)
        hankel_exceptional(u)
    finally:
        Ball.bits,Ball.unit=saved
