#!/usr/bin/env python3
"""Exact old C-zero exceptions for the affine old-pair chart."""
from pathlib import Path
from runpy import run_path

assert __debug__
base = Path(__file__).resolve().parent
zt = run_path(str(base / "sdirk16-nonsparse-affine-zero-third.py"))
p, ap = zt["p"], zt["ap"]
project, old_data = zt["terminal_project"], ap["old_data"]
Ball, one, zero, M, hull, mul, add, scale, peval, RT, xp, mu, sep, margin, cover = (
    p[k] for k in ("Ball", "one", "zero", "M", "hull", "mul", "add",
                   "scale", "peval", "RT", "xp", "mu", "sep", "margin", "cover")
)
R0, R1, R2, JN = (p["prior"][k] for k in ("R0", "R1", "R2", "JN"))

def neg(P):
    return scale(P,-1)

def quotient(F,Q):
    u=F[:]
    out=[zero]*(len(F)-len(Q)+1)
    for i in range(len(out)-1,-1,-1):
        out[i]=u[i+len(Q)-1]
        for j,v in enumerate(Q):
            u[i+j]-=out[i]*v
    assert all(x.contains0() for x in u)
    return out

def correction(K,Q,old,Jf):
    p=[zero]
    for i,x in enumerate(old):
        Qi=hull([y for j,y in enumerate(old) if i!=j])
        p=add(p,scale(Qi,-peval(Jf,x)/(sep(peval(K,x))*sep(peval(Qi,x)))))
    return p,quotient(add(Jf,mul(K,p)),Q)

def reconstruction(old,K,w,T,tau,t):
    sites=old+[T,tau,w]
    for i,x in enumerate(sites):
        for y in sites[:i]:
            sep(x-y)
    R=RT(T)
    Dw=sep(M(hull(old+[T,tau])))
    tail=hull([T,tau])
    out=zero
    for i,x in enumerate(old):
        Qi=hull([y for j,y in enumerate(old) if i!=j])
        gx=sep(peval(K,x))
        kdd=K[1]+K[2]*(w+x)
        Ni=M(mul(Qi,tail))
        out+=peval(R,x)/sep(peval(Qi,x))*(Dw*(kdd-t*peval(Qi,w))/gx+Ni)
    return Dw,R,out

def verify():
    polys=[([1,-7,4],2),([-6,45,-90,60,-14,1],5),([-9,23,-14,2],3)]
    old_cuts=[]; fresh_cuts=[]; rank_cuts=[]; third_cuts=[]
    for k,(poly,count) in enumerate(polys):
        aa=cover([Ball.fromval(v) for v in poly],110)
        assert len(aa)==count
        for a in aa:
            old=[one,a,2*a-1]
            c=old[k]
            K,C=old_data(a)
            Q=hull(old)
            gamma=sep(K[2]*(C[1]+one/3))
            gc=sep(peval(K,c))
            assert peval(C,c).contains0()
            JQ=JN(Q); Jf=JN(mul(xp(c),K))
            px,bx=correction(K,Q,old,JN([zero]+K))
            pq,bq=correction(K,Q,old,JQ)
            pf,bf=correction(K,Q,old,Jf)

            for j,z in enumerate(old):
                if j==k:
                    continue
                Cz=sep(peval(C,z))
                Azc=1+(z-c-2)*Cz
                gz=sep(peval(K,z))
                if k<2:
                    old_cuts.append(gc*peval(JQ,z)-Azc*gz*peval(JQ,c))
                else:
                    old_cuts.append(gc*(peval(Jf,z)-(z-c)*gz)-Azc*gz*peval(Jf,c))

                Az=[1+(z-2)*Cz,-Cz]
                H=add(mul(Az,add(scale(mul(C,bx),1/gamma),neg(px),[zero,-one])),
                      [peval(px,z)+z,-Cz])
                ww=cover(H,105)
                for w in ww:
                    T,tau=project(old,w)
                    t=gamma/sep(peval(C,w))
                    Dw,R,U=reconstruction(old,K,w,T,tau,t)
                    fresh_cuts.append(Dw*t*peval(R,z)/gz+peval(Az,w)*U)

            A=add([one],mul(xp(c+2),C))
            B=scale(xp(c+2),gamma)
            if k<2:
                corr,rhs,val=pq,add(bq,[-one]),-peval(JQ,c)
            else:
                corr,rhs,val=add(pf,xp(c)),bf,-peval(Jf,c)
            D=add(scale(A,val),scale(corr,-gc))
            tn=add(scale(B,val),scale(rhs,-gc))
            xn=add(mul(A,rhs),neg(mul(B,corr)))
            ww=cover(quotient(D,xp(c)),105)
            assert len(ww)==1
            rank_cuts.append(peval(tn,ww[0]))

            E0=[M(mu([zero]+Q)),-M(mu(Q))]
            E1=[M([zero]+mu([zero]+Q)),-M([zero]+mu(Q))]
            e00,e01,e11=mul(E0,E0),mul(E0,E1),mul(E1,E1)
            def Rh(x):
                return add(scale(e00,peval(R0,x)),scale(e01,peval(R1,x)),
                           scale(e11,peval(R2,x)))
            tW=mul(xp(c),tn)
            for j,y in enumerate(old):
                if j==k:
                    continue
                L1=add(scale(D,peval(Jf,y)-(y-c)*peval(K,y)),scale(tW,-peval(JQ,y)))
                L2=add(scale(D,peval(Jf,c)),scale(tW,-peval(JQ,c)))
                H=add(mul(L1,Rh(c)),neg(mul(L2,Rh(y))))
                ww=cover(quotient(H,xp(c)),105)
                for w in ww:
                    T,tau=project(old,w)
                    d=sep(peval(D,w))
                    t,chi=peval(tn,w)/d,peval(xn,w)/d
                    Dw,R,U=reconstruction(old,K,w,T,tau,t)
                    third_cuts.append(chi*Dw*sep(peval(R,c))-U)
    for C,count,k in ((old_cuts,20,17),(fresh_cuts,58,8),
                      (rank_cuts,10,9),(third_cuts,52,8)):
        assert len(C)==count and min(map(margin,C))>Ball.unit//(1<<k)
    print("Affine C-zero exception: 20 old-second, 58 first-fresh, 10 rank, 52 third-row cuts.")

if __name__ == "__main__":
    verify()
