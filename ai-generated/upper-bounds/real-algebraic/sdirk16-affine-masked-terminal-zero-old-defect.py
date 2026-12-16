#!/usr/bin/env python3
"""Affine sole terminal mask with zero third old defect: exact fibre checks."""
from pathlib import Path
from runpy import run_path

assert __debug__
base=Path(__file__).resolve().parent

def run():
    linked=run_path(str(base/"sdirk16-nonsparse-linked-one-old-penultimate.py"))
    linked["prepare"]()
    u=linked["prepare"].__globals__
    (Ball,one,zero,peval,sep,margin,cover,hull,RT,VT,add,mul,scale,sub,quo,mu,M,tighten)=(
        u[k]for k in ("Ball","one","zero","peval","sep","margin","cover","hull","RT","VT",
                      "add","mul","scale","sub","quo","mu","M","tighten"))
    u["u"]["omega_guard"]()
    ap=u["ap"]
    square_root=u["p"]["square_root"]
    exceptional=[one*i for i in (-17,39,-24,4)]
    aa=cover(exceptional,100)
    assert len(aa)==3
    direct,old_cuts,new_cuts=[],[],[]
    n_old_first,n_new_first=0,0

    def quadratic_roots(P):
        assert len(P)==3
        den=2*sep(P[2])
        w=square_root(P[1]*P[1]-4*P[2]*P[0])
        return (-P[1]-w)/den,(-P[1]+w)/den

    for ai in aa:
        a=tighten(exceptional,ai)
        assert a is not None
        sep(a-1)
        old=(one,a,2*a-1)
        b=old[2]
        Q=hull(old)
        Q2=hull(old[:2])
        K,C=ap["old_data"](a)
        gamma=sep(K[2]*(C[1]+one/3))
        assert peval(K,b).contains0()
        f=mu(K)
        f2=quo(f,[-b,one])
        qm=[M([zero]*j+Q)for j in range(4)]
        bm=[[qm[j+1],-qm[j]]for j in range(3)]

        for ti in (0,1):
            T,d=old[ti],old[1-ti]
            V=VT(T)
            k=sep(peval(K,T))
            QT=hull(old[:ti]+old[ti+1:])
            Am=[M([zero]*i+QT)for i in range(5)]
            m=[[Am[i+1],-Am[i]]for i in range(4)]
            A=sub(mul(m[1],m[1]),mul(m[0],m[2]))
            B=sub(mul(m[1],m[2]),mul(m[0],m[3]))
            G=sub(mul(m[2],m[2]),mul(m[1],m[3]))
            O=add(G,scale(B,-T),scale(A,T*T))

            def second_cut(y,z):
                cy,cz=peval(C,y),peval(C,z)
                fy,fz=peval(f,y),peval(f,z)
                oy,oz=peval(O,y),peval(O,z)
                q=cy*oy
                pz=fy*oz
                return (peval(f2,y)*(-q*peval(K,z)-pz+(z-y-2)*(q*fz-cz*pz))
                        +gamma*pz*peval(Q2,z))

            # Penultimate b: its model vanishes both at b and at d.
            R=RT(b)
            direct.append(peval(R,b)*peval(V,d)-peval(R,d)*peval(V,b))

            # Other old penultimate: the corrected polynomial interpolates
            # at 1,a and has forced zero at b. No division by K(b).
            R=RT(d)
            P=sub(scale(R,sep(peval(V,b))),scale(V,peval(R,b)))
            F=add(*(scale(L,peval(P,x)/(sep(peval(K,x))*sep(peval(L,x))))
                    for i,x in enumerate(old[:2])
                    for L in (hull(old[:i]+old[i+1:]),)))
            U=quo(sub(mul(K,F),P),Q)
            Bpen=sub(scale(mul(C,U),one/gamma),F)
            for y in quadratic_roots(Bpen):
                n_old_first+=1
                N=sub(B,scale(A,T+y))
                lam=gamma*peval(QT,y)-peval(C,y)*(K[1]+K[2]*(y+T))
                mask=sub(scale(O,lam),scale(N,k*peval(C,y)))
                for z in quadratic_roots(mask):
                    old_cuts.append(second_cut(y,z))

            # Non-old penultimate: eliminate its quadratic model coefficient
            # before any clock lifting.
            Delta=lambda R:M(mul([-T,one],mu(R)))
            dq0,dq,dqx=Delta(QT),Delta(Q),Delta([zero]+Q)
            rho=quo(sub(scale(f,-one/k),C),[-T,one])
            D=[dqx,-dq]
            ls=[add(mul(C,sub(scale(D,Am[j]),scale(bm[j],dq0))),
                    scale(rho,dqx*qm[j]-dq*qm[j+1]))for j in range(3)]
            L0,L1,L2=ls
            for x in cover(L0,105):
                sep(peval(L1,x))
            den=sub(mul(L0,bm[1]),mul(L1,bm[0]))
            num=sub(mul(L0,bm[2]),mul(L1,bm[1]))
            proj=sub(mul(L0,L2),mul(L1,L1))
            assert len(proj)==5 and margin(proj[-1])
            yy=cover(proj,100)
            assert len(yy)==4
            for y in yy:
                L=sep(peval(L0,y))
                w=peval(L1,y)/L
                z=peval(num,y)/sep(peval(den,y))
                assert all(margin(w-x)for x in (*old,y,z))
                n_new_first+=1
                new_cuts.append(second_cut(y,z))

    assert (len(direct),n_old_first,len(old_cuts),n_new_first,len(new_cuts))==(6,12,24,24,24)
    assert min(map(margin,direct))>3000*Ball.unit
    assert min(map(margin,old_cuts+new_cuts))>Ball.unit//(1<<13)
    print("Affine sole terminal mask, K(b)=0: 3 parameter boxes, 6 direct old-penultimate cuts.")
    print("12 old-penultimate first lifts, 24 old and 24 non-old penultimate commutator cuts.")

if __name__=="__main__":
    run_path(str(base/"sdirk16-triple-port.py"))
    from witness import Ball
    saved=Ball.bits,Ball.unit
    try:
        Ball.bits=896
        Ball.unit=1<<Ball.bits
        run()
    finally:
        Ball.bits,Ball.unit=saved
