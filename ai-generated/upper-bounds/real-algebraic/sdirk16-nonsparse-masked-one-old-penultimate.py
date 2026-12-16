#!/usr/bin/env python3
"""Complementary T=1 mask, two non-old first rows, and old tau."""
from pathlib import Path
from runpy import run_path

assert __debug__
base=Path(__file__).resolve().parent
p1=run_path(str(base/"sdirk16-nonsparse-masked-one-two-fresh.py"))
p,ap=p1["p"],p1["ap"]
Ball,one,zero,peval,sep,margin,cover,RT,add,mul,scale,sub,xap,xsc,xneg,xmul,mv,detpoly,syl,quo,at,mm=(
    p1[k]for k in ("Ball","one","zero","peval","sep","margin","cover","RT","add","mul","scale",
                  "sub","xap","xsc","xneg","xmul","mv","detpoly","syl","quo","at","mm"))

def old_tau_extra():
    a=[zero,one]; b=[4*one,-one]
    R0,R1,R2,VT=(p["prior"][k]for k in ("R0","R1","R2","VT"))
    def cv(x):return [[v]for v in x]
    def ep(F,x):
        q=F[-1]
        for v in F[-2::-1]:q=add(mul(q,x),v)
        return q
    R=[add([u],scale(a,v),scale(mul(a,a),w))for u,v,w in zip(R0,R1,R2)]
    V=cv(VT(one))
    vb=ep(V,b);rb=ep(R,b)
    P=xap(xsc(R,vb),xneg(xsc(V,rb)))
    def Bmodel(F):
        r0,r1,r2,r3,r4=F;Rs=add(*F)
        u0=scale(add(r1,r2,scale(r3,-1),scale(r4,-9),scale(Rs,-3)),-one/2)
        u1=scale(add(r2,scale(r3,5),scale(r4,19),Rs),-one/2)
        b2=add(scale(u1,-1),scale(r4,2))
        b1=add(scale(u1,3),scale(u0,-1),scale(r3,2),scale(r4,12))
        b0=add(scale(add(u0,u1),4),scale(Rs,-2))
        return [b0,b1,b2]
    BP=Bmodel(P)
    BT=Bmodel(cv(RT(one)))
    S=-BT[1][0]/sep(BT[2][0])
    alpha0=cover(vb,120)
    assert len(alpha0)==4
    for q in alpha0:sep(peval(rb,q))
    shift=add(BP[1],scale(BP[2],S))
    rr=cover(shift,120)
    def scalar(a,Y,Z):
        r=a*(4-a)
        s=(r-2)/2
        Q2=[r-3,-2*one,one]
        m=[sum(v*w for v,w in zip(Q2,mm[j:])) for j in range(5)]
        q=m[1:]
        omo=lambda t:(q[2]-t*q[1])**2-(q[1]-t*q[0])*(q[3]-t*q[2])
        C=lambda t:4*s-(s+2)*t
        K=lambda t:one/2+t-t*t/2
        M=lambda t:t*peval(Q2,t)-C(t)*K(t)
        U=m[3]-(Y+Z)*m[2]+Y*Z*m[1]
        W=m[4]-(Y+Z)*m[3]+Y*Z*m[2]
        L=m[2]-(Y+Z)*m[1]+Y*Z*m[0]
        Dt=U*U-W*L
        return 2*omo(Z)*M(Y)+C(Y)*Dt,omo(Y),Dt
    zero_vals=[]
    for q in rr:
        b0,b1,b2=at(BP,q)
        d=S*S-4*b0/sep(b2)

        ds=p["square_root"](d)
        Y,Z=(S+ds)/2,(S-ds)/2
        vals=[scalar(q,Y,Z)[0],scalar(q,Z,Y)[0]]
        zero_vals.extend(vals)

    r=mul(a,b)
    s=add(scale(r,one/2),[-one])
    Q2=[sub(r,[3*one]),[-2*one],[one]]
    C=[scale(s,4),add(scale(s,-1),[-2*one])]
    K=[one/2,one,-one/2]
    m=[mv(Q2,i)for i in range(5)]
    U=[m[3],scale(m[2],-5*one/2),scale(m[1],3*one/2)]
    W=[m[4],scale(m[3],-5*one/2),scale(m[2],3*one/2)]
    L=[m[2],scale(m[1],-5*one/2),scale(m[0],3*one/2)]
    q0,q1,q2,q3=m[1:]
    Om=[sub(mul(q2,q2),mul(q1,q3)),scale(sub(mul(q0,q3),mul(q1,q2)),3*one/2),
        scale(sub(mul(q1,q1),mul(q0,q2)),9*one/4)]
    MU=xap([[zero]]+Q2,xneg(xmul(C,cv(K))))
    E=xap(xsc(xmul(Om,MU),[2*one]),xmul(C,xap(xmul(U,U),xneg(xmul(W,L)))))
    assert all(v.contains0()for v in E[0])
    E=E[1:] # y=1 (also z=1) is forbidden.
    res=detpoly(syl(BP,E))
    assert len(res)==37
    invalid=[-14*one,6*one,3*one,-one]
    red=quo(res,invalid)
    ic=cover(invalid,125)
    assert len(ic)==3 and len(red)==34
    for q in ic:
        sep(peval(red,q))
        sep(peval([6*one,6*one,-3*one],q))
        sep(q*(4-q)-2)
        sep(q-3)
    hh=cover(red,128)
    linked_vals=[]
    for q in hh:
        co,ho=at(BP,q),at(E,q)
        for val in (q-one,q-2,q-3,q*(4-q)-2):sep(val)
        for Y in cover(co,108):
            if not peval(ho,Y).contains0():continue
            Z=3*Y/2;z=Z+1
            for val in (Y,Y+1-q,Y+q-3,Z+1-q,Z+q-3):sep(val)
            r=q*(4-q)
            s=(r-2)/2;h=3*s
            y=Y+1
            R=RT(one);(r0,r1,r2,r3,r4)=R;Rs=sum(R)
            F=[r0+r*(r3+5*r4+Rs),r1-(r+4)*r3-(4*r+20)*r4-4*Rs,r2+5*r3+(21-r)*r4+Rs]
            U=[-(r1+r2-r3-9*r4-3*Rs)/2,-(r2+5*r3+19*r4+Rs)/2]
            m0,d0,DT=scalar(q,Y,Z)
            hc=lambda j:4*s-(s+2)*j
            bT=hc(Y)*peval(U,y)-peval(F,y)
            az=h+(z-y-2)*hc(Z)
            qz=Z*(Z*Z-2*Z+r-3)
            kz=one/2+Z-Z*Z/2
            cut=(h*peval(F,z)+bT*az)*(2*d0*kz-DT)-2*d0*qz*(h*peval(U,z)+bT*(z-y-2))
            linked_vals.append(cut)

    assert (len(rr),len(zero_vals),len(hh),len(linked_vals))==(4,8,27,27)
    assert min(map(margin,zero_vals))>Ball.unit//64
    assert min(map(margin,linked_vals))>64*Ball.unit
    print("Old penultimate after two non-old first rows, masked terminal 1: "
          "4 model guards, 8 zero-tap cuts, 27 linked terminal-row cuts.")


if __name__=="__main__":
    p1["formal_guards"]()
    old_tau_extra()
