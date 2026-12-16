#!/usr/bin/env python3
"""The second non-old clock has nonzero defect: sole mask T=a, third live 1."""
from pathlib import Path
from runpy import run_path
from sympy import QQ
from sympy.polys.rings import ring
from math import isqrt
assert __debug__
base=Path(__file__).resolve().parent
def shape_guard():
    from sympy import symbols,expand
    y,z,C,q,d1,d2,E,kappa=symbols("y z C gammaQT d1 d2 E kappa")
    s,n=C*E-q*d1,C*y*E-q*d2
    assert expand(n-y*s+q*(d2-y*d1))==0
    assert expand((n-z*s).subs({E:kappa*(d2-z*d1),q:C*kappa*(y-z)}))==0
    al,u,v,nu,R,B,p=symbols("alpha Ur Ux nu Ri Br p")
    ex,er,Ai=y+v+nu*p,u+nu*B,al*B-R*p
    assert expand(al*er-R*ex-nu*Ai-al*u+R*(y+v))==0

def symbolic():
    R,a,*moments=ring("a,m0,m1,m2,m3,m4,m5,m6",QQ)
    Xr,X=ring("X",R.to_domain())
    GG=Xr.ground_new
    D=a**3-7*a*a+10*a-2
    S2=a*a-4*a+2
    H=(a-3)*(a-2)**2*(a-1)**3
    Eb=4*a**3-24*a*a+39*a-17
    cs=3*S2*D
    kn=D*(-X*X+4*X-2)-2*GG(3*a-5)*(X-1)*(X-GG(a))
    n1,n2=kn[1,],kn[2,]
    h=n2-3*D
    cn=GG(cs+3*S2*n1/2+S2*h+h)+GG(S2*n2-h)*X
    b=2*a-1
    T=a
    Fs=(a-1)**2*S2*Eb
    B=2*D*H*(a-1)**2*S2
    Q=(X-1)*(X-GG(a))*(X-GG(b))
    QT=Q.exquo(X-GG(T))
    J=lambda p:Xr.from_dict({(j+1,):c/(j+1)for (j,),c in p.items()})
    mu=lambda p:J(p)-p
    M=lambda p:sum(c*moments[j]for (j,),c in p.items())
    Dt=lambda p:M((X-GG(T))*mu(p))
    assert GG(cs)*mu(kn)+cn*kn==2*GG(H)*Q
    Ek=Dt(QT*kn)
    d1,d2=Dt(Q),Dt(X*Q)
    qq=[M(X**j*Q)for j in range(4)]
    gg=[M(X**j*QT*kn)for j in range(3)]
    vals=[GG(d2*gg[j]-Ek*qq[j+1])+GG(Ek*qq[j]-d1*gg[j])*X for j in range(3)]
    Fz=vals[0]*vals[2]-vals[1]**2
    ax=mu(X*kn).evaluate(X,R.one)
    fx=mu(kn).evaluate(X,R.one)
    p0,p1,p2=2*(a-2)*(a-1)*(2*a-3),-2*(a+1)*(3*a-5),3*a-5
    ux=GG((a-2)*(a-1)*(2*a-3))+GG(-3*(a-1)*(2*a*a-10*a+11))*X
    Hx=(2*ux+(X-2)*GG(p0),
        GG(4*Eb-p0)+(X-2)*GG(p1),
        (X-2)*GG(p2)-GG(p1),
        -GG(p2))
    def oldmodel(P):
        Fn=GG(S2*Eb*P.evaluate(X,R.one))*Q.exquo(X-1)+GG(2*Eb*P.evaluate(X,a))*QT-GG(D*P.evaluate(X,b))*Q.exquo(X-GG(b))
        return (kn*Fn-2*GG(D*Fs)*P).exquo(Q),Fn
    for p in (J(X*kn),):
        uj,fj=oldmodel(p)
        assert GG(cs*Eb)*uj==GG(2*D*H*Fs)*ux
        # Equivalent to 4 Eb * (X+B_{J(XK)}) = p0+p1 X+p2 X².
        assert GG(Eb)*(cn*uj-2*GG(H)*fj)+GG(D*H*Fs)*(4*GG(Eb)*X-GG(p0)-GG(p1)*X-GG(p2)*X*X)==0
    Os=[]
    for j in range(5):
        Uj,_=oldmodel(X**j)
        E0=GG(ax*cs)*Uj-GG(B)*ux
        E1=-GG(fx*cs)*Uj-GG(B*2*Eb)
        Os.extend((E0,E1))
    # Recenter z=1+D Z. All divisions occur in the symbolic a/moment ring.
    common=(a-1)**2*D*S2
    FS=[Fz.evaluate(X,R.one).exquo(D*D),
        (Fz[1,]+2*Fz[2,]).exquo(D),Fz[2,]]
    ES=[[u.evaluate(X,R.one).exquo(common*D),u[1,].exquo(common)]for u in Os]
    assert [v.degree(a)for v in FS]==[8,11,14]
    assert all(h[0].degree(a)<=6 and h[1].degree(a)<=9 for h in ES)
    HX=[[sum(p.values()),D*p.get((1,),R.zero)]for p in Hx]
    # Preserve the exact zero second coefficient of y³.
    HX[-1]=HX[-1][:1]
    return FS,ES,HX

def cover_zero_second_defect(u,linked_data):
    shape_guard()
    (Ball,one,zero,peval,sep,margin,add,mul,scale,sub,cover,tighten,M,xmul,xap,xsc)=(
        u[k]for k in ("Ball","one","zero","peval","sep","margin","add","mul","scale","sub","cover",
                      "tighten","M","xmul","xap","xsc"))
    F,e,h=symbolic()
    def enclosure(p):
        nd=p.degree(p.ring.gens[0])
        if not p:return [zero]
        out=[zero]*(nd+1)
        for (j,*mp),c in p.items():
            w=int(c.numerator)*one/int(c.denominator)
            for i,n in enumerate(mp):w*=powers[i][n]
            out[j]+=w
        return out
    powers=[[m**j for j in range(5)]for m in (M([zero]*i+[one])for i in range(7))]
    F,e,h=(list(map(enclosure,F)),[list(map(enclosure,q))for q in e],
           [list(map(enclosure,q))for q in h])
    rr=list(zip(u["R0"],u["R1"],u["R2"]))
    E0,E1=(xap(*(xsc(e[j+i],r)for j,r in zip(range(0,10,2),rr)))for i in range(2))
    W=[one]
    def xp(p,n):
        v=[W]
        for _ in range(n):v=xmul(v,p)
        return v
    G=xap(*(xmul(h[j],xmul(xp(E1,3-j),xp(xsc(E0,[-one]),j)))for j in range(4)))
    assert len(F)==3 and len(G)==5
    assert list(map(len,F))==[9,12,15]
    assert list(map(len,G))==[28,31,34,37,40]
    ap=u["ap"]
    result=ap["polynomial_det"](ap["sylvester"](F,G))
    assert len(result)==111
    sep(result[-1])
    boxes=cover(result,75)
    assert len(boxes)==58
    RT,hull,mu=(u[k]for k in ("RT","hull","mu"))
    lift0=0
    cuts=[]
    for ab in boxes:
        # The unrefined interval remains a certified cover on failure.
        a=tighten(result,ab)
        if a is None:
            a=ab
        for g in (a-1,a-2,a-3,3*a-5,a*a-4*a+2,a**3-7*a*a+10*a-2,4*a**3-24*a*a+39*a-17):
            sep(g)
        T=a
        olds=(one,a,2*a-one)
        K,C,gamma,Q,model,_=linked_data(u,olds)
        QT=hull((one,2*a-one))
        sep(peval(K,T))
        Del=lambda P:M(mul([-T,one],mu(P)))
        EK=Del(mul(QT,K))
        d1,d2=Del(Q),Del([zero]+Q)
        qq=[M([zero]*j+Q)for j in range(4)]
        rr=[M([zero]*j+mul(QT,K))for j in range(3)]
        L=[[d2*rr[j]-EK*qq[j+1],EK*qq[j]-d1*rr[j]]for j in range(3)]
        F2=sub(mul(L[0],L[2]),mul(L[1],L[1]))
        c0,c1,c2=F2
        sep(c2)
        disc=c1*c1-4*c0*c2
        assert disc.lo>0
        sq=Ball(isqrt(disc.lo*Ball.unit),isqrt(disc.hi*Ball.unit)+1)
        Zs=((-c1+sq)/(2*c2),(-c1-sq)/(2*c2))
        sep(Zs[0]-Zs[1])
        lift0+=2
        f=mu(K)
        X=[zero,one]
        JX=[zero,zero]+[v/(j+2)for j,v in enumerate(K)]
        Ux,Bx=model(JX)
        p=add(X,Bx)
        R=RT(T)
        Ur,Br=model(R)
        O=u["omega_polynomial"](qq,lambda a,b:a*b,lambda a,b:a-b)
        for z in Zs:
            HX=add([peval(Ux,z),one],mul([z-2,-one],p))
            assert len(HX)==4
            sep(HX[-1])
            for yi in cover(HX,70):
                y=tighten(HX,yi)
                if y is None:y=yi
                Cy=peval(C,y)
                alpha=peval(JX,one)-peval(K,one)-y*peval(f,one)
                Ai=peval(Br,y)*alpha-peval(R,one)*peval(p,y)
                TR=peval(Ur,z)+(z-y-2)*peval(Br,y)
                N0=Cy*peval(O,y)*peval(K,z)+peval(f,y)*peval(O,z)
                Y0=EK*Cy*(y-z)-gamma*peval(QT,y)*(d2-z*d1)
                cuts.append(max(map(margin,(Ai,TR,N0,Y0))))
    assert lift0==116 and len(cuts)==312 and min(cuts)>Ball.unit//(1<<30)
    print("Affine sole mask T=a / third 1 / non-old penultimate: 58 old boxes, 116 second lifts, 312 first-lift cuts >2^-30.")

if __name__ == "__main__":
    run_path(str(base/"sdirk16-triple-port.py"))
    from witness import Ball
    saved=Ball.bits,Ball.unit
    try:
        Ball.bits=896
        Ball.unit=1<<896
        p=run_path(str(base/"sdirk16-nonsparse-linked-one-old-penultimate.py"))
        p["prepare"]()
        u=p["prepare"].__globals__
        u["u"]["omega_guard"]()
        h=run_path(str(base/"sdirk16-affine-masked-terminal-hankel.py"))
        cover_zero_second_defect(u,h["linked_data"])
    finally:
        Ball.bits,Ball.unit=saved
