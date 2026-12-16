#!/usr/bin/env python3
"""Exact endpoint-coefficient and balanced regular fresh-terminal affine SDIRK10."""
assert __debug__
from pathlib import Path
from runpy import run_path
from sys import argv
provider=Path(__file__).resolve().with_name("sdirk16-affine-linked-terminal-one-old-a-exclusion.py")
u,_,Ball,linked=run_path(str(provider))["setup"](3584)
one,zero,sep,margin,cover,tighten,peval,hull,M,mu,add,mul,sub,scale=(
    u[k]for k in ("one","zero","sep","margin","cover","tighten","peval","hull","M","mu","add","mul","sub","scale"))
def syl(A,B):
    from itertools import permutations
    p,q=len(A)-1,len(B)-1
    M0=[[zero]*i+F[::-1]+[zero]*(n-i-1)
                                 for F,n in ((A,q),(B,p))for i in range(n)]
    out=zero
    for inds in permutations(range(p+q)):
        sign=sum(inds[i]>inds[j]for j in range(p+q)for i in range(j))&1
        t=-one if sign else one
        for i,k in enumerate(inds):t*=M0[i][k]
        out+=t
    return out
def interpolate(deg,fn,grid=None):
    x0,h=(-127*one/32,one/2) if grid is None else grid
    dif=[fn(x0+j*h)for j in range(deg+1)]
    R=[zero];P=[one]
    for j in range(deg+1):
        R=add(R,scale(P,dif[0]))
        if j<deg:
            dif=[(v-w)/(j+1)for w,v in zip(dif,dif[1:])]
            P=mul(P,[-(x0+j*h)/h,one/h])
    return R
def rows(A,j):
    old=[one,A,2*A-one];tau=old[j]
    Qt=hull(old[:j]+old[j+1:]);Q=mul(Qt,[-tau,one])
    q0,q1,q2,q3=[M([zero]*k+Q)for k in range(4)]
    l=[-q1,q0];b=[q2,-q1];c=[q3,-q2]
    J=[]
    for k in range(3):
        F=mu([zero]*k+Qt)
        J.append([M([zero]+F),-M(F)])
    A0,A1,A2=J
    return add(mul(l,A1),mul(b,A0)),add(mul(l,A2),mul(c,A0)),sub(mul(b,A2),mul(c,A1))
def root(P,bits=140):
    sep(P[-1])
    return [tighten(P,A) or A for A in cover(P,bits)]
quo=u["quo"]
def old_models(A,T):
    k,c=u["ap"]["old_data"](A);g=sep(k[2]*(c[1]+one/3))
    old=[one,A,2*A-one];Q=hull(old)
    poly=[]
    for i,xi in enumerate(old):
        P=hull(old[:i]+old[i+1:])
        poly.append(scale(P,one/sep(peval(k,xi)*peval(P,xi))))
    def mod(R):
        F=add(*(scale(P,peval(R,x))for P,x in zip(poly,old)))
        U=scale(quo(sub(mul(k,F),R),Q),one/g)
        return sub(mul(c,U),F),U
    PX,UX=mod([zero,zero]+[t/(j+2)for j,t in enumerate(k)])
    PX=add([zero,one],PX)
    BR,UR=mod(u["RT"](T))
    return k,c,mu(k),Q,PX,UX,BR,UR
def sweep(A,T):
    k,c,f,Q,PX,UX,BR,UR=old_models(A,T)
    q0,q1,q2,q3=[M([zero]*i+Q)for i in range(4)]
    b=q2-T*q1;l=sep(T*q0-q1)
    p=[(q3-T*q2)/l,-b/l]
    LX=[PX[1],PX[2]];LR=[BR[1],BR[2]]
    Fa=sub(mul(LX,sub([BR[0]],scale(p,BR[2]))),
           mul(LR,sub([PX[0]],scale(p,PX[2]))))
    assert Fa[-1].contains0();Fa=Fa[:2]
    d0=add(mul(LX,UR),scale(mul(LR,UX),-1),mul([-2*one,one],Fa))
    d1=add(scale(LX,-UR[1]),scale(LR,UX[1]-one),scale(Fa,-2))
    C=add(mul(d0,d0),mul([zero,one],mul(d0,d1)),mul(p,mul(d1,d1)))
    A2=mul(c,[b,l])+[zero]
    def wedge(s,p0):
        yr=lambda i,j:A2[i]*f[j]-f[i]*A2[j]
        return yr(0,1)+s*yr(0,2)+(s*s-p0)*yr(0,3)+p0*yr(1,2)+s*p0*yr(1,3)+p0*p0*yr(2,3)
    ns=ny=0
    cuts=[]
    assert len(C)==5
    sep(C[-1])
    for s0 in root(C):
        ns+=1
        p0=peval(p,s0)
        for y in root([p0,-s0,one]):
            ny+=1
            z=s0-y
            f0=peval(c,y)*peval([b,l],y)*peval(k,z)+peval(f,y)*peval([b,l],z)
            W=wedge(s0,p0)
            nu=z-y-2
            HX=y+peval(UX,z)+nu*peval(PX,y)
            HR=peval(UR,z)+nu*peval(BR,y)
            v,w=peval(LX,s0)*f0+HX*W,peval(LR,s0)*f0+HR*W
            t=max(margin(v),margin(w))
            cuts.append(t)
    assert all(t>Ball.unit//(1<<10) for t in cuts)
    return ns,ny
def audit(j):
    def projection(A):
        P,_,R=rows(A,j)
        return syl(P,R)
    R=interpolate(16 if j==0 else 12,projection)
    sep(R[-1])
    vals=root(R)
    alpha,ns,ny=0,0,0
    for A in vals:
        P,Q,W=rows(A,j)
        if max(margin(syl(P,Q)),margin(syl(Q,W))):
            continue
        cols=[P,Q,W]
        P=max(cols,key=lambda c:margin(c[-1]))
        for T in root(P):
            if any(margin(peval(F,T)) for F in cols):
                continue
            alpha+=1
            si,yi=sweep(A,T)
            ns+=si
            ny+=yi
    return len(vals),alpha,ns,ny


def balanced_symbolic():
    from sympy import Poly, symbols, cancel, expand, integrate, interpolate
    a,x=symbols("a X")
    b=2*a-1
    D=a**3-7*a*a+10*a-2
    S=a*a-4*a+2
    e=4*a**3-24*a*a+39*a-17
    h=3*a-5
    H=(a-3)*(a-2)**2*(a-1)**3
    K=-1+2*x-x*x/2-h*(x-1)*(x-a)/D
    J=lambda P:integrate(P,x)
    Kp=Poly(K,x)
    dd=2*Kp.nth(2)/3-1
    C=1+Kp.nth(1)+dd+dd*(x-1)/(2*K.subs(x,a))+2*Kp.nth(2)*x/3
    gamma=H/(3*S*D**2)
    Kn=cancel(2*D*K)
    Cn=cancel(3*S*D*C)
    fn=expand(J(Kn)-Kn)
    old=(1,a,b)
    Q=(x-1)*(x-a)*(x-b)
    PX=h*(x*x-2*(a+1)*x)+4*a**3-18*a*a+26*a-12
    BB=[]
    for i in range(5):
        R=x**i
        F=interpolate([(z,cancel(R.subs(x,z)/K.subs(x,z))) for z in old],x)
        U=cancel((K*F-R)/Q)
        BB.append(Poly(cancel(2*H*e/D*(C*U/gamma-F)),x))
    y,L,A=symbols("Y L A")
    Us=[]
    for i in range(5):
        R=x**i
        F=interpolate([(z,cancel(R.subs(x,z)/K.subs(x,z)))for z in old],x)
        U=cancel((K*F-R)/Q)
        Us.append(Poly(cancel(6*S*D*e*U),x))
    z=A-L*y
    nu=z-(y+2)*L
    X0=2*(a-2)*(a-1)*(2*a-3)
    X1=-6*(a-1)*(2*a*a-10*a+11)
    LX=h*(A-2*(a+1)*L)
    HX=4*e*y*L+X0*L+X1*z+nu*PX.subs(x,y)
    GG=[]
    for B,U in zip(BB,Us):
        LR=B.nth(1)*L+B.nth(2)*A
        HR=U.nth(0)*L+U.nth(1)*z+nu*B.as_expr().subs(x,y)
        G=Poly(cancel((LX*HR-HX*LR)/e),a,y,L,A)
        assert G.degree(a)<=6 and G.degree(y)<=3 and all(k+m==2 for (_,_,k,m),v in G.terms())
        GG.append([Poly(Poly(G.as_expr(),L,A).coeff_monomial(L**(2-k)*A**k),y,a)for k in range(3)])
    # Check contact gains at the old-scale ghost without generic moment specialization.
    c1=Poly(C,x).nth(1)
    omega=cancel(-C.subs(x,0)/c1)
    P=PX/(4*e)
    UX=(X0+X1*x)/(4*e)
    Z=symbols("Z")
    det=cancel((P.subs(x,Z)-P.subs(x,y))/(Z-y)-
               c1*(y+UX.subs(x,Z)+(Z-y-2)*P.subs(x,y)))
    n,d=cancel(det.subs(y,omega)).as_numer_denom()
    assert Poly(n,a,Z).rem(Poly(H,a,Z)).is_zero
    assert all(d.subs(a,t)!=0 and c1.subs(a,t)!=0 for t in (1,2,3))
    # Exact old degree limits of each normalized endpoint row with free moments.
    N=[];KL=[]
    for j,tau in enumerate(old):
        Qt=cancel(Q/(x-tau))
        S0=(D,D*S,S)[j]
        K0=cancel(Kn.subs(x,tau)/S0)
        NN=Poly(cancel((Cn*(Kn-Kn.subs(x,tau))/(x-tau)-2*H*Qt)/S0),x,a)
        N.append(Poly(NN.as_expr().subs(x,y),y,a));KL.append(K0)
    return a,x,y,GG,N,KL,Cn


def balanced():
    from sympy import Poly
    a,x,y,GG,N,KL,Cn=balanced_symbolic()
    print("Balanced affine exact e normalization and old-scale ghost valuations checked.",flush=True)
    def enc(P,Y=y):
        P=Poly(P,Y,a)
        out=[[zero]*(P.degree(a)+1)for _ in range(P.degree(Y)+1)]
        for (i,j),v in P.terms():out[i][j]=int(v.p)*one/int(v.q)
        return out
    Gs=[[enc(P)for P in row]for row in GG]
    Ns=[enc(P)for P in N]
    Ks=[enc(P)[0]for P in KL]
    Cs=enc(Cn.subs(x,y))
    def mom(A):
        old=[one,A,2*A-one];Q=hull(old)
        q0,q1,q2,q3=[M([zero]*i+Q) for i in range(4)]
        lam=q0*q2-q1*q1
        sig=q0*q3-q1*q2
        return old,Q,q0,q1,lam,sig
    def balanced_rows(AL,j):
        old,Q,q0,q1,L,S=mom(AL)
        tau=old[j]
        Qt=hull(old[:j]+old[j+1:])
        def mdt(P):
            F=mu(P)
            return q0*M([zero]+F)-q1*M(F)
        ea=lambda P:[peval(v,AL)for v in P]
        R=[aa*q0*q0+bb*q0*q1+cc*q1*q1 for aa,bb,cc in zip(u["R0"],u["R1"],u["R2"])]
        E=add(scale(mul(ea(Cs),[tau*L-S,L]),peval(Ks[j],AL)*mdt(Qt)),
              scale(ea(Ns[j]),L*(mdt([zero]+Q)+tau*mdt(Q))-S*mdt(Q)))
        G=add(*(scale(ea(P),r*v)for r,B in zip(R,Gs)for P,v in zip(B,(L*L,L*S,S*S))))
        assert len(E)==3 and len(G)==4
        return E,G

    A0_guard=[M([zero,-one,zero,one]),M([one,2*one,-3*one]),M([-2*one,2*one])]
    A1_guard=[M([zero,zero,-one,zero,one]),M([zero,one,2*one,-3*one]),M([zero,-2*one,2*one])]
    assert margin(syl(A0_guard,A1_guard))>Ball.unit//(1<<11)

    def large_syl(P,Q):
        m,n=len(P)-1,len(Q)-1
        return linked["numeric_det"]([[zero]*i+F[::-1]+[zero]*(k-i-1)
                                      for F,k in ((P,n),(Q,m)) for i in range(k)])

    for t in (1,2,3):
        sep(mom(t*one)[-2])
        sep(mom(t*one)[-1])
    counts=[]
    for j in range(3):
        R=interpolate((75,69,78)[j],lambda A:large_syl(*balanced_rows(A,j)),
                      (-255*one/64,one/4))
        sep(R[-1])
        for t,r in ((1,3),(2,2),(3,1)):
            for _ in range(r):
                R=quo(R,[-t*one,one])
        assert len(R)==(70,64,73)[j]
        az=root(R,150)
        count=match=0
        for A in az:
            E,G=balanced_rows(A,j)
            old,Q,q0,q1,L,S=mom(A)
            if margin(G[-1])>margin(E[-1]):
                E,G=G,E
            for y in root(E,135):
                count+=1
                if not peval(G,y).contains0():
                    continue
                match+=1
                s=S/sep(L)
                T=q1/sep(q0)
                z=s-y
                k,c,f,Q,P,UP,RB,UB=old_models(A,T)
                tau=old[j]
                Qt=hull(old[:j]+old[j+1:])
                G0=M(mul([-T,one],mu(mul(Q,[tau-s,one]))))
                G2=M(mul([-T,one],mu(mul(Qt,[y*z,-s,one]))))
                u0=peval(k,tau)*G2
                VC=G0*peval(k,z)-u0
                DC=G0*peval(f,z)+peval(c,z)*u0
                nu=z-y-2
                HX=y+peval(UP,z)+nu*peval(P,y)
                HR=peval(UB,z)+nu*peval(RB,y)
                # Independent physical second reads, scaled by the endpoint calibration.
                vx=(z-y)*(P[1]+s*P[2])*VC+HX*DC
                vr=(z-y)*(RB[1]+s*RB[2])*VC+HR*DC
                assert max(margin(vx),margin(vr))>Ball.unit//(1<<12)
        counts.append((len(az),count,match))
    assert counts==[(41,98,41),(37,87,37),(38,88,38)]
    print("Balanced affine: degrees 69/63/72, old 41+37+38, first 98+87+88,",
          "matched 116 and all calibrated rows separated (>2^-12).",flush=True)


mode=argv[1:]
assert mode in ([],["--balanced"],["--both"])
if mode!=["--balanced"]:
    counts=[audit(j) for j in range(3)]
    assert counts==[(8,6,18,36),(6,5,18,36),(6,5,20,40)]
    print("Regular fresh-terminal affine endpoint coefficient: old 8+6+6, terminal 6+5+5;",
          "sum lifts 18+18+20, all 112 chronological calibrations separated (>2^-10).",flush=True)
if mode:
    balanced()
