#!/usr/bin/env python3
"""Affine zero second tap after two non-old starts."""
from pathlib import Path
from runpy import run_path
from sys import argv
assert __debug__

def fresh_terminal_zero_tap_symbolics():
    from sympy import QQ
    from sympy.polys.rings import ring
    base=Path(__file__).resolve().parent
    provider=run_path(str(base/"sdirk16-affine-linked-terminal-one-third-replay.py"))
    A,a,*r=ring("a,r0,r1,r2,r3,r4",QQ)
    P,X,G,D,S2,e,H,_,b,Q,Kn,Cn,J,_,pn=provider["affine"](A,a,[A.zero]*7)
    Fs=(a-1)**2*S2*e
    def Bmodel(R):
        I=sum(G(s*R.evaluate(X,x))*Q.exquo(X-G(x))for s,x in
              zip((S2*e,2*e,-D),(A.one,a,b)))
        U=(Kn*I-2*G(D*Fs)*R).exquo(Q)
        return (Cn*U-2*G(H)*I).exquo(G(D*S2*(a-1)**2))
    BR=Bmodel(sum(G(v)*X**j for j,v in enumerate(r)))
    theta=(BR[1,]+2*(a+1)*BR[2,]).exquo(2*e)
    assert theta.degree(a)==4
    assert Bmodel(J(X*Kn))==G(H)*(pn-4*G(e)*X)
    for aa,K in ((2,X/2),(3,P.one/2)):
        Q0=(X-1)*(X-aa)*(X-(2*aa-1));rq=J(Q0)
        F=sum(G(rq.evaluate(X,x)/K.evaluate(X,x))*Q0.exquo(X-x)/
              Q0.exquo(X-x).evaluate(X,x)for x in (1,aa,2*aa-1))
        assert (K*F-rq).exquo(Q0)==-X/4+(0 if aa==2 else QQ(3,4))
    P,b,c,l,s,C0,C1,f0,f1,f2,f3=ring("b,c,l,s,C0,C1,f0,f1,f2,f3",QQ)
    g=c-s*b;a0=C0*b-C1*g;a1=C1*b+(C0+s*C1)*l
    before=a0*(l*(f1+s*f2+s*s*f3)-g*f3)-a1*(l*f0-g*(f2+s*f3))
    after=(f1*l*a0-f0*l*a1+f2*(C0*l*c+g*C1*b)+f3*(s*C0*l*c+g*(C1*c-C0*b)))
    assert before==after


def fresh_terminal_zero_tap():
    from math import isqrt
    fresh_terminal_zero_tap_symbolics()
    frame=run_path(str(Path(__file__).resolve().parent/
                       "sdirk16-affine-linked-terminal-one-old-a-exclusion.py"))
    u,_,Ball,_=frame["setup"](2048)
    one,zero,peval,sep,margin,add,mul,sub,scale,M,mu,cover,tighten=(
        u[k]for k in ("one","zero","peval","sep","margin","add","mul","sub",
                      "scale","M","mu","cover","tighten"))
    basis=[u[k]for k in ("R0","R1","R2")]
    def data(a):
        old=frame["old_polys"](a,u)
        b,D,S2,e,_,_,h,_,_,_,_,Q,_,Kn,_,Cn=old
        s=2*(a+1)
        q=[M([zero]*j+Q)for j in range(4)]
        theta=[]
        for r in basis:
            B=frame["old_model"](a,u,r,old)[0]
            theta.append((B[1]+s*B[2])/sep(2*e*D*S2*(a-1)**2))
        return old,s,q,theta
    def result(p,q):
        c10=p[1]*q[0]-p[0]*q[1];c20=p[2]*q[0]-p[0]*q[2]
        c21=p[2]*q[1]-p[1]*q[2]
        return c10*c21-c20*c20
    def project(a):
        old,s,q,theta=data(a)
        c0,c1=old[-1];f=mu(old[-3])
        ell=[-q[1],q[0]];b=[q[2],-q[1]];c=[q[3],-q[2]];g=sub(c,scale(b,s))
        E=add(scale(mul(ell,sub(scale(b,c0),scale(g,c1))),f[1]),
              scale(mul(ell,add(scale(b,c1),scale(ell,c0+s*c1))),-f[0]),
              scale(add(scale(mul(ell,c),c0),scale(mul(g,b),c1)),f[2]),
              scale(add(scale(mul(ell,c),s*c0),mul(g,sub(scale(c,c1),scale(b,c0)))),f[3]))
        assert len(E)==len(theta)==3
        return result(E,theta)
    def roots(P,bits):
        sep(P[-1])
        return [tighten(P,a)or a for a in cover(P,bits)]
    a0=-4*one+one/512;h0=one/4
    F=frame["newton"]([project(a0+j*h0)for j in range(35)],a0,h0,u)
    assert len(F)==35 and margin(F[-1])
    for a in (one/7,91*one/128,899*one/512):
        assert (peval(F,a)-project(a)).contains0()
    ao=roots(F,120);assert len(ao)==24
    neg=lifts=0;cuts=[]
    for a in ao:
        old,s,q,theta=data(a)
        b,D,S2,e,H,_,h,_,_,_,_,_,_,Kn,_,Cn=old
        for v in (D,S2,e,H,h):sep(v)
        Om=[q[2]**2-q[1]*q[3],q[0]*q[3]-q[1]*q[2],q[1]**2-q[0]*q[2]]
        Cf,f=mul(Cn,Om),mu(Kn)
        cw=lambda i,j:Cf[i]*f[j]-f[i]*Cf[j]
        P=[cw(0,1)+s*cw(0,2)+s*s*cw(0,3),cw(1,2)+s*cw(1,3)-cw(0,3),cw(2,3)]
        U=[q[2]-s*q[1],q[0]];V=[q[3]-s*q[2],q[1]]
        Y=add(*(scale(p,t)for p,t in zip((mul(U,U),mul(V,U),mul(V,V)),theta)))
        if margin(P[-1])<margin(Y[-1]):P,Y=Y,P
        f2=mu(f);BF=frame["old_model"](a,u,f2,old)[0]
        for p in roots(P,115):
            if not peval(Y,p).contains0():continue
            lifts+=1
            disc=s*s-4*p
            if disc.hi<0:neg+=1;continue
            assert disc.lo>0
            sd=Ball(isqrt(disc.lo*Ball.unit),isqrt(disc.hi*Ball.unit)+1)
            v,w=peval(U,p),peval(V,p)
            R=add(scale(basis[0],v*v),scale(basis[1],v*w),scale(basis[2],w*w))
            BR=frame["old_model"](a,u,R,old)[0]
            for y in ((s-sd)/2,(s+sd)/2):
                for x in (one,a,b):
                    cuts.append(margin(peval(BR,y)*peval(f2,x)-peval(BF,y)*peval(R,x)))
    assert (lifts,neg,len(cuts))==(24,5,114)
    assert min(cuts)>Ball.unit//(1<<8)
    print("Affine fresh terminal / zero second tap: 24 degree-34 frames, "
          "5 negative discriminants, 114 old-third cuts >2^-8.",flush=True)


if __name__=="__main__" and argv[1:]==["--fresh-terminal"]:
    fresh_terminal_zero_tap()
    raise SystemExit

base=Path(__file__).resolve().parent
u=run_path(str(base/"sdirk16-nonsparse-zero-mask-one-zero-tap.py"))
p,ap=u["p"],u["ap"]
Ball,one,zero,peval,sep,margin,cover,RT,add,mul,scale,sub,quo,omega_polynomial=(u[k]for k in (
    "Ball","one","zero","peval","sep","margin","cover","RT","add","mul","scale","sub","quo","omega_polynomial"))
M,hull,mu=(u[k]for k in ("M","hull","mu"))
R0,R1,R2=(u[k]for k in ("R0","R1","R2"))


CLEAR = (
    (63,-96,52,-12,1), (30,-55,36,-10,1), (24,-56,46,-16,2),
    (24,-72,78,-36,6), (24,-96,144,-96,24),
)
HCO = (-17,39,-24,4)
DCO = (-2,10,-7,1)

def formal():
    import sympy as S
    from sympy.polys.fields import field
    from sympy.polys.rings import ring
    Z,a=field("a",S.QQ)
    P,X=ring("X",Z)
    g=P.ground_new
    b=2*a-1
    D=sum(v*a**i for i,v in enumerate(DCO))
    H=sum(v*a**i for i,v in enumerate(HCO))
    S2=a*a-4*a+2
    K0=-X**2/2+2*X-1-(X-1)*(X-g(a))*g((3*a-5)/D)
    h=2*K0[(2,)]/3-1
    C0=g(1+K0[(1,)]+h)+(X-1)*g(-h/S2)+X*g(2*K0[(2,)]/3)
    gam=K0[(2,)]*(C0[(1,)]+Z.one/3)
    den=(a-3)*(a-2)**2*(a-1)**3
    assert gam == den/(3*S2*D**2)
    assert K0.evaluate(X,b) == -S2*H/(2*D)
    Q=(X-1)*(X-g(a))*(X-g(b))
    J=lambda F:P.from_dict({(i[0]+1,):v/(i[0]+1) for i,v in F.items()})
    assert J(K0)+(C0-1)*K0 == g(gam)*Q
    L=[]
    for t in (Z.one,a,b):
        q=Q.exquo(X-g(t))
        L.append(q/g(q.evaluate(X,t)*K0.evaluate(X,t)))
    def B(R):
        F=sum(g(R.evaluate(X,t))*l for t,l in zip((Z.one,a,b),L))
        U=(K0*F-R).exquo(Q)
        return C0*U/g(gam)-F
    for j,co in enumerate(CLEAR):
        Bm=B(X**j)
        d=Bm.get((1,),Z.zero)+2*(a+1)*Bm.get((2,),Z.zero)
        assert d*den/D == sum(v*a**i for i,v in enumerate(co))
    BS=B(J(J(K0))-2*J(K0)+K0)
    assert BS[(1,)] == (a+1)*(3*a-5)/(2*H)
    assert BS[(2,)] == -(3*a-5)/(4*H)

def pol(*aa):
    return [one*v for v in aa]

def terminal_projection(T):
    RR=[add([a],scale(T,b),scale(mul(T,T),c)) for a,b,c in zip(R0,R1,R2)]
    return add(*(mul(pol(*co),r) for co,r in zip(CLEAR,RR)))

def scalar_data(Q,C,K):
    O=[v[0] for v in omega_polynomial(tuple([M([zero]*j+Q)] for j in range(4)))]
    return O, mul(C,O), mu(K)

def pair_from_product(S0,P0):
    disc=S0*S0-4*P0
    if disc.hi<0:
        return None
    d=p["square_root"](disc)
    return (S0+d)/2,(S0-d)/2

def complete(old,Q,y,z):
    H=mul(Q,hull([y,z]))
    U=sep(M(H))
    w=M([zero]+H)/U
    xs=old+[y,z,w]
    for i,x in enumerate(xs):
        for j in xs[:i]:
            sep(x-j)
    return U,w

def old_data(a, regular):
    b=2*a-1
    for x in (a-1,a-2,a-3,peval(pol(*DCO),a),a*a-4*a+2):
        sep(x)
    if regular:
        sep(3*a-5)
        sep(peval(pol(*HCO),a))
    K,C=ap["old_data"](a)
    gamma=sep(K[2]*(C[1]+one/3))
    old=[one,a,b]
    return old,hull(old),K,C,gamma

def model(R,old,Q,C,K,gamma):
    F=[zero]*3
    for j,x in enumerate(old):
        Qx=hull(old[:j]+old[j+1:])
        v=peval(R,x)/(sep(peval(K,x))*sep(peval(Qx,x)))
        F=add(F,scale(Qx,v))
    U=quo(sub(mul(K,F),R),Q)
    B=sub(scale(mul(C,U),one/gamma),F)
    return F,B

def regular():
    for idx,site in enumerate(([one],[zero,one],[-one,2*one])):
        F=terminal_projection(site)
        case=cover(F,115)
        expected_a=(2,4,4)[idx]
        expected_p=(4,6,8)[idx]
        assert len(F)-1 == (4,6,6)[idx] and len(case) == expected_a
        np,negative=0,0
        cuts=[]
        for a in case:
            old,Q,K,C,gamma=old_data(a,True)
            O,g,f=scalar_data(Q,C,K)
            S0=2*(a+1)
            def wedge(i,j):
                return f[i]*g[j]-f[j]*g[i]
            E=[wedge(1,0)+S0*wedge(2,0)+S0*S0*wedge(3,0),
               -wedge(3,0)+wedge(2,1)+S0*wedge(3,1),wedge(3,2)]
            PP=cover(E,103)
            np+=len(PP)
            for P0 in PP:
                pair=pair_from_product(S0,P0)
                if pair is None:
                    negative+=1
                    continue
                Y,Z=pair
                U,w=complete(old,Q,Y,Z)
                Pstar=mu(mu(K))
                R=RT(old[idx])
                Fs,Bs=model(Pstar,old,Q,C,K,gamma)
                FR,BR=model(R,old,Q,C,K,gamma)
                BS,BT=(B[0]-P0*B[2] for B in (Bs,BR))
                L=add(scale(Pstar,BT),scale(R,-BS))
                NN=add(scale(Fs,BT),scale(FR,-BS))
                cuts.extend(peval(L,x) for j,x in enumerate(old) if j!=idx)
                for y,z in ((Y,Z),(Z,Y)):
                    Cy=sep(peval(C,y))
                    cuts.append(Cy*U*U*peval(L,w)+peval(f,y)*peval(O,z)*peval(NN,w))
        assert np==expected_p and negative==1 and len(cuts)==4*(expected_p-negative)
        assert min(map(margin,cuts))>Ball.unit//512
        print("Regular affine terminal", ("1","a","b")[idx],":",
              len(case),"old boxes,",np,"product boxes, 1 negative,",len(cuts),"third-live cuts.")

def zero_third_old(*,fresh_terminal=False):
    case=cover(pol(*HCO),120)
    assert len(case)==3
    negative=0
    cuts=[]
    for a in case:
        old,Q,K,C,gamma=old_data(a,False)
        _,b1,b=old
        Q2=hull(old[:2])
        O,g,f=scalar_data(Q,C,K)
        qf=quo(f,[-b,one])
        S0=-qf[1]/sep(qf[2])
        # Strip the common nonzero f2(y)=f2(z) from the scalar equation.
        E0=g[0]+b*(g[1]+S0*g[2]+S0*S0*g[3])
        E1=-g[2]-(b+S0)*g[3]
        P0=-E0/sep(E1)
        pair=pair_from_product(S0,P0)
        if pair is None:
            negative+=1
            continue
        Y,Z=pair
        _,other=complete(old,Q,Y,Z)
        Pstar=mu(mu(K))
        for T in (other,) if fresh_terminal else old:
            R=RT(T)
            Rbar=add(scale(Pstar,peval(R,b)),scale(R,-peval(Pstar,b)))
            F=add(scale([-b1,one],peval(Rbar,one)/(sep(1-b1)*sep(peval(K,one)))),
                  scale([-one,one],peval(Rbar,b1)/(sep(b1-1)*sep(peval(K,b1)))))
            def row(x):
                fx=sep(peval(f,x))
                return fx*peval(F,x)+sep(peval(C,x))*peval(Rbar,x),fx*peval(Q2,x)
            nY,dY=row(Y)
            nZ,dZ=row(Z)
            cuts.append(nY*dZ-nZ*dY)
    if fresh_terminal:
        assert negative==1 and len(cuts)==2
        assert min(map(margin,cuts))>Ball.unit//2
        print("Vanishing third old defect, fresh terminal: 3 old fibers, 1 negative, 2 two-row cuts >1/2.")
        return
    assert negative==1 and len(cuts)==6
    assert min(map(margin,cuts))>16*Ball.unit
    print("Vanishing third old defect: 3 old fibers, 1 negative and 6 independent two-row cuts.")

if __name__=="__main__":
    u["omega_guard"]()
    formal()
    if argv[1:]==["--fresh-terminal-zero-third"]:
        zero_third_old(fresh_terminal=True)
    else:
        regular()
        zero_third_old()
