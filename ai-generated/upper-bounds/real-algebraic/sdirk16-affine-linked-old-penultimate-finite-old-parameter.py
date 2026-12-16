#!/usr/bin/env python3
"""Finite old parameters in the affine linked zero-mask old-penultimate case."""
from pathlib import Path
from runpy import run_path
from itertools import permutations
from sys import argv

assert __debug__
base=Path(__file__).resolve().parent

def symbolic_guard():
    import sympy as S
    y,z,p0,p1,p2,b0,b1,b2,u0,u1,v0,v1=S.symbols("y z p0 p1 p2 b0 b1 b2 u0 u1 v0 v1")
    p=p0+p1*y+p2*y*y
    B=b0+b1*y+b2*y*y
    Lp=p1+p2*(y+z)
    LB=b1+b2*(y+z)
    hp=y+u0+u1*z+(z-y-2)*p
    tB=v0+v1*z+(z-y-2)*B
    assert S.expand(Lp*B-LB*p-(p1*b0-b1*p0+(p2*b0-b2*p0)*(y+z)+(p2*b1-b2*p1)*y*z))==0
    compat=S.Poly(S.expand(Lp*tB-LB*hp),y,z)
    assert compat.degree(y)<=2 and compat.degree(z)<=2
    br,bv,bp,rd,vd,pd=S.symbols("br bv bp rd vd pd")
    om=br*vd-bv*rd
    en=br*pd-bp*rd
    et=bv*pd-bp*vd
    assert S.expand(om*bp-en*bv+et*br)==0
    assert S.expand(om*pd-en*vd+et*rd)==0

def replay(check_singular=False,check_zero_response=False):
    run_path(str(base/"sdirk16-triple-port.py"))
    from witness import Ball
    Ball.bits=896; Ball.unit=1<<896
    P=run_path(str(base/"sdirk16-nonsparse-linked-one-old-penultimate.py"))
    P["prepare"]()
    u=P["prepare"].__globals__
    if check_zero_response:
        zero_second_response(u)
        return
    (one,zero,peval,sep,margin,hull,RT,VT,add,mul,scale,sub,quo,cover,tighten,M,
     xap,xsc,xmul,xeval,lift,minus,pyn)=(u[k]for k in ("one","zero","peval","sep","margin","hull","RT","VT","add","mul","scale","sub","quo","cover","tighten","M",
     "xap","xsc","xmul","xeval","lift","minus","pyn"))
    ap=u["ap"]

    R0,R1,R2=(u[k] for k in ("R0","R1","R2"))
    def ep(P,T):
        s=P[-1]
        for r in P[-2::-1]:
            s=add(mul(s,T),r)
        return s
    old=([one],[zero,one],[-one,2*one])
    cuts=[]
    for ti,T in enumerate(old):
        other=[j for j in range(3) if j!=ti]
        R=[add([r0],scale(T,r1),scale(mul(T,T),r2))for r0,r1,r2 in zip(R0,R1,R2)]
        U,V=[ep(R,old[j]) for j in other]
        assert (len(U)-1,len(V)-1)==((4,4),(2,6),(2,6))[ti]
        sep(U[-1])
        aa=cover(U,100)
        assert len(aa)==(4,2,2)[ti]
        for box in aa:
            a=tighten(U,box)
            assert a is not None
            cuts.append(peval(V,a))
    assert len(cuts)==8 and min(map(margin,cuts))>13*Ball.unit
    print("Affine zero-mask terminal B guard: 4+2+2 old boxes, opposite old evaluations >13.")

    a=zero
    old=(one,a,2*a-one)
    K,C=ap["old_data"](a)
    gamma=sep(K[2]*(C[1]+one/3))
    Q=hull(old)
    J=lambda P:[zero]+[v/(j+1)for j,v in enumerate(P)]
    f=sub(J(K),K)
    q=[M([zero]*j+Q) for j in range(4)]
    Om=u["omega_polynomial"](q,lambda a,b:a*b,lambda a,b:a-b)
    CyOy=mul(C,Om)
    Y=[zero,one]; Z=pyn(0,1)
    def model(R):
        FR=add(*(scale(Qi,peval(R,i)/(sep(peval(Qi,i))*sep(peval(K,i))))
                  for j,i in enumerate(old) for Qi in (hull(old[:j]+old[j+1:]),)))
        Ur=scale(quo(sub(mul(K,FR),R),Q),one/gamma)
        Br=sub(mul(C,Ur),FR)
        return FR,Ur,Br
    def linq(P,root):
        R=P[:]
        A=[None]*(len(R)-1)
        for j in range(len(A)-1,-1,-1):
            A[j]=R[j+1]
            R[j]=add(R[j],mul(root,A[j]))
        assert all(v.contains0()for v in R[0])
        return A
    def trim(P,d):
        assert all(v.contains0() for v in P[d+1:])
        return P[:d+1]
    def xt(P,d):
        return [trim(x,d)for x in P]
    def resZ(P,Q):
        return ap["polynomial_det"](ap["sylvester"](P,Q))

    def resY(P,Q):
        return u["numeric_det"]([[c[0]for c in row]for row in ap["sylvester"](lift(P),lift(Q))])

    Fx,Ux,Bx=model(J([zero]+K))
    p=add(Bx,Y)
    nu=[[-2*one,-one],[one]]
    LX=[p[1:],[p[2]]]
    HX=xap(xap([[zero,one]],lift(Ux)),xmul(nu,[p]))
    assert len(HX)==2
    N=xap(xsc(lift(K),CyOy),xsc(lift(Om),f))
    D=xt(linq(minus(xsc(lift(f),CyOy),xsc(lift(mul(C,Om)),f)),Y),2)
    generic=[]; exceptional=[]
    for it,ip,id in permutations(range(3)):
        T,tau,d=(old[i]for i in (it,ip,id))
        R,V,RP=RT(T),VT(T),RT(tau)
        FR,UR,BR=model(R); FV,UV,BV=model(V); FP,UP,BP=model(RP)
        LR=[BR[1:],[BR[2]]]
        TR=xap(lift(UR),xmul(nu,[BR]))
        Ccore=xt(minus(xmul(LX,TR),xmul(HX,LR)),2)
        ER=xt(xap(xmul(LR,N),xmul(TR,D)),5)
        Rd,Vd,Pd=(peval(x,d)for x in (R,V,RP))
        omega=sub(scale(BR,Vd),scale(BV,Rd))
        eta0=sub(scale(BR,Pd),scale(BP,Rd))
        zeta=sub(scale(BV,Pd),scale(BP,Vd))
        G=xap(xsc(lift(RP),omega),xsc(lift(V),scale(eta0,-one)),xsc(lift(R),zeta))
        FG=xap(xsc(lift(FP),omega),xsc(lift(FV),scale(eta0,-one)),xsc(lift(FR),zeta))
        Pg=xap(xsc(linq(G,[d]),CyOy),xsc(xmul(lift(Om),linq(FG,[d])),f))
        Q2=xt(linq(Pg,Y),4)
        E0=resZ(Q2,ER); E1=resZ(Q2,Ccore)
        E0,E1=trim(E0,22),trim(E1,12)
        assert len(E0)==23 and len(E1)==13 and len(Q2)==3 and len(ER)==4 and len(Ccore)==3
        sep(E0[-1]);sep(E1[-1])

        assert len(omega)==len(eta0)==3
        generic.append(resY(E0,E1))
        exceptional.append(resY(omega,eta0))
    assert len(generic)==len(exceptional)==6
    assert min(map(margin,generic))>(1<<2900)*Ball.unit
    assert min(map(margin,exceptional))>(1<<63)*Ball.unit
    print("Affine zero-mask old-penultimate: six padded (22,12) finite-parameter norms >2^2900.")
    print("Common-zero pivot: six padded (2,2) finite-parameter norms >2^63.")


    if check_singular:
        singular_fibres(u)


def singular_fibres(u):
    """The terminal-model fibre and the two remaining coefficient exceptions."""
    from itertools import permutations
    from sympy import QQ
    from sympy.polys.rings import ring
    (Ball,one,zero,peval,sep,margin,hull,RT,VT,add,mul,scale,sub,quo,cover,tighten,M)=(
        u[k] for k in ("Ball","one","zero","peval","sep","margin","hull","RT","VT",
                       "add","mul","scale","sub","quo","cover","tighten","M"))
    link=run_path(str(base/"sdirk16-affine-masked-terminal-hankel.py"))["linked_data"]
    _,ratios,_=run_path(str(base/"sdirk16-affine-linked-nonold-penultimate-finite.py"))["leading_polys"]()
    A,a,*mom=ring("a,m0,m1,m2,m3,m4,m5,m6",QQ)
    P,X=ring("X",A.to_domain())
    G=P.ground_new
    old=(A.one,a,2*a-1)
    Q=(X-1)*(X-G(a))*(X-G(old[2]))
    mean=lambda p:sum(c*mom[j] for (j,),c in p.items())
    J=lambda p:P.from_dict({(j+1,):v/(j+1) for (j,),v in p.items()})
    q=[mean(X**i*Q) for i in range(4)]
    O=G(q[2]**2-q[1]*q[3])+G(q[0]*q[3]-q[1]*q[2])*X+G(q[1]**2-q[0]*q[2])*X**2
    D=a**3-7*a*a+10*a-2
    S2=a*a-4*a+2
    H=(a-3)*(a-2)**2*(a-1)**3
    Kn=D*(-X*X+4*X-2)-2*G(3*a-5)*(X-1)*(X-G(a))
    n1,n2=Kn[1,],Kn[2,]
    h=n2-3*D
    Cn=G(3*S2*D+3*S2*n1/2+S2*h+h)+G(S2*n2-h)*X
    assert G(3*S2*D)*(J(Kn)-Kn)+Cn*Kn==2*G(H)*Q
    A1,t=ring("a",QQ)
    guards=(t**3-7*t*t+10*t-2,t*t-4*t+2)
    mu_h=[M([zero]*j+[one]) for j in range(7)]

    def enc(p):
        if not p:
            return [zero]
        deg=p.degree(p.ring.gens[0])
        exp=max(max(m[1:]) for m in p)
        powers=[[m**j for j in range(exp+1)] for m in mu_h]
        out=[zero]*(deg+1)
        for (j,*exps),c in p.items():
            v=one*int(c.numerator)/int(c.denominator)
            for i,e in enumerate(exps):
                v*=powers[i][e]
            out[j]+=v
        return out

    def deflate(p,orders):
        groups={}
        for (j,*exps),c in p.items():
            groups.setdefault(tuple(exps),{})[(j,)]=c
        factor=guards[0]**orders[0]*guards[1]**orders[1]
        terms={}
        for exps,cs in groups.items():
            q=A1.from_dict(cs).exquo(factor)
            for (j,),c in q.items():
                terms[(j,)+exps]=c
        return A.from_dict(terms)

    def boxes(p,depth):
        sep(p[-1])
        return [tighten(p,b) or b for b in cover(p,depth)]

    def case_data(a0,ti):
        olds=(one,a0,2*a0-one)
        K,C,gamma,Q,model,_=link(u,olds)
        O=u["omega_polynomial"]([M([zero]*j+Q) for j in range(4)],
                                lambda a,b:a*b,lambda a,b:a-b)
        f=u["mu"](K)
        UX,BX=model([zero,zero]+[v/(j+2) for j,v in enumerate(K)])
        PX=add([zero,one],BX)
        UR,BR=model(RT(olds[ti]))
        return olds,K,C,O,f,PX,UX,BR,UR

    def early(data,y,N,D):
        _,_,_,_,_,p,Ux,B,Ur=data
        Lx,Lr=[p[1]+p[2]*y,p[2]],[B[1]+B[2]*y,B[2]]
        Hx=add([y],Ux,scale([-y-2,one],peval(p,y)))
        Tr=add(Ur,scale([-y-2,one],peval(B,y)))
        return add(mul(Lx,N),mul(Hx,D)),add(mul(Lr,N),mul(Tr,D))

    def terminal_zero_fibres(a0,ti,pi,d):
        data=case_data(a0,ti)
        olds,K,C,Om,f,p,Ux,B,Ur=data
        T,tau=olds[ti],olds[pi]
        sep(B[1]+2*(a0+1)*B[2])  # degree-14 infinity argument uses Theta!=0
        S=mul(C,Om)
        xa,xm,xs,xf=(u[k] for k in ("xap","xmul","xsc","lift"))
        Lx,Lr=[p[1:],[p[2]]],[B[1:],[B[2]]]
        nu=[[-2*one,-one],[one]]
        Hx=xa(xa([[zero,one]],xf(Ux)),xm(nu,[p]))
        Tr=xa(xf(Ur),xm(nu,[B]))
        N=xa(xs(xf(K),S),xs(xf(Om),f))
        num=u["minus"](xs(xf(f),S),xs(xf(S),f))
        Dc=[None]*3
        Dc[2]=num[3]
        Dc[1]=add(num[2],[zero]+Dc[2])
        Dc[0]=add(num[1],[zero]+Dc[1])
        assert all(c.contains0() for c in add(num[0],[zero]+Dc[0]))
        assert all(c.contains0() for q in Dc for c in q[3:])
        Dc=[q[:3] for q in Dc]
        Ex=xa(xm(Lx,N),xm(Hx,Dc))
        Cr=u["minus"](xm(Lx,Tr),xm(Hx,Lr))
        assert len(Ex)==4 and len(Cr)==3
        assert all(c.contains0() for q in Ex for c in q[6:])
        assert all(c.contains0() for q in Cr for c in q[3:])
        ap=u["ap"]
        proj=ap["polynomial_det"](ap["sylvester"]([q[:6] for q in Ex],[q[:3] for q in Cr]))
        # Structural cap, from two compatibility roots at infinity, not a trim.
        assert all(v.contains0() for v in proj[15:])
        ys=boxes(proj[:15],75)
        R=RT(T)
        Ptau=RT(tau)
        VT0=VT(T)
        vd,pd=peval(VT0,d),peval(Ptau,d)
        L=sub(scale(Ptau,vd),scale(VT0,pd))
        _,BL=link(u,olds)[4](L)
        ordinary=[]; rescue=[]
        for y in ys:
            Ny,Dy=[peval(c,y) for c in N],[peval(c,y) for c in Dc]
            ex,er=early(data,y,Ny,Dy)
            if not margin(ex[-1]):
                ex,er=er,ex
            for z in boxes(ex,75):
                early_cut=peval(er,z)
                if margin(early_cut):
                    ordinary.append(early_cut)
                    continue
                G0=sub(scale(L,peval(B,y)),scale(R,peval(BL,y)))
                FG=add(*(scale(Qi,peval(G0,x)/(sep(peval(Qi,x))*sep(peval(K,x))))
                           for j,x in enumerate(olds) for Qi in (hull(olds[:j]+olds[j+1:]),)))
                P3=add(scale(quo(G0,[-d,one]),peval(S,y)),
                       scale(mul(Om,quo(FG,[-d,one])),peval(f,y)))
                P2=quo(P3,[-y,one])
                rescue.append(peval(P2,z))
        return len(ys),ordinary,rescue

    def rank_projection(ti,pi):
        T,tau,d=old[ti],old[pi],old[3-ti-pi]
        Qd=Q.exquo(X-G(d))
        DD=lambda p:mean((X-G(T))*(J(p)-p))
        l=[mean(p) for p in (Q*Kn,X*Q*Kn,Q*Qd,X*Q*Qd)]
        v=[DD(p) for p in ((X-G(d))*Kn,X*(X-G(d))*Kn,Q,X*Q)]
        j=l[2]*v[3]-l[3]*v[2]
        a0,a1=[l[i]*v[3]-v[i]*l[3] for i in range(2)]
        b0,b1=[v[i]*l[2]-l[i]*v[2] for i in range(2)]
        U=G(a1)+G(b1-a0)*X-G(b0)*X*X
        V=G(2*H*j)*(X-G(d))-Cn*(G(a0)+G(b0)*X)-G(Cn[1,])*U
        assert U.degree()<=2 and V.degree()<=1
        v0,v1=[V.get((j,),A.zero) for j in range(2)]
        u0,u1,u2=[U.get((j,),A.zero) for j in range(3)]
        return (u0,u1,u2),(v0,v1),u2*v0*v0-u1*v0*v1+u0*v1*v1

    roles=tuple(permutations(range(3),2))
    dp=(5,5,7,6,7,6)
    zero_a=((3,5),(3,6),(5,5),(4,5),(5,6),(4,5))
    zero_y=((6,5),(4,6),(10,5),(6,5),(10,6),(8,5))
    zero_z=((12,5),(8,6),(20,5),(12,5),(18,6),(16,5))
    rank_deg=(18,21,21,22,24,22)
    rank_factors=((3,2),(2,2),(3,2),(2,3),(2,2),(2,3))
    rank_a=(16,17,17,14,20,16)
    rank_z=(42,47,43,38,52,46)
    rd_count=(4,4,6,2,6,2)
    old_ball=([one],[zero,one],[-one,2*one])
    rd_cuts=[]; rank_cuts=[]; zero_cuts=[[],[]]
    slopes=[]
    terminal_y=[]; terminal_early=[]; terminal_P2=[]
    for i,(ti,pi) in enumerate(roles):
        di=3-ti-pi
        tb,db=old_ball[ti],old_ball[di]
        R=[add([c0],scale(tb,c1),scale(mul(tb,tb),c2))
           for c0,c1,c2 in zip(u["R0"],u["R1"],u["R2"])]
        Rd=R[-1]
        for c in R[-2::-1]:
            Rd=add(mul(Rd,db),c)
        aa=boxes(Rd,95)
        assert len(aa)==rd_count[i]
        for a0 in aa:
            olds=(one,a0,2*a0-one)
            rd_cuts.append(peval(VT(olds[ti]),olds[di]))
            ny,ce,cp=terminal_zero_fibres(a0,ti,pi,olds[di])
            terminal_y.append(ny);terminal_early.extend(ce);terminal_P2.extend(cp)

        U,V,pr=rank_projection(ti,pi)
        cut=deflate(pr,rank_factors[i])
        assert cut.degree(a)==rank_deg[i]
        aa=boxes(enc(cut),85)
        assert len(aa)==rank_a[i]
        Ud,Vd=list(map(enc,U)),list(map(enc,V))
        cuts=[]
        for a0 in aa:
            v0,v1=[peval(p,a0) for p in Vd]
            # All boxes are checked: no discarded zero-slope fibre.
            slopes.append(sep(v1))
            y=-v0/v1
            data=case_data(a0,ti)
            _,K,C,Om,f,*_=data
            sy,fy=peval(C,y)*peval(Om,y),peval(f,y)
            N=add(scale(K,sy),scale(Om,fy))
            D0=quo(sub(scale(f,sy),scale(mul(C,Om),fy)),[-y,one])
            EX,ER=early(data,y,N,D0)
            if not margin(EX[-1]):
                EX,ER=ER,EX
            assert len(EX)==len(ER)==4
            cuts.extend(peval(ER,z) for z in boxes(EX,75))
        assert len(cuts)==rank_z[i]
        rank_cuts.extend(cuts)

        target=Q.exquo(X-G(old[pi]))*O
        poly=mean((X-G(old[ti]))*(J(target)-target))
        assert poly.degree(a)==dp[i]
        pair=((0,1),(0,2),(1,2)).index(tuple(sorted((ti,pi))))
        for mode,pp in enumerate((poly,ratios[pair])):
            aa=boxes(enc(pp),87)
            assert len(aa)==zero_a[i][mode]
            first_count=0
            cuts=[]
            for a0 in aa:
                data=case_data(a0,ti)
                olds,K,C,Om,f,*_=data
                T,tau=olds[ti],olds[pi]
                Ot,Kt=sep(peval(Om,tau)),sep(peval(K,tau))
                Hs=quo(add(scale(f,Ot),scale(mul(C,Om),Kt)),[-tau,one])
                Ns=quo(sub(scale(K,Ot),scale(Om,Kt)),[-tau,one])
                if mode==1:
                    Hs=quo(Hs,[-T,one])
                    Ns=quo(Ns,[-T,one])
                ys=boxes(Hs,87)
                first_count+=len(ys)
                for y in ys:
                    Ds=quo(Hs,[-y,one])
                    EX,ER=early(data,y,Ns,Ds)
                    assert len(EX)==len(ER)==3-mode
                    if margin(EX[-1])<margin(ER[-1]):
                        EX,ER=ER,EX
                    cuts.extend(peval(ER,z) for z in boxes(EX,80))
            assert first_count==zero_y[i][mode] and len(cuts)==zero_z[i][mode]
            zero_cuts[mode].extend(cuts)
    assert len(rd_cuts)==24 and min(map(margin,rd_cuts))>Ball.unit//8
    assert sum(terminal_y)==272 and (len(terminal_early),len(terminal_P2))==(566,202)
    assert min(map(margin,terminal_early+terminal_P2))>Ball.unit//(1<<18)
    print("Affine terminal R(d)=0: 24 parameter boxes, 272 first lifts; 566 early + 202 P2 cuts >2^-18.")

    assert len(slopes)==100 and min(map(margin,slopes))>Ball.unit//(1<<24)
    assert len(rank_cuts)==268 and min(map(margin,rank_cuts))>Ball.unit//(1<<24)
    assert [len(c) for c in zero_cuts]==[86,32]
    assert min(map(margin,zero_cuts[0]+zero_cuts[1]))>Ball.unit//(1<<24)
    print("Affine old-penultimate rank: 24 R(d) boxes and 100 old boxes with linear y; 268 second cuts >2^-24.")
    print("Identically zero P2 excluded: 24+32 old boxes, 44+32 first lifts, 86+32 second cuts >2^-24.")


def zero_second_polys():
    from sympy import QQ
    from sympy.polys.rings import ring
    A,a,*coef=ring("a,r0,r1,r2,r3,r4,m0,m1,m2,m3,m4,m5,m6",QQ)
    rr,mm=coef[:5],coef[5:]
    P,X=ring("X",A.to_domain()); G=P.ground_new
    b=2*a-1
    D=a**3-7*a*a+10*a-2
    S2=a*a-4*a+2
    H=(a-3)*(a-2)**2*(a-1)**3
    Eb=4*a**3-24*a*a+39*a-17
    Fs=(a-1)**2*S2*Eb
    cs=3*S2*D
    Kn=D*(-X*X+4*X-2)-2*G(3*a-5)*(X-1)*(X-G(a))
    n1,n2=Kn[1,],Kn[2,]
    h=n2-3*D
    Cn=G(cs+3*S2*n1/2+S2*h+h)+G(S2*n2-h)*X
    qb=(X-1)*(X-G(a)); Q=qb*(X-G(b))
    mean=lambda f:sum(c*mm[j]for(j,),c in f.items())
    J=lambda f:P.from_dict({(i+1,):c/(i+1)for(i,),c in f.items()})
    DD=lambda f:mean((X-1)*(J(f)-f))
    assert G(cs)*(J(Kn)-Kn)+Cn*Kn==2*G(H)*Q
    l0,l1,l2,l3=[mean(f)for f in (Q*Kn,X*Q*Kn,Q*qb,X*Q*qb)]
    z0,z1,z2,z3=[DD(f)for f in ((X-G(b))*Kn,X*(X-G(b))*Kn,Q,X*Q)]
    L0,L1=G(2*H)*(X-G(b)),G(2*H)*X*(X-G(b))
    det3=lambda l,v,g: l[0]*(v[1]*g[2]-v[2]*g[1])-l[1]*(v[0]*g[2]-v[2]*g[0])+l[2]*(v[0]*g[1]-v[1]*g[0])
    g0=det3((G(l0),G(l1),G(l3)),(G(z0),G(z1),G(z3)),(L0,L1,Cn*X))
    g1=det3((G(l0),G(l1),-G(l2)),(G(z0),G(z1),-G(z2)),(L0,L1,-Cn))
    assert g0.degree()<=2 and g1.degree()<=2
    R=sum(G(r)*X**j for j,r in enumerate(rr))
    F=G(S2*Eb*R.evaluate(X,A.one))*Q.exquo(X-1)+G(2*Eb*R.evaluate(X,a))*Q.exquo(X-G(a))-G(D*R.evaluate(X,b))*Q.exquo(X-G(b))
    U=(Kn*F-G(2*D*Fs)*R).exquo(Q)
    B=Cn*U-2*G(H)*F
    p2=3*a-5
    px=G(2*(a-2)*(a-1)*(2*a-3))-G(2*(a+1)*p2)*X+G(p2)*X*X
    ux1=-6*(a-1)*(2*a*a-10*a+11)
    h0=G(4*Eb)*X+G(px[0,])-(X+2)*px
    h1=G(ux1)+px
    t0=G(cs*U[0,])-(X+2)*B
    t1=G(cs*U[1,])+B
    t=h1*t0-h0*t1
    g=h1*g0-h0*g1
    assert (t.degree(),g.degree())==(3,5)
    A1,k=ring("a",QQ)
    guards=(k-1,k-2,k-3,3*k-5,k**3-7*k*k+10*k-2,k*k-4*k+2,4*k**3-24*k*k+39*k-17)
    def group(f):
        out={}
        for (i,*es),c in f.items():
            out.setdefault(tuple(es),{})[(i,)]=c
        return {es:A1.from_dict(rows)for es,rows in out.items()}
    def raw(f):
        return {j:group(v)for (j,),v in f.items()}
    def unpack(d):
        return P.from_dict({(j,):A.from_dict({(i,)+es:v for es,f in cs.items()for (i,),v in f.items()})for j,cs in d.items()})
    def sat(f,ps=guards):
        f=raw(f)
        counts=[]
        for v in ps:
            n=0
            while True:
                quot={j:{es:g.div(v)for es,g in frob.items()}for j,frob in f.items()}
                if any(r for cs in quot.values()for _,r in cs.values()):break
                f={j:{es:q for es,(q,_) in cs.items()}for j,cs in quot.items()}
                n+=1
            counts.append(n)
        return unpack(f),counts
    ff=[]
    for f,orders,degrees in ((t,[2,0,0,0,1,1,1],[6,6,6,6]),
                              (g,[0,0,0,0,1,0,0],[14,14,14,12,12,11])):
        p,cs=sat(f)
        assert cs==orders
        assert [p[j,].degree(a)for j in range(p.degree()+1)]==degrees
        ff.append(p)
    # At a=1 both stripped polynomials have the common root y=0.
    assert ff[0][0,].evaluate(a,1)==ff[1][0,].evaluate(a,1)==0
    return A,a,ff,t0,t1


def zero_second_response(u):
    from witness import Ball
    (one,zero,peval,sep,margin,add,scale,quo,cover,tighten,M,RT,hull,mu)=(
        u[k]for k in ("one","zero","peval","sep","margin","add","scale","quo","cover","tighten","M","RT","hull","mu"))
    ap=u["ap"]
    A,a,fs,t0,t1=zero_second_polys()
    vs=RT(one)+[M([zero]*j+[one])for j in range(7)]
    pw=[[one,v,v*v]for v in vs]
    def enc(F):
        if not F:return [zero]
        o=[zero]*(F.degree(a)+1)
        for (j,*es),c in F.items():
            b=one*int(c.numerator)/int(c.denominator)
            for i,e in enumerate(es):
                if e:b*=pw[i][e]
            o[j]+=b
        return o
    def poly(P):
        return [enc(P.get((j,),A.zero))for j in range(P.degree()+1)]
    es=[poly(p)for p in fs]
    pr=ap["polynomial_det"](ap["sylvester"](*es))
    assert len(pr)==73
    sep(pr[-1])
    pr=quo(pr,[-one,one])
    assert len(pr)==72
    oldboxes=cover(pr,90)
    assert len(oldboxes)==29
    h0,h1=map(poly,(t0,t1))
    first_cuts=[]; second_cuts=[]; t_slopes=[]
    total_y=0
    for px in oldboxes:
        a=tighten(pr,px) or px
        old=(one,a,2*a-one)
        for g in (a-1,a-2,a-3,3*a-5,a**3-7*a*a+10*a-2,
                  a*a-4*a+2,4*a**3-24*a*a+39*a-17):
            sep(g)
        t,g=[[peval(p,a)for p in f]for f in es]
        sep(t[-1])
        Y0=cover(t,85)
        total_y+=len(Y0)
        K,C=ap["old_data"](a)
        Q=hull(old)
        f=mu(K)
        m=[M([zero]*j+Q)for j in range(4)]
        O=u["omega_polynomial"](m,lambda a,b:a*b,lambda a,b:a-b)
        TF0,TF1=([peval(p,a)for p in h]for h in (h0,h1))
        for y0 in Y0:
            y=tighten(t,y0) or y0
            g_y=peval(g,y)
            if margin(g_y):
                first_cuts.append(g_y)
                continue
            ts=sep(peval(TF1,y))
            z=-peval(TF0,y)/ts
            N0=add(scale(K,peval(C,y)*peval(O,y)),scale(O,peval(f,y)))
            t_slopes.append(ts)
            second_cuts.append(peval(N0,z))
    assert (total_y,len(first_cuts),len(second_cuts))==(69,40,29)
    assert min(map(margin,first_cuts))>Ball.unit//64
    assert min(map(margin,second_cuts))>Ball.unit//(1<<13)
    print("Affine linked old terminal 1 / old penultimate a: V_z=0 impossible.")
    print("Degree-71 exact projection: 29 old boxes, 69 y lifts; 40 affine-minor and 29 cardinal cuts.")
    print("All lifted scaled T_R z-slopes are separated; minimum strict dyadic exponent:",
          min(map(margin,t_slopes)).bit_length()-Ball.bits-2)


if __name__=='__main__':
    assert argv[1:] in ([],["--singular"],["--zero-second-response"])
    symbolic_guard()
    replay(check_singular=argv[1:]==["--singular"],
           check_zero_response=argv[1:]==["--zero-second-response"])
