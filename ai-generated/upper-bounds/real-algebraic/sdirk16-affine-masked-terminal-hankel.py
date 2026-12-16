#!/usr/bin/env python3
"""Finite regular clocks, singular Hankel cuts and exact mesh-fibre exclusions."""
from itertools import permutations
from math import factorial, isqrt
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

def linked_data(u,old):
    one,zero,RT,peval,sep,hull,add,mul,scale,sub,quo,xmul=(
        u[k]for k in ("one","zero","RT","peval","sep","hull","add","mul","scale","sub","quo","xmul"))
    K,C=u["ap"]["old_data"](old[1])
    gamma=sep(K[2]*(C[1]+one/3))
    Q=hull(old)
    def model(P):
        F=add(*(scale(q,peval(P,x)/(sep(peval(K,x))*sep(peval(q,x))))
                  for i,x in enumerate(old) for q in (hull(old[:i]+old[i+1:]),)))
        U=quo(sub(mul(K,F),P),Q)
        return scale(U,one/gamma),sub(scale(mul(C,U),one/gamma),F)
    Ux,Bx=model([zero,zero]+[v/(j+2)for j,v in enumerate(K)])
    Px=add([zero,one],Bx)
    Lx,Hx=[Px[1:],[Px[2]]],[sub([Ux[0],one],mul([2*one,one],Px)),add([Ux[1]],Px)]
    def compatibility(T):
        Ur,Br=model(RT(T))
        Lr,Tr=[Br[1:],[Br[2]]],[sub([Ur[0]],mul([2*one,one],Br)),add([Ur[1]],Br)]
        return [sub(L,R)for L,R in zip(xmul(Lx,Tr),xmul(Hx,Lr))]
    return K,C,gamma,Q,model,compatibility

def quotient_ring(u,coefficients):
    one,zero,sep=(u[k]for k in ("one","zero","sep"))
    c0,c1,c2=coefficients
    r0,r1=-c0/sep(c2),-c1/sep(c2)
    def const(a): return (a,zero)
    O,I,W=const(zero),const(one),(zero,one)
    def plus(a,b):return (a[0]+b[0],a[1]+b[1])
    def neg(a):return (-a[0],-a[1])
    def times(a,b):
        h=a[1]*b[1]
        return (a[0]*b[0]+h*r0,a[0]*b[1]+a[1]*b[0]+h*r1)
    def norm(a):return a[0]*(a[0]+a[1]*r1)-a[1]*a[1]*r0
    def inverse(a):
        m=one/sep(norm(a))
        return ((a[0]+a[1]*r1)*m,-a[1]*m)
    def evaluate(p):
        a=O
        for v in p[::-1]:
            a=plus(times(a,W),const(v))
        return a
    def padd(a,b):
        return [plus(a[i]if i<len(a)else O,b[i]if i<len(b)else O)for i in range(max(len(a),len(b)))]
    def pscale(a,b):return [times(v,b)for v in a]
    def pmul(a,b):
        out=[O]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                out[i+j]=plus(out[i+j],times(x,y))
        return out
    return O,I,W,const,plus,neg,times,norm,inverse,evaluate,padd,pscale,pmul

def sample_old(u):
    (Ball,one,zero,peval,margin,hull,RT,VT,add,mul,scale,sub,M)=(
      u[k]for k in ("Ball","one","zero","peval","margin","hull","RT","VT","add","mul","scale","sub","M"))
    old=(one,zero,-one)
    K,C,gamma,Q,model,compatibility=linked_data(u,old)
    samples=[]
    for i,j,l in permutations(range(3)):
        T,tau,d=(old[k]for k in (i,j,l))
        v,r=VT(T),RT(tau)
        vp=peval(v,d)
        P=sub(scale(r,vp),scale(v,peval(r,d)))
        _,B=model(P)
        k=peval(K,T)
        QT=hull(old[:i]+old[i+1:])
        A0=[M([zero]*n+QT)for n in range(5)]
        HD=u["ap"]["det"]([[A0[r+c]for c in range(3)]for r in range(3)])
        assert margin(vp)>8*Ball.unit and margin(B[2])>(1<<20)*Ball.unit
        assert margin(HD)>Ball.unit//256
        O,I,Y,const,plus,neg,times,norm,inverse,eval_y,padd,pscale,pmul=quotient_ring(u,B)
        mm=[[A0[n+1],-A0[n]]for n in range(4)]
        covA=sub(mul(mm[1],mm[1]),mul(mm[0],mm[2]))
        covB=sub(mul(mm[1],mm[2]),mul(mm[0],mm[3]))
        covG=sub(mul(mm[2],mm[2]),mul(mm[1],mm[3]))
        Oz=add(covG,scale(covB,-T),scale(covA,T*T))
        Cy=eval_y(C)
        N=padd(list(map(const,covB)),pscale(list(map(const,covA)),(-T,-one)))
        lam=plus(times(const(gamma),eval_y(QT)),neg(times(Cy,eval_y([K[1]+K[2]*T,K[2]]))))
        mask=padd(pscale(list(map(const,Oz)),lam),pscale(N,times(const(-k),Cy)))
        second=[eval_y(r)for r in compatibility(T)]
        assert len(mask)==len(second)==3
        def wedge(j,k):
            return plus(times(mask[j],second[k]),neg(times(mask[k],second[j])))
        w20,w21,w10=wedge(2,0),wedge(2,1),wedge(1,0)
        samples.append(norm(plus(times(w20,w20),neg(times(w21,w10)))))
    assert len(samples)==6 and min(map(margin,samples))>(1<<23)*Ball.unit
    print("Affine sole terminal mask / old penultimate: six nonzero nested projections at a=0.")

def sample_nonold(u):
    (Ball,one,zero,peval,sep,margin,hull,add,scale,mu,M)=(
        u[k]for k in ("Ball","one","zero","peval","sep","margin","hull","add","scale","mu","M"))
    mul=u["mul"]
    old=(one,zero,-one)
    K,C,gamma,Q,model,compatibility=linked_data(u,old)
    f=mu(K)
    q=[M([zero]*j+Q)for j in range(4)]
    norms=[]
    for i,T in enumerate(old):
        QT=hull(old[:i]+old[i+1:])
        k=sep(peval(K,T))
        A=[M([zero]*j+QT)for j in range(5)]
        H=[[A[r+c]for c in range(3)]for r in range(3)]
        assert margin(u["ap"]["det"](H))>Ball.unit//256
        def cross(a,b):
            return [a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
        # Coefficients of adj(H)*(1,w,w^2), in the three powers of X.
        h=list(zip(cross(H[1],H[2]),cross(H[2],H[0]),cross(H[0],H[1])))
        def Delta(R):return M(mul([-T,one],mu(R)))
        G=add(*(scale(v,Delta([zero]*j+QT))for j,v in enumerate(h)))
        assert len(G)==3 and margin(G[2])>Ball.unit
        O,I,W,const,plus,neg,times,norm,inverse,eval_w,padd,pscale,pmul=quotient_ring(u,G)
        h=[eval_w(v)for v in h]
        hT=O
        for v in h[::-1]:hT=plus(times(hT,const(T)),v)
        hraw=padd(pscale(pmul(list(map(const,C)),h),const(k)),pscale(list(map(const,f)),hT))
        F=[O]*3
        for j in range(2,-1,-1):
            F[j]=hraw[j+1]
            hraw[j]=plus(hraw[j],times(const(T),F[j]))
        assert all(v.contains0()for v in hraw[0])
        assert margin(norm(F[2]))>Ball.unit//16
        monic=pscale(F,inverse(F[2]))
        U=[(q[2],-q[1]),(-q[1],q[0])]
        V=[(q[3],-q[2]),(-q[2],q[1])]
        R=[list(map(const,r))for r in compatibility(T)]
        P=padd(padd(pmul(R[0],pmul(U,U)),pmul(R[1],pmul(U,V))),pmul(R[2],pmul(V,V)))
        assert len(P)<=7
        for j in range(len(P)-1,1,-1):
            for i1 in range(2):
                P[j-2+i1]=plus(P[j-2+i1],neg(times(P[j],monic[i1])))
        n0,n1=P[:2]
        inner=plus(times(n0,plus(n0,neg(times(n1,monic[1])))),times(times(n1,n1),monic[0]))
        norms.append(norm(inner))
    assert len(norms)==3 and min(map(margin,norms))>(1<<53)*Ball.unit
    print("Affine sole terminal mask / non-old penultimate: three nonzero nested projections at a=0.")

def nonold_degeneracies(u):
    (Ball,one,zero,peval,margin,cover,hull,add,mul,scale,sub,mu,tighten,xmul,M,sep)=(
        u[k]for k in ("Ball","one","zero","peval","margin","cover","hull","add","mul","scale",
                      "sub","mu","tighten","xmul","M","sep"))
    ap=u["ap"]
    A=[zero,one]
    old=([one],A,[-one,2*one])
    Q=[[one]]
    for x in old:
        Q=xmul(Q,[scale(x,-one),[one]])
    def Delta_poly(P,T):
        J=[[zero]]+[scale(v,one/(i+1))for i,v in enumerate(P)]
        U=[sub(v,P[i]if i<len(P)else [zero])for i,v in enumerate(J)]
        return ap["xm"](xmul([scale(T,-one),[one]],U))
    checks=[]
    for i,T in enumerate(old):
        D0,D1=Delta_poly(Q,T),Delta_poly([[zero]]+Q,T)
        assert len(D0)==len(D1)==(3,4,4)[i]
        aa=cover(D0,95)
        assert len(aa)==(2,3,3)[i]
        for a in aa:
            a=tighten(D0,a)
            assert a is not None
            checks.append(peval(D1,a))
    assert len(checks)==8 and min(map(margin,checks))>Ball.unit//4

    # All old zeros of C in the nonzero-scale affine family.
    import sympy as S
    a,x=S.symbols("a x")
    D=a**3-7*a*a+10*a-2
    S2=a*a-4*a+2
    K=-x*x/2+2*x-1-(3*a-5)*(x-1)*(x-a)/D
    U=S.Poly(K,x)
    h=2*U.nth(2)/3-1
    NC=S.cancel(3*S2*D*(1+U.nth(1)+h-h*(x-1)/S2+2*U.nth(2)*x/3))
    cpols=((1,-7,4),(-6,45,-90,60,-14,1),(-9,23,-14,2))
    for i,T in enumerate((1,a,2*a-1)):
        factor=((a-3)*S2,2-a,-D)[i]
        assert S.expand(NC.subs(x,T)-factor*sum(v*a**j for j,v in enumerate(cpols[i])))==0

    checks=[]
    for zi,cp in enumerate(cpols):
        P=[v*one for v in cp]
        aa=cover(P,100)
        assert len(aa)==(2,5,3)[zi]
        for ai in aa:
            a=tighten(P,ai)
            assert a is not None
            old=(one,a,2*a-1)
            K,C=ap["old_data"](a)
            gamma=sep(K[2]*(C[1]+one/3))
            assert peval(C,old[zi]).contains0()
            Qi=hull(old[:zi]+old[zi+1:])
            H=sub(K,scale(Qi,gamma/sep(C[1])))
            for ti,T in enumerate(old):
                if ti==zi:
                    continue
                QT=hull(old[:ti]+old[ti+1:])
                checks.append(M(mul([-T,one],mu(mul(QT,H)))))
    assert len(checks)==20 and 5*min(map(margin,checks))>Ball.unit
    print("Non-old penultimate: 2+3+3 primitive-row boxes and 20 first-calibration degree-drop cuts.")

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

def mesh_fibres(u):
    (Ball,one,zero,peval,sep,margin,cover,hull,RT,add,mul,scale,sub,quo,mu,M,tighten,xmul)=(
        u[k]for k in ("Ball","one","zero","peval","sep","margin","cover","hull","RT","add",
                       "mul","scale","sub","quo","mu","M","tighten","xmul"))
    ap,packet=u["ap"],u["p"]
    J=packet["prior"]["JN"]
    _,_,_,_,G,R,S=packet["prior"]["box"]
    rho,sigma=R/sep(G),S/sep(G)
    sep(rho-one); sep(sigma-one); sep(rho-sigma)
    mesh=hull([one,rho,sigma])
    assert all(M([zero]*j+mesh).contains0()for j in range(3))
    defect=sep(M([zero]*3+mesh))
    assert margin(defect)>Ball.unit//32

    def weight(r,s,t):
        P=hull([s,t])
        return sep(M(P)/sep(peval(P,r)))
    weight1=weight(one,rho,sigma)

    def delta_poly(P,T):
        JP=[[zero]]+[scale(v,one/(i+1))for i,v in enumerate(P)]
        MUP=[sub(v,P[i]if i<len(P)else [zero])for i,v in enumerate(JP)]
        return ap["xm"](xmul([scale(T,-one),[one]],MUP))

    def at_x(P,x):
        return add(*(scale(v,x**i)for i,v in enumerate(P)))

    sites=([one],[zero,one],[-one,2*one])
    misses=0
    cuts=[]
    for ti,T in enumerate(sites):
        QT=[[one]]
        for i,x in enumerate(sites):
            if i!=ti:
                QT=xmul(QT,[scale(x,-one),[one]])
        for wi,(w,s)in enumerate(((rho,sigma),(sigma,rho))):
            weights=weight(s,one,w)
            if ti:
                # This is the linear factor after the exact mesh reduction.
                H=[[-s],[one]]
            else:
                A=scale(at_x(QT,one),weight1)
                B=scale(at_x(QT,s),weights)
                h1=scale(sub(scale(A,(w-one)/(s-w)),B),one/(s-one))
                h2=scale(mul(A,B),-(one-w)*(one-s)/defect)
                H=[add(sub(B,h1),scale(h2,s)),sub(h1,scale(h2,one+s)),h2]
            projection=delta_poly(xmul(QT,H),T)
            assert len(projection)==(7 if ti==0 else 3)
            sep(projection[-1])
            aa=cover(projection,90)
            assert len(aa)==(4 if ti==wi==0 else 2)
            for ai in aa:
                a=tighten(projection,ai)
                assert a is not None
                old=(one,a,2*a-1)
                t=old[ti]
                hs=[peval(v,a)for v in H]
                ht=sep(peval(hs,t))
                K,C,gamma,Q,model,_=linked_data(u,old)
                k=sep(peval(K,t))
                Qt=hull(old[:ti]+old[ti+1:])
                f=mu(K)
                Y=quo(add(scale(mul(C,hs),k),scale(f,ht)),[-t,one])
                assert len(Y)==3
                den=2*sep(Y[2])
                disc=Y[1]*Y[1]-4*Y[2]*Y[0]
                if disc.hi<0:
                    misses+=1
                    continue
                d=packet["square_root"](disc)

                R=RT(t)
                _,Br=model(R)
                _,Bx=model(J([zero]+K))
                Px=add(Bx,[zero,one])
                JX,Rstar=mu([zero]+K),mu(f)
                Vq=quo(sub(scale(K,ht),scale(hs,k)),[-t,one])
                for y in ((-Y[1]-d)/den,(-Y[1]+d)/den):
                    QP=mul(Q,hull([y,w]))
                    z=M([zero]+QP)/sep(M(QP))
                    V1=peval(Vq,z)
                    ell=gamma*ht*peval(Qt,z)-peval(C,z)*V1
                    h=-(z-y)*V1
                    py,by=peval(Px,y),peval(Br,y)
                    for i,x in enumerate(old):
                        if i!=ti:
                            cuts.append(by*(ell*(peval(JX,x)-y*peval(f,x))+h*peval(Rstar,x))
                                        -peval(R,x)*(ell*py+h*(1-py)))
    assert misses==2 and len(cuts)==48
    assert min(map(margin,cuts))>Ball.unit//64
    print("Affine terminal masks at the two penultimate mesh clocks: 4+2+2+2+2+2 old boxes, 2 negative discriminants.")
    print("24 ordered early lifts; all 48 actual old third-row cuts exceed 2^-6.")

def joint_linear_core():
    from sympy import QQ
    from sympy.polys.rings import ring
    A,a=ring("a",QQ)
    P,X=ring("X",A.to_domain())
    G=P.ground_new
    D=a**3-7*a*a+10*a-2
    S2=a*a-4*a+2
    H=(a-3)*(a-2)**2*(a-1)**3
    E=4*a**3-24*a*a+39*a-17
    b=2*a-1
    Fs=(a-1)**2*S2*E
    Q=(X-1)*(X-G(a))*(X-G(b))
    cs=3*S2*D
    kn=D*(-X*X+4*X-2)-2*G(3*a-5)*(X-1)*(X-G(a))
    n1,n2=kn[1,],kn[2,]
    h=n2-3*D
    cn=G(cs+3*S2*n1/2+S2*h+h)+G(S2*n2-h)*X
    J=lambda p:P.from_dict({(j+1,):c/(j+1)for (j,),c in p.items()})
    assert G(cs)*(J(kn)-kn)+cn*kn == 2*G(H)*Q
    p2=3*a-5
    px=G(2*(a-2)*(a-1)*(2*a-3))-G(2*(a+1)*p2)*X+G(p2)*X*X
    ux1=-3*(a-1)*(2*a*a-10*a+11)
    v=((a-3)**2*(a*a-6*a+7),(a-3)*(a-2)*(a*a-5*a+5),2*(a-3)*(a-2)**2*(a-1),
        6*(a-2)**2*(a-1)**2,24*(a-1)**4)
    def numerator_model(R):
        F=G(S2*E*R.evaluate(X,A.one))*Q.exquo(X-1)
        F+=G(2*E*R.evaluate(X,a))*Q.exquo(X-G(a))
        F-=G(D*R.evaluate(X,b))*Q.exquo(X-G(b))
        for x in (A.one,a,b):
            assert F.evaluate(X,x)*kn.evaluate(X,x)==2*D*Fs*R.evaluate(X,x)
        U=(kn*F-2*G(D*Fs)*R).exquo(Q)
        return U,cn*U-2*G(H)*F
    Ux,Bx=numerator_model(J(X*kn))
    rxscale=4*D*H*Fs
    assert G(rxscale)*px==G(4*E)*(G(rxscale)*X+Bx)
    assert rxscale*ux1==2*E*cs*Ux[1,]
    for j,w in enumerate(v):
        U,B=numerator_model(X**j)
        S=G(p2)*(G(cs*U[1,])+B)-G(B[2,])*(G(2*ux1)+px)
        slope=2*p2*w
        assert S == G(D*Fs)*(G((a-4)*slope+2*H*factorial(j))+G(slope)*X)
    m=5-3*a
    q=G(m)*X*X+G(12*a*a-26*a+10)*X+G(-8*a**3+12*a*a+11*a-15)
    qc=-23*a**3+115*a*a-191*a+105
    assert q.evaluate(X,4-a)==qc and q.diff(X).evaluate(X,4-a)==2*m*m
    return v,H,m,qc

def exclude_joint_linear_identity(u,linked_data,*,check_mask=False):
    (Ball,one,zero,peval,sep,margin,add,mul,scale,cover,tighten,mu) = (
        u[k] for k in ("Ball","one","zero","peval","sep","margin","add","mul","scale","cover","tighten","mu"))
    v,h,m,qc=joint_linear_core()
    def enc(p):
        return [one*int(c.numerator)/int(c.denominator)
                for c in (p.get((j,),p.ring.domain.zero)for j in range(p.degree()+1))]
    v,H,Dp,Qc=list(map(enc,v)),enc(h),enc(m),enc(qc)
    rc=list(zip(u["R0"],u["R1"],u["R2"]))
    cuts=[]; masked=[]
    for ti,T in enumerate(([one],[zero,one],[-one,2*one])):
        R=[add([r0],scale(T,r1),scale(mul(T,T),r2))for r0,r1,r2 in rc]
        V=add(*(mul(r,w)for r,w in zip(R,v)))
        ell=add(*(scale(r,factorial(j))for j,r in enumerate(R)))
        H_ell=mul(H,ell)
        quad=add(mul(mul(Dp,Qc),mul(V,V)),scale(mul(mul(Dp,Dp),mul(V,H_ell)),2),mul(H_ell,H_ell))
        assert (len(ell)-1,len(quad)-1)==((0,12),(2,16),(2,16))[ti]
        terminal_cuts=[]
        for branch,P in enumerate((ell,quad)):
            sep(P[-1])
            boxes=cover(P,95)
            assert len(boxes)==((0,6),(2,10),(2,10))[ti][branch]
            for box in boxes:
                a=tighten(P,box)
                assert a is not None
                for g in (a-1,a-2,a-3,3*a-5,a**3-7*a*a+10*a-2,a*a-4*a+2,4*a**3-24*a*a+39*a-17):
                    sep(g)
                y=4-a+peval(H_ell,a)/sep(peval(Dp,a)*peval(V,a))
                old=(one,a,2*a-one)
                K,_,_,_,model,_=linked_data(u,old)
                if check_mask:
                    vt=u["VT"](old[ti])
                    for tj in range(3):
                        if tj==ti:
                            continue
                        d=old[3-ti-tj]
                        Rp=u["RT"](old[tj])
                        Pm=u["sub"](scale(Rp,peval(vt,d)),scale(vt,peval(Rp,d)))
                        _,Bp=model(Pm)
                        masked.append(margin(peval(Bp,y)))
                JX=[zero,zero]+[v0/(j+2)for j,v0 in enumerate(K)]
                Ux,Bx=model(JX)
                p=add([zero,one],Bx)
                Rt=u["RT"](old[ti])
                _,Br=model(Rt)
                py,by=peval(p,y),peval(Br,y)
                f=mu(K)
                star=mu(f)
                for ii,i in enumerate(old):
                    if ii!=ti:
                        Ri=peval(Rt,i)
                        Ai=by*(peval(JX,i)-i*peval(K,i)-y*peval(f,i))-Ri*py
                        Bi=by*peval(star,i)-Ri*(one-py)
                        terminal_cuts.append(p[2]*Ai+(Ux[1]+py)*Bi)
        assert len(terminal_cuts)==(12,24,24)[ti]
        cuts.extend(terminal_cuts)
    assert len(cuts)==60 and min(map(margin,cuts))>Ball.unit//16
    print("Affine old terminal / unmasked old third: no joint linear-z identity (0+6, 2+10, 2+10 a boxes; all 60 direct receipt cuts >2^-4).")
    if check_mask:
        assert len(masked)==60 and min(masked)>Ball.unit//4
        print("Affine sole terminal mask / old penultimate: all 60 first-clock cuts on the shared joint-slope boxes exceed 1/4.")

def primitive_pivot_polys():
    from sympy import QQ
    from sympy.polys.rings import ring
    R, a, *moments = ring("a,m0,m1,m2,m3,m4,m5,m6", QQ)
    P, X = ring("X", R.to_domain())
    G = P.ground_new
    D = a**3-7*a*a+10*a-2
    S2 = a*a-4*a+2
    H = (a-3)*(a-2)**2*(a-1)**3
    cs = 3*S2*D
    kn = D*(-X**2+4*X-2)-2*G(3*a-5)*(X-1)*(X-G(a))
    n1, n2 = kn[1,], kn[2,]
    h = n2-3*D
    c0, c1 = cs+3*S2*n1/2+S2*h+h, S2*n2-h
    cn = G(c0)+G(c1)*X
    b = 2*a-1
    Q = (X-1)*(X-G(a))*(X-G(b))
    J = lambda p: P.from_dict({(j+1,): c/(j+1) for (j,), c in p.items()})
    M = lambda p: sum(c*moments[j] for (j,), c in p.items())
    assert G(cs)*(J(kn)-kn)+cn*kn == 2*G(H)*Q
    out = []
    for T, guard, degree in zip((R.one,a,b), (D,D*S2,S2), (9,8,11)):
        QT = Q.exquo(X-G(T))
        delta = lambda p: M((X-G(T))*(J(p)-p))
        d0,d1,d2 = delta(QT),delta(Q),delta(X*Q)
        kt = kn.evaluate(X,T)
        rho = cn*(G(n1+n2*T)+G(n2)*X)-2*G(H)*QT
        assert -G(cs)*(J(kn)-kn)-G(kt)*cn == (X-G(T))*rho
        F = kt*d0*(c0*d1+c1*d2)+sum(c*d2**j*d1**(2-j) for (j,),c in rho.items())
        F = F.exquo(guard)
        assert F.degree(a) == degree
        out.append(F)
    return out

def exclude_singular_primitive(u, linked_data):
    Ball,one,zero,peval,sep,margin,hull,add,mul,scale,sub,cover,tighten,M,mu = (
        u[k] for k in ("Ball","one","zero","peval","sep","margin","hull","add","mul",
                       "scale","sub","cover","tighten","M","mu"))
    powers = [[one,m,m*m] for m in (M([zero]*j+[one]) for j in range(7))]
    def enclose(poly):
        out = [zero]*(poly.degree(poly.ring.gens[0])+1)
        for (j,*exps), c in poly.items():
            w = int(c.numerator)*one/int(c.denominator)
            for i,e in enumerate(exps):
                w *= powers[i][e]
            out[j] += w
        return out
    cuts = []
    for ti,(F,count) in enumerate(zip(primitive_pivot_polys(),(7,6,5))):
        P = enclose(F)
        sep(P[-1])
        boxes = cover(P,95)
        assert len(boxes) == count
        for ai in boxes:
            a = tighten(P,ai)
            assert a is not None
            for x in (a-1,a-2,a-3,3*a-5,a**3-7*a*a+10*a-2,a*a-4*a+2):
                sep(x)
            old = (one,a,2*a-one)
            T = old[ti]
            QT = hull(old[:ti]+old[ti+1:])
            K,C,gamma,Q,_,compatibility = linked_data(u,old)
            k = sep(peval(K,T))
            delta = lambda p: M(mul([-T,one],mu(p)))
            d0,d1,d2 = delta(QT),sep(delta(Q)),delta([zero]+Q)
            y = d2/d1
            for x in old:
                sep(y-x)
            Cy = sep(peval(C,y))
            lam = gamma*peval(QT,y)-Cy*(K[1]+K[2]*(y+T))
            assert (Cy*d0-lam*d1/k).contains0()
            A = [M([zero]*j+QT) for j in range(5)]
            sep(u["ap"]["det"]([[A[r+c] for c in range(3)] for r in range(3)]))
            c0,c1,c2 = masked_cardinal_quadratic(u,A,T,y,lam,k*Cy)
            sep(c2)
            disc = c1*c1-4*c0*c2
            assert disc.lo > 0
            sq = Ball(isqrt(disc.lo*Ball.unit),isqrt(disc.hi*Ball.unit)+1)
            zplus,zminus = (-c1+sq)/(2*c2),(-c1-sq)/(2*c2)
            sep(zplus-zminus)
            row = [peval(r,y) for r in compatibility(T)]
            assert len(row) == 3
            for z in (zplus,zminus):
                for x in (*old,y):
                    sep(z-x)
                assert peval([c0,c1,c2],z).contains0()
                cuts.append(peval(row,z))
    assert len(cuts) == 36 and 4*min(map(margin,cuts)) > Ball.unit
    print("Affine sole terminal mask / non-old penultimate: D*=0 has 7+6+5 old-parameter boxes and 36 early-row cuts >1/4.")

def old_penultimate_leading_weights():
    from sympy import QQ
    from sympy.polys.rings import ring
    A,a=ring("a",QQ)
    D=a**3-7*a*a+10*a-2
    S2=a*a-4*a+2
    e=4*a**3-24*a*a+39*a-17
    k2=-D-2*(3*a-5)
    C1=S2*k2-(k2-3*D)
    v=[
       (a-3)**2*(a-2)**2*(2*a*a-10*a+11),
       (a-3)**2*(a-2)**3*(2*a-3),
       4*(a-3)*(a-2)**4*(a-1),
       6*(a-3)*(a-2)**2*(a-1)**2*(2*a-3),
       6*(a-1)**3*(8*a**3-48*a*a+87*a-49)]
    for j,w in enumerate(v):
        I2=S2*e+2*e*a**j-D*(2*a-1)**j
        assert 2*(a-1)**2*w+k2*I2+2*(a-1)**2*e*C1*int(j==4)==0
        assert (w-v[0]*(2*a-1)**j).rem(e)==0
    return [[int(p.get((i,),0))for i in range(p.degree()+1)]for p in v]

def masked_cardinal_quadratic(u,A,T,y,lam,kCy):
    add,mul,scale,sub=(u[k] for k in ("add","mul","scale","sub"))
    m=[[A[j+1],-A[j]] for j in range(4)]
    A0=sub(mul(m[1],m[1]),mul(m[0],m[2]))
    B0=sub(mul(m[1],m[2]),mul(m[0],m[3]))
    G0=sub(mul(m[2],m[2]),mul(m[1],m[3]))
    Om=add(G0,scale(B0,-T),scale(A0,T*T))
    N=sub(B0,scale(A0,T+y))
    return sub(scale(Om,lam),scale(N,kCy))


def exclude_old_penultimate_model_degeneracies(u,*,cubic=False):
    (Ball,one,zero,peval,sep,margin,hull,RT,VT,add,mul,scale,sub,quo,cover,tighten,M,R0,R1,R2)=(
      u[k] for k in ("Ball","one","zero","peval","sep","margin","hull","RT","VT","add","mul",
                     "scale","sub","quo","cover","tighten","M","R0","R1","R2"))
    V0,V1=(VT.__globals__[j] for j in ("V0","V1"))
    olds=([one],[zero,one],[-one,2*one])
    weights=[[one*c for c in p] for p in old_penultimate_leading_weights()]
    v_counts=[]; b_counts=[]; y_counts=[]; z_counts=[]; y_negative=[]; z_negative=[]
    opposite=[]; slopes=[]; cuts=[]
    def model_at_parameter(f0,f1,f2,t):
        t2=mul(t,t)
        return [add([r0],scale(t,r1),scale(t2,r2)) for r0,r1,r2 in zip(f0,f1,f2)]
    def evaluate_at(P,x):
        out=P[-1]
        for v in P[-2::-1]:
            out=add(mul(out,x),v)
        return out
    def weight(P):
        return add(*(mul(c,w) for c,w in zip(P,weights)))
    def roots(coefficients):
        c0,c1,c2=coefficients
        sep(c2)
        disc=sep(c1*c1-4*c0*c2)
        if disc.hi<0:
            return ()
        sq=Ball(isqrt(disc.lo*Ball.unit),isqrt(disc.hi*Ball.unit)+1)
        return (-c1-sq)/(2*c2),(-c1+sq)/(2*c2)
    def powers(t):
        out=[[one]]
        for _ in range(4):out.append(mul(out[-1],t))
        return out

    for it,ip,id0 in permutations(range(3)):
        T,tau,d=(olds[j] for j in (it,ip,id0))
        V=[add([v0],scale(T,v1)) for v0,v1 in zip(V0,V1)]
        RP=model_at_parameter(R0,R1,R2,tau)
        vd,rd=evaluate_at(V,d),evaluate_at(RP,d)
        if cubic:
            # P(T)/(T-d) by exact alternating monomial divided differences.
            TT,DD=powers(T),powers(d)
            parameter=add(*(mul(sub(mul(V[k],RP[j]),mul(RP[k],V[j])),
                                mul(mul(TT[k],DD[k]),add(*(mul(TT[j-k-1-l],DD[l])
                                                         for l in range(j-k)))))
                            for j in range(1,5) for k in range(j)))
        else:
            sep(vd[-1])
            vf=cover(vd,85)
            v_counts.append(len(vf))
            for box in vf:
                a=tighten(vd,box) or box
                opposite.append(margin(peval(rd,a)))
            parameter=sub(mul(vd,weight(RP)),mul(rd,weight(V)))
            if id0==2:
                # The weight coefficients reduce to v_0 b^j modulo E_b.
                # The homogeneous model has P(b)=0 in exactly this role.
                parameter=quo(parameter,[-17*one,39*one,-24*one,4*one])
        sep(parameter[-1])
        bf=cover(parameter,90 if cubic else 85)
        b_counts.append((len(parameter)-1,len(bf)))
        ny=nz=yn=zn=0
        for box in bf:
            a=tighten(parameter,box) or box
            for s in (a-1,a-2,a-3,3*a-5,a**3-7*a*a+10*a-2,
                      a*a-4*a+2,4*a**3-24*a*a+39*a-17):
                sep(s)
            old=(one,a,2*a-one)
            T,tau,d=(old[j] for j in (it,ip,id0))
            P=sub(scale(RT(tau),sep(peval(vd,a))),scale(VT(T),peval(rd,a)))
            K,C,gamma,_,model,compatibility=linked_data(u,old)
            _,B=model(P)
            if cubic:
                assert peval(P,T).contains0()
                yy=roots(B)
            else:
                assert B[2].contains0()
                slope=sep(B[1])
                slopes.append(margin(slope))
                yy=(-B[0]/slope,)
            if not yy:
                yn+=1
                continue
            ny+=len(yy)
            QT=hull(old[:it]+old[it+1:])
            A=[M([zero]*j+QT) for j in range(5)]
            k=sep(peval(K,T))
            mat=compatibility(T)
            for y in yy:
                Cy=peval(C,y)
                lam=gamma*peval(QT,y)-Cy*(K[1]+K[2]*(y+T))
                zz=roots(masked_cardinal_quadratic(u,A,T,y,lam,k*Cy))
                if not zz:
                    zn+=1
                    continue
                nz+=len(zz)
                row=[peval(r,y) for r in mat]
                assert len(row)==3
                cuts.extend(margin(peval(row,z)) for z in zz)
        y_counts.append(ny)
        z_counts.append(nz)
        y_negative.append(yn)
        z_negative.append(zn)
    if cubic:
        assert b_counts==[(5,3),(5,3),(7,5),(6,4),(7,5),(6,4)]
        assert y_counts==[6,4,10,6,10,8] and z_counts==[12,6,20,12,20,14]
        assert y_negative==[0,1,0,1,0,0] and z_negative==[0,1,0,0,0,1]
        assert min(cuts)>Ball.unit//16
        print("Affine sole mask / old penultimate cubic pivot: 24 old, 44 first and 84 second boxes; 84 existing compatibility cuts >2^-4.")
        return
    assert v_counts==[4,4,5,1,5,1] and min(opposite)>Ball.unit//64
    assert b_counts==[(9,5),(12,8),(8,4),(9,5),(11,7),(9,5)] and min(slopes)>32*Ball.unit
    assert z_negative==[0,1,0,0,1,0] and z_counts==[10,14,8,10,12,10]
    assert 2*min(cuts)>Ball.unit
    print("Affine sole mask / old penultimate: 20 endpoint-model guards >2^-6.")
    print("Affine sole mask / old penultimate: 34 first-slope boxes >2^5, two negative discriminants, 64 existing compatibility cuts >1/2.")


def direct_mask_polys(u,ti,ip):
    from math import comb
    from itertools import permutations
    from sympy import QQ
    from sympy.polys.rings import ring
    A,a=ring("a",QQ)
    P,X=ring("X",A.to_domain()); G=P.ground_new
    D=a**3-7*a*a+10*a-2
    S2=a*a-4*a+2
    E=4*a**3-24*a*a+39*a-17
    H=(a-3)*(a-2)**2*(a-1)**3
    Fs=(a-1)**2*S2*E
    b=2*a-1; cs=3*S2*D
    kn=D*(-X**2+4*X-2)-2*G(3*a-5)*(X-1)*(X-G(a)); k1,k2=kn[1,],kn[2,]
    h=k2-3*D; cn=G(cs+3*S2*k1/2+S2*h+h)+G(S2*k2-h)*X
    Q=(X-1)*(X-G(a))*(X-G(b))

    bw=[]
    for j in range(5):
        Xj=X**j
        I=G(S2*E)*Q.exquo(X-1)+G(2*E*a**j)*Q.exquo(X-G(a))-G(D*b**j)*Q.exquo(X-G(b))
        U=(kn*I-G(2*D*Fs)*Xj).exquo(Q)
        B=cn*U-2*G(H)*I
        bw.append(P.from_dict({(c,):B[c,].exquo(D*S2*(a-1)**2) for c in range(3)}))
    pn=G(2*(a-2)*(a-1)*(2*a-3))-G(2*(a+1)*(3*a-5))*X+G(3*a-5)*X**2
    J=lambda R:P.from_dict({(i+1,):v/(i+1)for(i,),v in R.items()})
    mu=lambda R:J(R)-R

    for j,R in enumerate(bw):
        for w in (R-G(b**j)*bw[0]).values():
            assert w.rem(E)==0

    T=(A.one,a,b)[ti]
    QT=Q.exquo(X-G(T))
    mh2=QT*mu(mu(kn))
    mh10=QT*mu(X*kn); mh11=QT*mu(kn)
    HQ=H*QT.evaluate(X,T)
    one,zero,M,add,mul,scale,sub,sep=(u[k] for k in ("one","zero","M","add","mul","scale","sub","sep"))
    def enc(poly):
        return [one*int(c.numerator)/int(c.denominator)for c in (poly.get((j,),A.domain.zero)for j in range(poly.degree()+1))] if poly else [zero]
    def moments(p):
        return add(*(scale(enc(c),M([zero]*j+[one]))for (j,),c in p.items()))
    # Every transformed constant term carries H before enclosing any bank coefficients.
    for p in bw:p.evaluate(X,4-a).exquo(H)
    wb=[[enc(q.get((j,),A.zero))for q in bw]for j in range(3)]
    md2=moments(mh2);md10,md11=moments(mh10),moments(mh11)
    HQ=enc(HQ)
    pr=[enc(pn.get((j,),A.zero)) for j in range(3)]
    R0,R1,R2=(u[k]for k in ("R0","R1","R2")); V0,V1=(u["VT"].__globals__[j]for j in ("V0","V1"))
    old=[[one],[zero,one],[-one,2*one]]
    Tv,iv,dv=(old[i]for i in (ti,ip,3-ti-ip))
    def Rs(t):
        tt=mul(t,t)
        return [add([r0],scale(t,r1),scale(tt,r2))for r0,r1,r2 in zip(R0,R1,R2)]
    R,Rp,V=Rs(Tv),Rs(iv),[add([c0],scale(Tv,c1))for c0,c1 in zip(V0,V1)]
    def B(R0):
        return [add(*(mul(r,q)for r,q in zip(R0,ws)))for ws in wb]
    def ev(P,x):
        r=P[-1]
        for v in P[-2::-1]:r=add(mul(r,x),v)
        return r
    vp,rr=ev(V,dv),ev(Rp,dv)
    BP=[sub(mul(vp,r),mul(rr,v))for r,v in zip(B(Rp),B(V))]
    if 3-ti-ip==2:
        BP=[u["quo"](p,enc(E)) for p in BP]
    BR=B(R)
    Z2=[sub(mul(md2,b),mul(HQ,sub([4*one]if j==0 else [zero],r)))for j,(b,r)in enumerate(zip(BR,pr))]
    Z1=[sub(add(mul(md10,BR[j])if j<3 else [zero],scale(mul(md11,BR[j-1]),-1)if j else [zero]),
            mul(HQ,pr[j])if j<3 else [zero])for j in range(4)]
    return BP,Z2,Z1


def exclude_side_mask_zero_third_tap(u):
    (Ball,one,peval,sep,margin,quo,cover,tighten)=(
      u[k] for k in ("Ball","one","peval","sep","margin","quo","cover","tighten"))
    ap=u["ap"]
    counts=[]; cuts=[]
    for ti,ip in ((1,0),(1,2),(2,0),(2,1)):
        F,Z2,Z1=direct_mask_polys(u,ti,ip)
        fp=ap["polynomial_det"](ap["sylvester"](F,Z2))
        expected=(40,42,46,42)[len(counts)]
        assert len(fp)==expected+1
        sep(fp[-1])
        for x,n in ((1,3),(2,2),(3,1)):
            for _ in range(n):
                divisor=[-x*one,one]
                forward=quo(fp,divisor)
                reverse=quo(fp[::-1],divisor[::-1])[::-1]
                ends=[(max(v.lo,w.lo),min(v.hi,w.hi)) for v,w in zip(forward,reverse)]
                assert all(left<=right for left,right in ends)
                fp=[Ball(left,right) for left,right in ends]
        assert len(fp)==expected-5
        sep(fp[-1])
        boxes=cover(fp,90)
        ny=0
        for a0 in boxes:
            a=tighten(fp,a0) or a0
            for g in (a-1,a-2,a-3,3*a-5,a**3-7*a*a+10*a-2,a*a-4*a+2,4*a**3-24*a*a+39*a-17):
                sep(g)
            values=[[peval(p,a) for p in R] for R in (F,Z2,Z1)]
            sep(values[0][-1])
            ys=cover(values[0],80)
            ny+=len(ys)
            for y0 in ys:
                y=tighten(values[0],y0) or y0
                cuts.append(max(margin(peval(q,y)) for q in values[1:]))
        counts.append((len(boxes),ny))
    assert counts==[(22,44),(22,44),(28,56),(20,40)]
    assert len(cuts)==184 and min(cuts)>Ball.unit//8192
    print("Affine side terminal sole mask / old penultimate: 92 old boxes, 184 first-clock cuts >2^-13; no second-clock lifts.")


def old_penultimate_terminal_one_formal(shared, tau_b, side_a=False, side_penult_b=False, terminal_b_one=False, terminal_b_a=False):
    from sympy import QQ
    from sympy.polys.rings import ring
    A,a,*ms=ring("a,m0,m1,m2,m3,m4,m5,m6",QQ)
    P,X,G,D,S2,e,H,Gb,b,Q,Kn,Cn,J,M,pn=shared["affine"](A,a,ms)
    Q1=Q.exquo(X-1)
    Fb=(a-1)**2*S2*e
    old=(A.one,a,b)
    T=A.one
    if side_a:
        T=a
        Q1=Q.exquo(X-G(T))  # Use the terminal-a, rather than terminal-one, old quotient.
    if terminal_b_one or terminal_b_a:
        T=b
        Q1=Q.exquo(X-G(T))
    cs=3*S2*D
    # Y is the real first clock, Z the real second clock.
    V,Y,Z=ring("Y,Z",A.to_domain()); U=V.ground_new
    def ev(P,t):
        return sum((U(c)*t**j for (j,),c in P.items()),V.zero)
    def norm(R):
        I=G(S2*e*R.evaluate(X,A.one))*Q.exquo(X-1)
        I+=G(2*e*R.evaluate(X,a))*Q.exquo(X-G(a))
        I-=G(D*R.evaluate(X,b))*Q.exquo(X-G(b))
        q=(Kn*I-2*G(D*Fb)*R).exquo(Q)
        # The two numerator factors of the interpolant are exact.
        I.exquo(G((a-1)**2)); q.exquo(G((a-1)**2))
        return ((Cn*q-2*G(H)*I).exquo(G(D*S2*(a-1)**2)),3*q.exquo(G((a-1)**2)))
    bases=[norm(X**j)for j in range(5)]
    for j,(Bj,_)in enumerate(bases):
        for c in (Bj-G(b**j)*bases[0][0]).values():assert c.rem(e)==0
    # The leading B_P coefficient after division by E is a formal unit
    # at each linear old pole: test P=X^j-b^j in the actual homogeneous basis.
    assert all(any((Bj[2,]-b**j*bases[0][0][2,]).evaluate(a,x)for j,(Bj,_)in enumerate(bases))for x in (1,2,3))
    Cx=ev(Cn,Y)
    k1=Kn[1,];k2=Kn[2,]
    if terminal_b_one or terminal_b_a:
        assert not tau_b and not side_a and not side_penult_b
        assert Kn.evaluate(X,T)==-S2*e
        rho=(Cn*(G(k1+k2*T)+G(k2)*X)-2*G(H)*Q1).exquo(G(-S2))
        assert rho==(3*G(D)*(J(Kn)-Kn)-G(e)*Cn).exquo(X-G(T))
        assert rho[2,]==D*Kn[2,] and rho[2,].gcd(e)==A.one
    else:
        rho=(Cn*(G(k1+k2*T)+G(k2)*X)-2*G(H)*Q1).exquo(G(Kn.evaluate(X,T)))
    if side_a:
        assert Kn.evaluate(X,T)==-D*S2 and D.gcd(H*Gb)==A.one and S2.gcd(H*Gb)==A.one
        assert rho==(3*(J(Kn)-Kn)-Cn).exquo(X-G(T))
    mom=[M(X**j*Q1)for j in range(5)]
    q=[U(mom[j+1])-Z*U(mom[j])for j in range(4)]
    a0=q[1]*q[1]-q[0]*q[2]; b0=q[1]*q[2]-q[0]*q[3]; g0=q[2]*q[2]-q[1]*q[3]
    if terminal_b_one or terminal_b_a:
        Cx=U(e)*Cx
    mask=ev(rho,Y)*(g0-U(T)*b0+U(T*T)*a0)+Cx*(b0-(U(T)+Y)*a0)
    t=Z-Y-2
    px=ev(pn,Y)
    ux1=-6*(a-1)*(2*a*a-10*a+11)
    # 4 E U_{J(XK)}/gamma = p_n(0)+u1_n X.
    bx,ux=norm(J(X*Kn))
    assert bx==G(H)*(pn-4*G(e)*X)
    assert ux==G(H)*(G(pn[0,])+G(ux1)*X)
    LX=U(pn.get((1,),A.zero))+U(pn.get((2,),A.zero))*(Y+Z)
    HX=4*U(e)*Y+U(pn[0,])+U(ux1)*Z+t*px
    cr=[]
    for B,Uj in bases:
        LR=U(B[1,])+U(B[2,])*(Y+Z)
        TR=ev(Uj,Z)+t*ev(B,Y)
        row=LX*TR-HX*LR
        assert row.degree(Y)<=2 and row.degree(Z)<=2
        cr.append(V.from_dict({ij:c.exquo(e) for ij,c in row.items()}))
    # Exact collision centres before enclosing sealed data.
    assert Cn.evaluate(X,4-a)==H
    assert H.gcd(Cn[1,]*cs*D*S2*e)==A.one
    assert Gb.gcd(e*D*S2*H)==A.one
    def at_y(pol,y0):
        return [sum(c*y0**j if j else c for (j,k),c in pol.items()if k==i) for i in range(3)]
    for c in at_y(mask,4-a):
        if c:c.exquo(H)
    if terminal_b_one:
        Ga=-Cn.evaluate(X,a).exquo(a-2)
        assert Ga==a**5-14*a**4+60*a**3-90*a**2+45*a-6
        assert Ga.gcd(D*S2*e*H*(3*a-5))==A.one
        assert e.gcd(D*S2*H*(3*a-5))==A.one
        for c in at_y(mask,a):c.exquo(Ga)
    elif terminal_b_a:
        pass  # The relevant d=1 checks use G1 below.
    else:
        for c in at_y(mask,b):
            if c:c.exquo(Gb)
    for row in cr:
        for c in at_y(row,4-a):
            if c:c.exquo(H)
    g=Gb
    for j,(B,_) in enumerate(bases):
        B.evaluate(X,4-a).exquo(H)
        g=g.gcd(B[2,]-b**j*bases[0][0][2,])
        (B-G(b**j)*bases[0][0]).evaluate(X,b).exquo(Gb)
    assert g==A.one
    assert mask.degree(Y)<=2 and mask.degree(Z)<=2
    if side_a:
        assert max(c.degree(a)for c in mask.values())<=6
        assert max(c.degree(a)for row in cr for c in row.values())<=6
        assert max(c.degree(a)for B,_ in bases for c in B.values())<=6

    if tau_b:
        Ga=-Cn.evaluate(X,a).exquo(a-2)
        assert Ga==a**5-14*a**4+60*a**3-90*a**2+45*a-6
        assert Ga.gcd(D*S2*e*H*(3*a-5))==A.one
        for c in at_y(mask,a): c.exquo(Ga)
        F=[B-G(a**j)*bases[0][0]for j,(B,_)in enumerate(bases)if j]
        g=Ga
        for Bj in F:
            Bj.evaluate(X,a).exquo(Ga)
            Bj.evaluate(X,4-a).exquo(H)
            g=g.gcd(Bj[2,])
        assert g==A.one and all(any(v[2,].evaluate(a,i)for v in F)for i in (1,2,3))
        # At a=2 recenter y at the exact zero of C_n; clear only
        # powers of its slope, a unit there.
        den,num=Cn[1,],-Cn[0,];t2=a-2
        assert den.evaluate(a,2)==-6 and (num-a*den).evaluate(a,2)==0
        assert num-(4-a)*den==-H
        def at_ratio(pol,k):
            return sum((c*num**j*den**(2-j)for (j,i),c in pol.items()if i==k),A.zero)
        for Bj in F:
            sum((c*num**j*den**(2-j)for(j,),c in Bj.items()),A.zero).exquo(t2**3)
        for k in range(3):
            at_ratio(mask,k).exquo(t2**3)
            for row in cr:at_ratio(row,k).exquo(t2**2)
        # Coefficient valuations for the outer Sylvester calculation:
        # F: 3(1-j)_+; inner resultant: 2(4-j)_+ + (2-j)_+.
        # The shared level count gives 2*(1*4) + 1*(1*2) = 10.
    if side_penult_b or terminal_b_a:
        assert (side_a or terminal_b_a) and not tau_b
        G1=4*a*a-7*a+1
        assert Cn.evaluate(X,A.one)==(a-3)*S2*G1
        assert G1.gcd(D*S2*e*H*(3*a-5))==A.one
        for c in at_y(mask,A.one):c.exquo(G1)
        F=[Bj-bases[0][0] for Bj,_ in bases[1:]]  # P(1)=0.
        for Bj in F:
            Bj.evaluate(X,A.one).exquo(G1)
            Bj.evaluate(X,4-a).exquo(H)
        # At a=3 centre at the exact zero of C_n.
        den,num=Cn[1,],-Cn[0,];t3=a-3
        assert den.evaluate(a,3)==-24 and (num-den).evaluate(a,3)==0
        assert num-(4-a)*den==-H
        if terminal_b_a:
            # At this true remaining old role d=1, the centre is simple.
            assert (num-den).diff(a).evaluate(a,3)!=0
            assert e.gcd(D*S2*H*(3*a-5))==A.one
        def at_ratio(pol,k):
            return sum((c*num**j*den**(2-j)for (j,i),c in pol.items()if i==k),A.zero)
        for Bj in F:
            sum((c*num**j*den**(2-j)for(j,),c in Bj.items()),A.zero).exquo(t3**2)
        for k in range(3):
            at_ratio(mask,k).exquo(t3**2)
            for row in cr:at_ratio(row,k).exquo(t3)
        # Outer height count (1,4) + (1,2) gives the pole order six.
    if terminal_b_one or terminal_b_a:
        if terminal_b_a:
            pass  # The centre d=1 at a=3 was guarded above.
        else:
            F=[B-G(a**j)*bases[0][0]for j,(B,_)in enumerate(bases)if j]
            for Bj in F:
                Bj.evaluate(X,a).exquo(Ga)
                Bj.evaluate(X,4-a).exquo(H)
            den,num=Cn[1,],-Cn[0,];t2=a-2
            assert den.evaluate(a,2)==-6 and (num-a*den).evaluate(a,2)==0
            assert num-(4-a)*den==-H
            def at_ratio(pol,k):
                return sum((c*num**j*den**(2-j)for (j,i),c in pol.items()if i==k),A.zero)
            for Bj in F:
                sum((c*num**j*den**(2-j)for(j,),c in Bj.items()),A.zero).exquo(t2**3)
            for k in range(3):
                at_ratio(mask,k).exquo(t2**3)
                for row in cr:at_ratio(row,k).exquo(t2**2)
        # Modulo e, keep a degree-two monic factor after localizing at rho's lead.
        def common_rho(f):
            return all(not c.rem(e)for c in (G(rho[2,])*f-G(f.get((2,),A.zero))*rho).values())
        def row_coeff(row,k):
            return P.from_dict({(j,):c for (j,i),c in row.items()if i==k})
        assert all(common_rho(B)for B,_ in bases)
        assert all(common_rho(row_coeff(mask,k))for k in range(3))
        assert max(c.degree(a)for c in mask.values())<=9
        assert max(c.degree(a)for row in cr for c in row.values())<=6
        assert max(c.degree(a)for B,_ in bases for c in B.values())<=6
    return mask,cr,bases

def exclude_old_penultimate_terminal_one(u, tau_b, side_a=False, side_penult_b=False, terminal_b_one=False, terminal_b_a=False):
    Ball=u["Ball"]
    shared=run_path(str(base/"sdirk16-affine-linked-terminal-one-third-replay.py"))
    one,zero,RT,VT,R0,R1,R2,M,add,mul,scale,sub,quo,sep,margin,peval,cover,tighten,hull,mu,xxadd,xxmul,xxsc=(u[k] for k in (
        "one","zero","RT","VT","R0","R1","R2","M","add","mul","scale","sub","quo","sep","margin","peval","cover","tighten","hull","mu",
        "xap","xmul","xsc"))
    enc=shared["enclose_coefficients"](one,zero,[M([zero]*j+[one])for j in range(7)])
    if terminal_b_a:
        Mf,Rf,bases=old_penultimate_terminal_one_formal(shared, tau_b, terminal_b_a=True)
    elif terminal_b_one:
        Mf,Rf,bases=old_penultimate_terminal_one_formal(shared, tau_b, terminal_b_one=True)
    elif side_a:
        if side_penult_b:
            Mf,Rf,bases=old_penultimate_terminal_one_formal(shared, tau_b, side_a=True, side_penult_b=True)
        else:
            Mf,Rf,bases=old_penultimate_terminal_one_formal(shared, tau_b, side_a=True)
    else:
        Mf,Rf,bases=old_penultimate_terminal_one_formal(shared, tau_b)
    ec=[-17*one,39*one,-24*one,4*one]
    old_guards=shared["old_guards"]
    # Two outer coefficient levels: z index, then y index, each carrying an a-polynomial.
    Ms=[[enc(Mf.get((j,k),Mf.ring.domain.zero))for j in range(3)]for k in range(3)]
    R=RT(one); Vr=VT(one)
    const_enc=enc
    if terminal_b_one or terminal_b_a:
        r_terminal=[[r0-r1+r2,2*r1-4*r2,4*r2]for r0,r1,r2 in zip(R0,R1,R2)]
        Rs=[[add(*(mul(const_enc(p.get((j,k),p.ring.domain.zero)),r)
                   for p,r in zip(Rf,r_terminal)))for j in range(3)]for k in range(3)]
        V0,V1=(VT.__globals__[q]for q in ("V0","V1"))
        VP=[[v0-v1,2*v1]for v0,v1 in zip(V0,V1)]
    elif side_a:
        r_terminal=list(zip(R0,R1,R2))
        Rs=[[add(*(mul(const_enc(p.get((j,k),p.ring.domain.zero)),r)
                   for p,r in zip(Rf,r_terminal)))for j in range(3)]for k in range(3)]
        V0,V1=(VT.__globals__[q]for q in ("V0","V1"))
        VP=[list(row)for row in zip(V0,V1)]
    else:
        Rs=[[add(*(scale(const_enc(p.get((j,k),p.ring.domain.zero)),r)for p,r in zip(Rf,R)))for j in range(3)]for k in range(3)]
    def epa(p,x):
        t=p[-1]
        for v in p[-2::-1]:t=add(mul(t,x),v)
        return t
    if tau_b:
        d_poly=[zero,one]
        RP=[[r0-r1+r2,2*r1-4*r2,4*r2]for r0,r1,r2 in zip(R0,R1,R2)]
    else:
        d_poly=[-one,2*one]
        RP=[list(row)for row in zip(R0,R1,R2)]
    if terminal_b_a:
        RP=[list(row)for row in zip(R0,R1,R2)]
        d_poly=[one]
        vb,pb=epa(VP,d_poly),epa(RP,d_poly)
    elif terminal_b_one:
        RP=[[r]for r in R]
        d_poly=[zero,one]
        vb,pb=epa(VP,d_poly),epa(RP,d_poly)
    elif side_a:
        if side_penult_b:
            RP=[[r0-r1+r2,2*r1-4*r2,4*r2]for r0,r1,r2 in zip(R0,R1,R2)]
            d_poly=[one]
        else:
            RP=[[r]for r in R]
        vb,pb=epa(VP,d_poly),epa(RP,d_poly)
    else:
        vb,pb=epa([[v]for v in Vr],d_poly),epa(RP,d_poly)
    FP=[None]*3
    for j in range(3):
        rp=add(*(mul(p,const_enc(raw.get((j,),raw.ring.domain.zero)))for p,(raw,_)in zip(RP,bases)))
        if terminal_b_one or terminal_b_a:
            vp=add(*(mul(const_enc(raw.get((j,),raw.ring.domain.zero)),v)for v,(raw,_)in zip(VP,bases)))
        elif side_a:
            vp=add(*(mul(const_enc(raw.get((j,),raw.ring.domain.zero)),v)for v,(raw,_)in zip(VP,bases)))
        else:
            vp=add(*(scale(const_enc(raw.get((j,),raw.ring.domain.zero)),v)for v,(raw,_)in zip(Vr,bases)))
        c=sub(mul(vb,rp),mul(pb,vp))
        if terminal_b_one or terminal_b_a:
            FP[j]=c
        elif side_penult_b:
            FP[j]=c
        else:
            FP[j]=c if tau_b else quo(c,ec)
    if terminal_b_a:
        assert list(map(len,FP))==[10]*3
    elif terminal_b_one:
        assert list(map(len,FP))==[12]*3
    elif side_a:
        if side_penult_b:
            assert list(map(len,FP))==[10]*3
        else:
            assert list(map(len,FP))==[9]*3
    else:
        assert list(map(len,FP))==[13 if tau_b else 10]*3
    def cut_w(j,k):return xxadd(xxmul(Ms[j],Rs[k]),xxsc(xxmul(Ms[k],Rs[j]),[-one]))
    w20,w21,w10=cut_w(2,0),cut_w(2,1),cut_w(1,0)
    Jp=xxadd(xxmul(w20,w20),xxsc(xxmul(w21,w10),[-one]))
    assert len(Jp)==9
    @__import__("functools").lru_cache(None)
    def powp(a,n): # 0..2 index of the F coefficients
        if not n:return [one]
        return mul(FP[a],powp(a,n-1))
    n=len(Jp)-1
    S=[[2*one],scale(FP[1],-1)]
    Bf=mul(FP[0],FP[2])
    for j in range(2,n+1):S.append(sub(scale(mul(FP[1],S[-1]),-1),mul(Bf,S[-2])))
    result=add(*(mul(mul(Jp[i],Jp[i]),mul(powp(0,i),powp(2,n-i)))for i in range(n+1)),
               *(mul(mul(Jp[i],Jp[j]),mul(S[j-i],mul(powp(0,i),powp(2,n-j))))
                 for j in range(1,n+1) for i in range(j)))
    if terminal_b_a:
        assert len(result)==141
    elif terminal_b_one:
        assert len(result)==157
    elif side_a:
        if side_penult_b:
            assert len(result)==129
        else:
            assert len(result)==121
    else:
        assert len(result)==(157 if tau_b else 133)
    sep(result[-1])
    special_pol=([-6*one,45*one,-90*one,60*one,-14*one,one] if tau_b else
                 [-9*one,23*one,-14*one,2*one])
    if side_penult_b or terminal_b_a:
        special_pol=[one,-7*one,4*one]
    if terminal_b_one:
        special_pol=[-6*one,45*one,-90*one,60*one,-14*one,one]
    for d,mul0 in ((([-one,one],12),([-2*one,one],8),([-3*one,one],6),(special_pol,2),(ec,4))
                   if terminal_b_a else ((([-one,one],12),([-2*one,one],10),([-3*one,one],4),(special_pol,2),(ec,4))
                   if terminal_b_one else (([-one,one],12),([-2*one,one],10 if tau_b else 8),([-3*one,one],6 if side_penult_b else 4),(special_pol,2)))):
        for _ in range(mul0):
            fv,rv=quo(result,d),quo(result[::-1],d[::-1])[::-1]
            ends=[(max(l.lo,r.lo),min(l.hi,r.hi))for l,r in zip(fv,rv)]
            assert all(x<=y for x,y in ends)
            result=[Ball(x,y)for x,y in ends]
    if terminal_b_a:
        assert len(result)==99
    elif terminal_b_one:
        assert len(result)==109
    elif side_a:
        if side_penult_b:
            assert len(result)==99
        else:
            assert len(result)==91
    else:
        assert len(result)==(121 if tau_b else 103)
    sep(result[-1])
    for old in (1,2,3):sep(peval(result,old*one))
    def fast_tighten(poly,box):
        deriv=[i*v for i,v in enumerate(poly) if i]
        lo,hi=box.lo,box.hi
        for _ in range(9):
            derivative=peval(deriv,Ball(lo,hi))
            if not margin(derivative):break
            c=(lo+hi)//2
            delta=-peval(poly,Ball(c))/derivative
            x,y=max(lo,c+delta.lo),min(hi,c+delta.hi)
            if x>y:return None
            if x==lo and y==hi:break
            lo,hi=x,y
        return Ball(lo,hi)
    def quadratic_cover(pol):
        if len(pol)==2:
            return [-pol[0]/sep(pol[1])]
        c0,c1,c2=pol
        sep(c2)
        d=c1*c1-4*c0*c2
        if d.hi<0:return []
        root=Ball(isqrt(max(0,d.lo)*Ball.unit),isqrt(d.hi*Ball.unit)+1)
        x,v=(-c1-root)/(2*c2),(-c1+root)/(2*c2)
        if max(x.lo,v.lo)<=min(x.hi,v.hi):
            return [Ball(min(x.lo,v.lo),max(x.hi,v.hi))]
        return [x,v]
    # Exercise the directed quadratic branch cases before using it on the cover.
    assert len(quadratic_cover([2*one,-3*one,one]))==2
    assert not quadratic_cover([one,zero,one])
    touch=quadratic_cover([zero,zero,one])
    assert len(touch)==1 and touch[0].contains0()
    straddle=quadratic_cover([Ball(-Ball.unit//4,Ball.unit//4),zero,one])
    assert len(straddle)==1 and straddle[0].lo<=-Ball.unit//2 and straddle[0].hi>=Ball.unit//2
    if terminal_b_one or terminal_b_a:
        re=result[:]
        for j in range(len(re)-1,2,-1):
            c=re[j]/ec[-1]
            for k in range(3):re[j-3+k]-=c*ec[k]
        epoles=[fast_tighten(ec,x)or x for x in cover(ec,85)]
        assert len(epoles)==3
        for x in epoles:sep(peval(re[:3],x))
    arange=cover(result,64)
    special=[fast_tighten(special_pol,x)or x for x in cover(special_pol,85)]
    # Reduce modulo the exactly known special factor to avoid evaluating
    # a high-degree polynomial across the uncontracted algebraic root.
    rem=result[:]
    n0=len(special_pol)-1
    for j in range(len(rem)-1,n0-1,-1):
        c=rem[j]/special_pol[-1]
        for k in range(n0):rem[j-n0+k]-=c*special_pol[k]
    if terminal_b_a:
        assert (len(arange),len(special))==(54,2)
    elif terminal_b_one:
        assert (len(arange),len(special))==(68,5)
    elif side_penult_b:
        assert (len(arange),len(special))==(52,2)
    else:
        assert (len(arange),len(special))==((66,5)if tau_b else (54,3))
    for x in special:sep(peval(rem[:n0],x))
    unresolved=[]; counts=[0]*5; cuts=[]; restored_y=0
    def mid(x):return (x.lo+x.hi)/(2*Ball.unit)
    for a0,specialized in ([(x,False)for x in arange]+[(x,True)for x in special]):
        a=fast_tighten(special_pol if specialized else result,a0)or a0
        guards=old_guards(a)[:7]
        if any(g.contains0()for g in guards):
            unresolved.append(("a guard",mid(a),[i for i,g in enumerate(guards)if g.contains0()]))
            continue
        F=[peval(p,a)for p in FP]
        if not margin(F[-1]):
            unresolved.append(("F lead",mid(a),[mid(g)for g in F]));continue
        if specialized:
            if terminal_b_a:
                d=one
            elif terminal_b_one:
                d=a
            elif side_penult_b:
                d=one
            else:
                d=a if tau_b else 2*a-one
            assert peval(F,d).contains0()
            F=quo(F,[-d,one])
            assert len(F)==2
        ya=quadratic_cover(F);counts[0]+=len(ya)
        if specialized:
            assert len(ya)==1
            restored_y+=1
        old=(one,a,2*a-one)
        K,C,gamma,Q,model,compat=linked_data(u,old)
        Ux,Bx=model([zero,zero]+[v/(j+2)for j,v in enumerate(K)])
        if terminal_b_one or terminal_b_a:
            Ur,Br=model(RT(2*a-one))
        elif side_a:
            Ur,Br=model(RT(a))
        else:
            Ur,Br=model(R)
        p=add([zero,one],Bx)
        f=mu(K)
        qs=[M([zero]*j+Q)for j in range(4)]
        O=u["omega_polynomial"](qs,lambda a,b:a*b,lambda a,b:a-b)
        J0=[peval(r,a)for r in Jp]
        ZQ=[[peval(v,a)for v in c]for c in Ms]
        for y0 in ya:
            y=fast_tighten(F,y0)or y0
            jcut=margin(peval(J0,y))
            if jcut:
                counts[1]+=1;cuts.append(jcut);continue
            counts[2]+=1
            cc=[peval(v,y)for v in ZQ]
            if not margin(cc[-1]):
                unresolved.append(("Z lead",mid(a),mid(y),*[mid(v)for v in cc]));continue
            zz=quadratic_cover(cc)
            counts[3]+=len(zz)
            f0=peval(f,y);sy=peval(C,y)*peval(O,y)
            for z0 in zz:
                z=fast_tighten(cc,z0)or z0
                oz=peval(O,z)
                N=sy*peval(K,z)+f0*oz
                D=peval(quo(sub(scale(f,sy),scale(mul(C,O),f0)),[-y,one]),z)
                d=z-y-2
                lx=p[1]+p[2]*(y+z);hx=y+peval(Ux,z)+d*peval(p,y)
                lr=Br[1]+Br[2]*(y+z);tr=peval(Ur,z)+d*peval(Br,y)
                ns=[lx*N+hx*D,lr*N+tr*D,lx*tr-hx*lr]
                x=max(map(margin,ns))
                if x:
                    counts[4]+=1;cuts.append(x)
                else:unresolved.append(("early",mid(a),mid(y),mid(z),[mid(v)for v in ns]))
    assert restored_y==len(special) and not unresolved,(restored_y,counts,unresolved)
    if terminal_b_a:
        assert counts==[110,19,91,178,178] and min(cuts)>Ball.unit//16384,counts
        print("Affine sole mask T=b, old penultimate a: degree 98 (54+2 old), 110 first boxes; 19 inner cuts and 178 actual early cuts >2^-14.")
    elif terminal_b_one:
        assert counts==[141,20,121,240,240] and min(cuts)>Ball.unit//8192,counts
        print("Affine sole mask T=b, old penultimate 1: degree 108 (68+5 old), 141 first boxes; 20 inner cuts and 240 actual early cuts >2^-13.")
    elif side_penult_b:
        assert counts==[106,29,77,154,154] and min(cuts)>Ball.unit//32768,counts
        print("Affine sole mask T=a, old penultimate b: degree 98 (52+2 old), 106 first boxes; 29 inner cuts and 154 actual early cuts >2^-15.")
    elif side_a:
        assert counts==[111,19,92,184,184] and min(cuts)>Ball.unit//32768,counts
        print("Affine sole mask T=a, old penultimate 1: degree 90 (54+3 old), 111 first boxes; 19 inner cuts and 184 actual early cuts >2^-15.")
    elif tau_b:
        assert counts==[137,28,109,206,206] and min(cuts)>Ball.unit//512,counts
        print("Affine sole mask T=1, old penultimate b: degree 120 (66+5 old), 137 first boxes; 28 inner cuts and 206 actual early cuts >2^-9.")
    else:
        assert counts==[111,20,91,176,176] and min(cuts)>Ball.unit//1024,counts
        print("Affine sole mask T=1, old penultimate a: degree 102 (54+3 old), 111 first boxes; 20 inner cuts and 176 actual early cuts >2^-10.")


if __name__=="__main__":
    run_path(str(base/"sdirk16-triple-port.py"))
    from witness import Ball
    saved=Ball.bits,Ball.unit
    try:
        from sys import argv
        tau_b=argv[1:]==["--old-penultimate-early-one-b"]
        one_role=tau_b or argv[1:]==["--old-penultimate-early-one-a"]
        side_a=argv[1:]==["--old-penultimate-early-a-one"]
        side_penult_b=argv[1:]==["--old-penultimate-early-a-b"]
        if side_penult_b:
            side_a=True
        if side_a:
            one_role=True
        terminal_b_one=argv[1:]==["--old-penultimate-early-b-one"]
        terminal_b_a=argv[1:]==["--old-penultimate-early-b-a"]
        if terminal_b_one or terminal_b_a:
            one_role=True
        Ball.bits=2304 if one_role else 896
        Ball.unit=1<<Ball.bits
        p=run_path(str(base/"sdirk16-nonsparse-linked-one-old-penultimate.py"))
        if one_role:
            p["prepare"](radius_bits=1700,rounds=24)
        else:
            p["prepare"]()
        u=p["prepare"].__globals__
        u["u"]["omega_guard"]()
        hankel_guard()
        if one_role:
            if terminal_b_a:
                exclude_old_penultimate_terminal_one(u,tau_b,terminal_b_a=True)
            elif terminal_b_one:
                exclude_old_penultimate_terminal_one(u,tau_b,terminal_b_one=True)
            elif side_a:
                if side_penult_b:
                    exclude_old_penultimate_terminal_one(u,tau_b,side_a=True,side_penult_b=True)
                else:
                    exclude_old_penultimate_terminal_one(u,tau_b,side_a=True)
            else:
                exclude_old_penultimate_terminal_one(u,tau_b)
        elif argv[1:]==["--old-penultimate-third-graph"]:
            exclude_side_mask_zero_third_tap(u)
            exclude_joint_linear_identity(u,linked_data,check_mask=True)
        elif argv[1:] in (["--old-penultimate-guards"],["--old-penultimate-cubic-pivot"]):
            exclude_old_penultimate_model_degeneracies(u,cubic=argv[1]=="--old-penultimate-cubic-pivot")
        else:
            assert len(argv)==1
            sample_old(u)
            hankel_exceptional(u)
            sample_nonold(u)
            nonold_degeneracies(u)
            mesh_fibres(u)
            run_path(str(base/"sdirk16-affine-linked-no-common-row-zero.py"))["symbolic_guard"]()
            exclude_joint_linear_identity(u, linked_data)
            exclude_singular_primitive(u, linked_data)
    finally:
        Ball.bits,Ball.unit=saved
