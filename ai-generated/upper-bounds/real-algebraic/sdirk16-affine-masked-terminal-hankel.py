#!/usr/bin/env python3
"""Finite regular clocks, singular Hankel cuts and exact mesh-fibre exclusions."""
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

def third_row_base_locus_sample(u):
    """Nonidentity only, not exclusion of any eligible base-locus fibre."""
    one,zero,Ball,sep,margin,peval,add=(u[k]for k in
        ("one","zero","Ball","sep","margin","peval","add"))
    old=(one,zero,-one)  # exact a=0, independent of physical admissibility
    K,_,_,_,model,_=linked_data(u,old)
    Ux,Bx=model([zero,zero]+[v/(j+2)for j,v in enumerate(K)])
    px=add([zero,one],Bx)
    p0,p1,p2=px
    sep(p2)
    assert (p1+2*p2).contains0()
    residuals=[]
    for T in old:
        Ur,Br=model(u["RT"](T))
        b0,b1,b2=Br
        s0=p2*(Ur[1]+b0)-b2*(Ux[1]+p0)
        s1=sep(p2*b1-b2*p1)
        assert margin(s1)>256*Ball.unit
        assert (s1-p2*(b1+2*b2)).contains0()
        y=-s0/s1
        z0=2-y
        residuals.append(y+peval(Ux,z0)+(z0-y-2)*peval(px,y))
    assert len(residuals)==3
    assert min(map(margin,residuals))>Ball.unit//16
    print("Affine rational-second-clock exceptional locus: three nonidentity checks at a=0.")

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
        sample_old(u)
        hankel_exceptional(u)
        sample_nonold(u)
        nonold_degeneracies(u)
        mesh_fibres(u)
        third_row_base_locus_sample(u)
    finally:
        Ball.bits,Ball.unit=saved
