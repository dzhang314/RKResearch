#!/usr/bin/env python3
"""Old terminal, first non-old and second old, in the no-paid-kernel affine chart."""
from pathlib import Path
from runpy import run_path
import argparse

assert __debug__
base=Path(__file__).resolve().parent

def symbolic_families(HC):

    import sympy as S
    a,x,y=S.symbols('a x y')
    D=a**3-7*a*a+10*a-2
    E=4*a**3-24*a*a+39*a-17
    S2=-a*a+4*a-2
    Gamma=(a-3)*(a-2)**2*(a-1)**3
    NC=-12+90*a-191*a*a+148*a**3-46*a**4+5*a**5+(6-34*a+62*a*a-42*a**3+11*a**4-a**5)*x
    NK=D*(-2+4*x-x*x)-2*(3*a-5)*(x-1)*(x-a)
    O=[1,a,2*a-1]
    Q=S.prod(x-i for i in O)
    QI=[S.prod(x-u for j,u in enumerate(O)if j!=i)for i in range(3)]
    G=-3*S2*D
    K_exact=NK/(2*D)
    k2=S.Poly(NK,x).nth(2)/(2*D)
    k1=S.Poly(NK,x).nth(1)/(2*D)
    h=2*k2/3-1
    C_exact=1+k1+h+h*(x-1)/S2+2*k2*x/3
    assert S.cancel(C_exact-NC/G)==0
    assert S.cancel(k2*(S.diff(C_exact,x)+S.Rational(1,3))-Gamma/(D*G))==0
    assert S.cancel(S.integrate(K_exact,x)+(C_exact-1)*K_exact-Gamma*Q/(D*G))==0
    inv=[S2*E,-2*E,D]
    WB=2*(a-1)**2*(S2*E/2)
    F=[]
    for j in range(5):
        R=x**j
        f=sum(w*R.subs(x,z)*q for w,z,q in zip(inv,O,QI))
        U,r=S.div(NK*f-2*D*WB*R,Q,x)
        assert S.expand(r)==0
        B=S.expand(NC*U-2*Gamma*f)
        F.append((f,B))

    from time import monotonic
    def mk(P):return S.Poly(P,x,a,domain=S.QQ)
    def padded(H,F):
        n=F.degree(x)
        if F.is_zero:return S.Poly(0,a,domain=S.QQ)
        q=H.resultant(F)
        return q*S.Poly(S.Poly(H.as_expr(),x).LC(),a,domain=S.QQ)**(3-n)

    def sym_families(HC):
        SD={
            0:(45,(a-3)**5*(a-2)**2*(a-1)**3*(4*a*a-7*a+1)**4*E**3),
            1:(66,(a-3)*(a-2)**6*(a-1)**3*E**3*(a**5-14*a**4+60*a**3-90*a*a+45*a-6)**4),
            2:(48,(a-3)*(a-2)**2*(a-1)**3*E**3*(2*a**3-14*a*a+23*a-9)**4)}
        for zi,z in enumerate(O):
            v=G+(z-x-2)*NC.subs(x,z)
            power=2 if zi==0 else 1
            d=2*(a-1)**2*S2**power*D**(2 if zi==2 else 1)
            Bs=[mk(v*b+2*Gamma*G*f.subs(x,z)).exquo(mk(d))for f,b in F]
            H=mk(sum(v*a**k*x**j for j,L in enumerate(HC[zi])for k,v in enumerate(L)))
            # Exact sparse sampling of a homogeneous cubic in the five model coefficients.
            dg,den=SD[zi]
            den=S.Poly(den,a,domain=S.QQ)
            checks=list(Bs)
            for i in range(5):
                for j in range(i):
                    checks.extend((Bs[i]+Bs[j],Bs[i]-Bs[j]))
                    for k in range(j):checks.append(Bs[i]+Bs[j]+Bs[k])
            assert len(checks)==35
            for pol in checks:
                r=padded(H,pol)
                assert r.degree()<=dg and r.rem(den).is_zero
            yield zi,dg,den,Bs
    yield from sym_families(HC)


def endpoint_cuts(old,ko,co,zi,ti,y,p,ap,mm,RS,cz_zero=False, gamma_zero=False):
    Ball,one,zero,peval,sep,margin,mul,add,scale,hull,mu=(
        p[k]for k in ("Ball","one","zero","peval","sep","margin","mul","add","scale","hull","mu"))
    VT,det=p["prior"]["VT"],ap["det"]
    J=p["prior"]["JN"]
    def M(P):
        assert len(P)<=len(mm)
        return sum(u*v for u,v in zip(mm,P))
    def distinct(xs):
        for i,x in enumerate(xs):
            for o in xs[:i]:sep(x-o)
    T,z,d=(old[i]for i in (ti,zi,3-ti-zi))
    Q=hull(old)
    c_y=sep(peval(co,y))
    c_z=zero if cz_zero else sep(peval(co,z))
    t=zero if gamma_zero else sep(ko[2]*(co[1]+one/3))/c_y
    az=1+(z-y-2)*c_z
    gg=[sep(peval(ko,r))for r in old]
    cols=[scale(hull([r for j,r in enumerate(old)if i!=j]),
                one/(gg[i]*sep(peval(hull([r for j,r in enumerate(old)if i!=j]),r))))
          for i,r in enumerate(old)]
    def corr(R):
        W=add(*(scale(v,peval(R,r))for r,v in zip(old,cols)))
        u1=ko[2]*W[2]-R[4]
        u0=ko[1]*W[2]+ko[2]*W[1]-R[3]+u1*sum(old)
        B=peval(W,z) if gamma_zero else (u0+u1*y)/t-peval(W,y)
        return W,B,u0+u1*y
    def B(R):return corr(R)[1]
    def K2(R):
        W,v,U=corr(R)
        return U if gamma_zero else az*v+peval(W,z)
    def RT(T):
        return add(RS[0],scale(RS[1],T),scale(RS[2],T*T))
    U=VT(T)
    # vT from p prior uses the original root box, not the tightened model moment box.
    # It is sufficient here and it encloses the same true V_T.
    tr=RT(T)
    assert K2(tr).contains0()
    vZ=peval(U,z)
    ER=[vZ*peval(r,d)-peval(r,z)*peval(U,d)for r in RS]
    cont=K2 if gamma_zero else B
    EB=[vZ*cont(r)-peval(r,z)*cont(U)for r in RS]
    masked=[peval(EB,d),det([ER[::-1]+[zero],[zero]+ER[::-1],
                    EB[::-1]+[zero],[zero]+EB[::-1]])]

    omega=sep(K2(U));bT=sep(B(tr))
    G0=[add(scale(r,omega),scale(U,-K2(r)))for r in RS]
    br=[B(r)for r in G0]
    GG=[add(scale(r,bT),scale(tr,-b))for r,b in zip(G0,br)]
    qb=[peval(r,d)for r in GG]
    tau=-(qb[1]+T*qb[2])/sep(qb[2])
    HH=hull(old+[y,tau])
    w=M([zero]+HH)/sep(M(HH))
    f=add(mul([-z,one],ko),scale(Q,(z-y)*t))
    jF=J(f); FJ,bJ,_=corr(jF)
    FT,_,_=corr(tr)
    def third(xs,ids):
        distinct(xs)
        def D(i):return M(hull([v for j,v in enumerate(xs)if j!=i]))
        lam=D(3)*peval(ko,y) if gamma_zero else -D(3)*peval(mu(ko),y)/c_y
        out=[]
        for i in ids:
            r=xs[i];dd=D(i)
            out.append(bT*(dd*peval(mu(f),r)+lam*(r-z-peval(FJ,r)))
                       +bJ*(lam*peval(FT,r)-dd*peval(tr,r)))
        return out
    fresh=third(old+[y,tau,w],[3-ti-zi,5])

    g=add(GG[0],scale(GG[1],d),scale(GG[2],d*d))
    b=-peval(br,d)
    HH=hull(old+[y])
    QQ=hull([r for i,r in enumerate(old)if i!=ti]+[y])
    F=peval(g,T)
    ratio=-peval(ko,y)/gg[ti] if gamma_zero else peval(mu(ko),y)/(c_y*gg[ti])
    n0,n1,n2=[M([zero]*i+HH)for i in range(3)]
    r0,r1,r2=[F*(M([zero]*i+QQ)+ratio*M([zero]*i+Q))-b*peval(QQ,T)*T**i
              for i in range(3)]
    den=sep(n0*r1-n1*r0)
    p0=(n1*r2-n2*r1)/den
    p1=(n2*r0-n0*r2)/den
    delta=p1*p1-4*p0
    if delta.hi<0:
        return masked,fresh,[]
    S=p["square_root"](delta)
    w,x=(-p1-S)/2,(-p1+S)/2
    return masked,fresh,third(old+[y,w,x],[4,5])




def exceptional(p,ap,mm,RS):
    Ball,one,zero,cover,peval,sep,margin,mul,add,scale,hull,mu=(
        p[k]for k in ("Ball","one","zero","cover","peval","sep","margin",
                      "mul","add","scale","hull","mu"))
    J=p["prior"]["JN"]
    old_data=ap["old_data"]
    def RT(T):
        return add(RS[0],scale(RS[1],T),scale(RS[2],T*T))
    def recover(a,zi,is_gamma_zero):
        old=[one,a,2*a-1]
        z=old[zi]
        K,C=old_data(a)
        if not is_gamma_zero:
            gamma=sep(K[2]*(C[1]+one/3))
        assert peval(C,z).contains0()
        for ti,T in enumerate(old):
            if ti==zi:continue
            R=RT(T)
            qi=[hull([v for j,v in enumerate(old)if j!=i])for i in range(3)]
            F=add(*(scale(q,peval(R,x)/(sep(peval(K,x))*sep(peval(q,x))))
                    for q,x in zip(qi,old)))
            u1=K[2]*F[2]-R[4]
            u0=K[1]*F[2]+K[2]*F[1]-R[3]+u1*sum(old)
            if is_gamma_zero:
                y=-u0/sep(u1)
            else:
                B=add(scale(mul(C,[u0,u1]),one/gamma),scale(F,-1))
                y=-(B[1]+z*B[2])/sep(B[2])
            sep(peval(C,y))
            for x in old:sep(y-x)
            yield endpoint_cuts(old,K,C,zi,ti,y,p,ap,mm,RS,True,is_gamma_zero)
    def record(stream,counts,lower):
        out=[[],[],[],[]]
        for ma,fr,ol in stream:
            out[0].append(ma[0]);out[1].append(ma[1]);out[2].extend(fr);out[3].extend(ol)
        assert list(map(len,out))==counts
        assert all(min(map(margin,col))>n*Ball.unit//d
                   for col,(n,d) in zip(out,lower))
    pols=((1,-7,4),(-6,45,-90,60,-14,1),(-9,23,-14,2))
    for_gam=[]
    for zi,P in enumerate(pols):
        aa=cover([Ball.fromval(v) for v in P],115)
        assert len(aa)==len(P)-1
        for a in aa:
            for_gam.extend(recover(a,zi,False))
    record(for_gam,[20,20,40,40],[(1<<12,1),(1<<35,1),(1,1<<40),(1,1<<40)])
    record((r for a,z in ((2,1),(3,0))for r in recover(Ball.fromval(a),z,True)),
           [4,4,8,8],[(64,1),(1<<26,1),(1,1<<40),(1,1<<40)])
    print("Affine C(z)=0 and gamma=0: 20+4 frames, 48 endpoint and 96 third-row cuts.")

    aa=cover([Ball.fromval(v)for v in (-17,39,-24,4)],110)
    assert len(aa)==3
    out=[[],[]]
    for a in aa:
        old=[one,a,2*a-1]
        b=old[2]
        K,C=old_data(a)
        gamma=sep(K[2]*(C[1]+one/3))
        Q=hull(old);Q2=hull(old[:2]);JQ=J(Q)
        jb=sep(peval(JQ,b))
        assert margin(jb)>Ball.unit//32
        for i,z in enumerate(old):
            Cz=sep(peval(C,z))
            if i<2:
                ys=[z-2+one/Cz]
            else:
                # mu(b)=0 exactly on these fibers, by the primitive K identity.
                m0,m1,m2,m3=mu(K)
                v1=m2+b*m3
                v0=m1+b*v1
                assert (m0+b*v0).contains0()
                pp=add(mul([1+(b-2)*Cz,-Cz],[v0,v1,m3]),
                       [-gamma*peval(Q2,b)])
                ys=cover(pp,105)
                assert len(ys)==3
            for y in ys:
                for x in old:sep(y-x)
                Cy=sep(peval(C,y))
                uy=-sep(peval(mu(K),y))/Cy
                t=gamma/Cy
                for j,T in enumerate(old):
                    if i==j:continue
                    R=RT(T)
                    Fb=sep(peval(R,b))
                    F=add(JQ,scale(R,-jb/Fb))
                    if i<2:
                        value=peval(F,z)+sep(peval(K,z))*Cz/t
                    else:
                        f0,f1=(peval(F,x)/sep(peval(K,x)) for x in old[:2])
                        d=(f1-f0)/sep(a-1)
                        W=lambda x:f0+d*(x-1)
                        value=Cz/t+W(b)-peval(Q2,b)*(peval(Q,y)-peval(F,y)+uy*W(y))/(sep(peval(Q2,y))*uy)
                    out[i==2].append(value)
    assert list(map(len,out))==[12,18]
    assert min(map(margin,out[0]))>Ball.unit//4
    assert min(map(margin,out[1]))>Ball.unit//16
    print("Affine zero third old defect: 12+18 mask-aware paid second-row cuts.")



EXPECTED={(0,1):(14,38,12),(0,2):(14,38,13),(1,0):(17,49,17),
          (1,2):(21,57,21),(2,0):(11,31,11),(2,1):(17,49,17)}

def generic(p,ap,common,gen,mm,RS):
    import sympy as S
    a,x=S.symbols("a x")
    O=[S.Integer(1),a,2*a-1]
    po,old_data,psyl,det,quo=(ap[k]for k in
        ("polynomial_det","old_data","sylvester","det","quotient"))
    Ball,one,zero,mul,add,scale,peval,sep,margin=(p[k]for k in
        ("Ball","one","zero","mul","add","scale","peval","sep","margin"))
    R0,R1,R2=RS
    cover,cut_cubic=gen["quick_cover"],gen["cut_cubic"]
    HC={0:common["HC"],**gen["HC"]}
    def cv(v):
        w=S.Rational(v)
        return Ball.fromval(int(w.p))/int(w.q)
    P=lambda f:[cv(v)for v in S.Poly(f,a,domain=S.QQ).all_coeffs()[::-1]]
    for zi,dg,den,Bs in symbolic_families(HC):
        h=[list(map(cv,P0))for P0 in HC[zi]]
        factors=[]
        for pol,m in S.factor_list(den)[1]:
            factors.extend([P(pol.as_expr())]*m)
        BB=[[P(S.Poly(b.as_expr(),x).nth(j))for j in range(4)]
            for b in Bs]
        for ti,T in enumerate(O):
            if ti==zi:continue
            Tv=P(T)
            R=[add([u],scale(Tv,v),scale(mul(Tv,Tv),w))
               for u,v,w in zip(R0,R1,R2)]
            K=[add(*(mul(r,b[j])for r,b in zip(R,BB)))for j in range(4)]
            A=po(psyl(h,K))
            degree=dg+(0 if ti==0 else 6)
            assert all(v.contains0()for v in A[degree+1:])
            A=A[:degree+1]
            for f in factors:A=quo(A,f)
            roots=cover(A,180)
            lifts=passed=0
            cuts=[[],[],[],[]]
            for a0 in roots:
                hh=[peval(h0,a0)for h0 in h]
                kk=[peval(k0,a0)for k0 in K]
                yy=cut_cubic(hh,145)
                lifts+=len(yy)
                for y in yy:
                    if not peval(kk,y).contains0():continue
                    passed+=1
                    fields=[a0-one,a0-2,a0-3,a0-5*one/3,
                        a0*a0-4*a0+2,a0**3-7*a0*a0+10*a0-2,
                        4*a0**3-24*a0*a0+39*a0-17]
                    od=[one,a0,2*a0-1]
                    assert all(margin(v)for v in fields+[y-v for v in od])
                    ko,co=old_data(a0)
                    assert (all(margin(peval(ko,v))for v in od)and
                            margin(peval(co,od[zi])) and margin(peval(co,y)))
                    ma,fr,ol=endpoint_cuts(od,ko,co,zi,ti,y,p,ap,mm,RS)
                    cuts[0].append(ma[0])
                    cuts[1].append(ma[1])
                    cuts[2].extend(fr)
                    cuts[3].extend(ol)
            na,raw,nold=EXPECTED[zi,ti]
            assert (len(roots),lifts,passed)==(na,raw,na)
            assert list(map(len,cuts))==[na,na,2*na,2*nold]
            for values,(num,dn) in zip(cuts,((32,1),(1<<17,1),(1,1<<40),(1,1<<40))):
                assert min(map(margin,values))>num*Ball.unit//dn
            print("Affine old terminal",(zi,ti),"frames",na,"cubic lifts",raw,
                  "and cleared third-row cuts",2*na,2*nold,flush=True)
    print("Affine generic old terminal: 94 frame lifts and 188+182 cleared third-row cuts.")



def verify():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--generic",action="store_true",help="run only the main projection")
    cli.add_argument("--exceptional",action="store_true",help="run only the three exceptional cases")
    flags=cli.parse_args()
    if flags.generic and flags.exceptional:
        cli.error("choose at most one mode")
    run_path(str(base/"sdirk16-triple-port.py"))
    from witness import Ball
    saved=Ball.bits,Ball.unit
    try:
        Ball.bits=896;Ball.unit=1<<896
        gen=run_path(str(base/"sdirk16-nonsparse-affine-generic-completion.py"))
        common=run_path(str(base/"sdirk16-nonsparse-affine-second-one.py"))
        p,ap=common["p"],common["ap"]
        # The shared functions are executed with the same high-precision sealed data.
        gl=gen["refine_head"].__globals__
        gl.update({k:p[k]for k in ("Ball","one","zero","hull","peval","mul",
                   "add","scale","mu","sep","margin")})
        gl.update({k:ap[k]for k in ("old_data","polynomial_det","sylvester","quotient","det")})
        mm=gen["refine_head"](p["prior"])
        RS=gen["model_rows"](mm)
        if not flags.generic:exceptional(p,ap,mm,RS)
        if not flags.exceptional:generic(p,ap,common,gen,mm,RS)
    finally:
        Ball.bits,Ball.unit=saved

if __name__=="__main__":verify()
