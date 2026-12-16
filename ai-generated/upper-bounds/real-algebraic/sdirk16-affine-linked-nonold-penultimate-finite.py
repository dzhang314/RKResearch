#!/usr/bin/env python3
"""Affine zero-mask linked old terminal/non-old penultimate: finite ordered clocks."""
from pathlib import Path
from runpy import run_path
from sys import argv

assert __debug__
base = Path(__file__).resolve().parent

def scalar_guard():
    import sympy as S
    y,z,x,t,k,k1,k2,c,c1,q0,q1,o0,o1,o2,d0,d1,d2,w=S.symbols(
        "y z x t k k1 k2 c c1 q0 q1 o0 o1 o2 d0 d1 d2 w")
    gamma=k2*(c1+S.Rational(1,3))
    C=lambda x:c+c1*(x-t)
    K=lambda x:k+k1*(x-t)+k2*(x-t)**2
    QT=lambda x:q0+q1*(x-t)+(x-t)**2
    f=lambda x:gamma*(x-t)*QT(x)-C(x)*K(x)
    om=lambda x:o0+o1*(x-t)+o2*(x-t)**2
    rho=S.cancel((-f(y)/k-C(y))/(y-t))
    Phi=S.cancel((k*C(y)*om(y)+f(y)*o0)/(y-t))
    Ds=d2-y*d1
    E=C(y)*d0+rho*d1
    A=f(y)*Ds*o2-k*om(y)*E
    H=lambda x:1+(x-t)*(rho/C(y)+w*(x-y))
    R=k*C(y)*om(y)*H(z)+f(y)*om(z)
    con=C(y)*Ds*w+E
    assert S.cancel(Ds*R/(z-y)-(A*(z-t)-Ds*Phi+k*om(y)*(z-t)*con))==0
    W=Ds*(gamma*QT(y)+C(y)*k2*(z-y))+k*(z-y)*E
    Dp=Ds*(gamma*C(y)*(q1+y+z-2*t)-gamma*c1*QT(y)-C(y)*C(z)*k2)-k*C(z)*E
    assert S.cancel(C(y)*Ds*(K(z)-k*H(z))-(z-t)*(W-k*(z-y)*con))==0
    assert S.cancel(C(y)*Ds*(gamma*(z-t)*QT(z)-C(z)*(K(z)-k*H(z)))
                    -(z-t)*(z-y)*(Dp+k*C(z)*con))==0
    Ys=S.Symbol("Y")
    Zs=S.Symbol("Z")
    ax=S.Poly(S.expand(A.subs(y,t+Ys)),Ys)
    px=S.Poly(S.expand(Phi.subs(y,t+Ys)),Ys)
    wx=S.Poly(S.expand(W),y,z)
    dx=S.Poly(S.expand(Dp.subs({y:t+Ys,z:t+Zs})),Ys,Zs)
    assert ax.degree()<=3 and px.degree()<=2
    assert wx.degree(y)<=2 and wx.degree(z)<=1
    assert dx.degree(Ys)<=1 and dx.degree(Zs)<=1
    f3=k2/3
    f2=gamma*q1-c*k2-c1*k1
    lead=f3*(d2-t*d1)-k*c1*d0
    assert S.cancel(ax.nth(3)-lead*o2-f3*o1*d1)==0
    assert S.cancel(px.nth(2)-k*c1*o2-f3*o0)==0
    assert S.cancel(dx.coeff_monomial(Ys)-(lead*c-c1*(c*k1-gamma*q0)*d1))==0
    assert S.cancel(dx.coeff_monomial(Ys*Zs)-(lead*c1+(c1*f2-c*f3)*d1))==0

def infinity_identity_guard():
    import sympy as S
    y,z,l,b0,b1,b2,p0,p1,p2,u0,u1,v0,v1=S.symbols(
        "y z l b0 b1 b2 p0 p1 p2 u0 u1 v0 v1")
    P=p0+p1*y+p2*y*y
    B=b0+b1*y+b2*y*y
    L=p1+p2*(y+z)
    R=b1+b2*(y+z)
    A0,A1,A2=p1*b0-b1*p0,p2*b0-b2*p0,p2*b1-b2*p1
    wedge=A0+A1*(y+z)+A2*y*z
    assert S.expand(L*B-R*P-wedge)==0
    H=y+u0+u1*z+(z-y-2)*P
    T=v0+v1*z+(z-y-2)*B
    comp=S.expand(L*T-R*H)
    assert S.Poly(comp,y).nth(2)==S.expand(-b2-A1-A2*z)
    assert S.expand(S.Poly(comp,z).nth(2).coeff(y)-A2)==0
    M=p2*v1-b2*(1+u1)
    assert S.Poly(S.expand(comp.subs(z,y+l)),y).nth(2)==S.expand(2*M+(l-2)*A2)
    c0,c1,o0,o1,o2,f0,f1,f2,f3,k0,k1,k2=S.symbols(
        "c0 c1 o0 o1 o2 f0 f1 f2 f3 k0 k1 k2")
    O=lambda x:o0+o1*x+o2*x*x
    U=lambda x:(c0+c1*x)*O(x)
    f=lambda x:f0+f1*x+f2*x*x+f3*x*x*x
    K=lambda x:k0+k1*x+k2*x*x
    d=S.cancel((U(y)*f(z)-f(y)*U(z))/(z-y))
    assert S.Poly(d,y,z).degree(y)==S.Poly(d,y,z).degree(z)==2
    assert S.Poly(d,y).nth(2)==S.expand(f3*U(z)-c1*o2*f(z))
    assert S.Poly(d,y,z).coeff_monomial(y*y*z*z)==S.expand(f3*(c0*o2+c1*o1)-c1*o2*f2)
    N=U(y)*K(z)+f(y)*O(z)
    assert S.Poly(S.expand(N.subs(z,y+l)),y).nth(5)==S.expand((c1*k2+f3)*o2)


def leading_polys(with_faces=False):
    from sympy import QQ
    from sympy.polys.rings import ring
    names="a,m0,m1,m2,m3,m4,m5,m6"
    if with_faces:
        names+=",r0,r1,r2,r3,r4"
    R,a,*variables=ring(names,QQ)
    M=variables[:7]
    Xr,X=ring("X",R.to_domain())
    G=Xr.ground_new
    D=a**3-7*a*a+10*a-2; S2=a*a-4*a+2
    H=(a-3)*(a-2)**2*(a-1)**3
    Eb=4*a**3-24*a*a+39*a-17
    guards=H*D*S2*Eb*(3*a-5)
    Cscale=3*S2*D
    kn=D*(-X**2+4*X-2)-2*G(3*a-5)*(X-1)*(X-G(a))
    n1,n2=kn[(1,)],kn[(2,)]
    h=n2-3*D
    cn0=Cscale+3*S2*n1/2+S2*h+h
    cn1=S2*n2-h
    f3=n2/3
    b=2*a-1
    Q=(X-1)*(X-G(a))*(X-G(b))
    measure=lambda p:sum(c*M[i] for (i,),c in p.items())
    J=lambda p:Xr.from_dict({(i+1,):c/(i+1) for (i,),c in p.items()})
    assert G(Cscale)*(J(kn)-kn)+(G(cn0)+G(cn1)*X)*kn==2*G(H)*Q
    q=[measure(X**j*Q) for j in range(4)]
    o2=q[1]**2-q[0]*q[2];o1=q[0]*q[3]-q[1]*q[2];o0=q[2]**2-q[1]*q[3]
    R1,t=ring("a",QQ)
    guards1=(t-1,t-2,t-3,3*t-5,t**3-7*t*t+10*t-2,t*t-4*t+2,4*t**3-24*t*t+39*t-17)
    def deflate(p,expected=None):
        assert p
        groups={}
        for (j,*m),c in p.items():
            groups.setdefault(tuple(m),{})[(j,)]=c
        groups={m:R1.from_dict(g) for m,g in groups.items()}
        counts=[]
        for d in guards1:
            n=0
            while True:
                cuts={m:g.div(d) for m,g in groups.items()}
                if any(r for q,r in cuts.values()):
                    break
                groups={m:q for m,(q,r) in cuts.items()}
                n+=1
            counts.append(n)
        if expected is not None:
            assert tuple(counts)==expected
        return R.from_dict({(j,)+m:c for m,g in groups.items() for (j,),c in g.items()})
    output=[]
    for T in (() if with_faces else (R.one,a,b)):
        QT=Q.exquo(X-G(T))
        Del=lambda p:measure((X-G(T))*(J(p)-p))
        d0,d1,dc=Del(QT),Del(Q),Del((X-G(T))*Q)
        ot=o0+T*o1+T*T*o2;op=o1+2*T*o2
        kt=kn.evaluate(X,T)
        ct=cn0+T*cn1
        lead1=Cscale*f3*dc-kt*cn1*d0
        A3=lead1*o2+Cscale*f3*op*d1
        P2=kt*cn1*o2+Cscale*f3*ot
        rl0=ct*(n1+2*T*n2)-2*H*QT.evaluate(X,T)
        f2=n1/2-n2+T*n2
        dl0=lead1*ct-cn1*rl0*d1
        dl1=lead1*cn1+Cscale*d1*(cn1*f2-ct*f3)
        D4=dl0*A3-dl1*d1*P2
        aa,dd=deflate(A3),deflate(D4)
        output.append((aa,dd))
    kt=[kn.evaluate(X,i) for i in (R.one,a,b)]
    oo=[o0+i*o1+i*i*o2 for i in (R.one,a,b)]
    ratios=[deflate(kt[i]*oo[j]-kt[j]*oo[i]) for i,j in ((0,1),(0,2),(1,2))]
    faces=()
    if with_faces:
        rs=variables[7:]
        assert len(rs)==5
        gs=(R.one,a,b)
        qs=[Q.exquo(X-G(t)) for t in gs]
        Is=(a-1)**2*S2*Eb
        rscale=2*D*Is
        bscale=2*H*Is
        Cp=G(cn0)+G(cn1)*X
        fnum=J(kn)-kn
        def numerator_model(r):
            F=G(S2*Eb*r.evaluate(X,gs[0]))*qs[0]
            F+=G(2*Eb*r.evaluate(X,gs[1]))*qs[1]
            F-=G(D*r.evaluate(X,gs[2]))*qs[2]
            for xi in gs:
                assert F.evaluate(X,xi)*kn.evaluate(X,xi)==rscale*r.evaluate(X,xi)
            u1=n2*F.get((2,),R.zero)-rscale*r.get((4,),R.zero)
            u0=n2*F.get((1,),R.zero)+n1*F.get((2,),R.zero)-rscale*r.get((3,),R.zero)-Q[(2,)]*u1
            U=G(u0)+G(u1)*X
            assert kn*F-G(rscale)*r==Q*U
            return U,Cp*U-G(2*H)*F
        pn0=2*(a-2)*(a-1)*(2*a-3)
        pn1=-2*(a+1)*(3*a-5)
        pn2=3*a-5
        un0=(a-2)*(a-1)*(2*a-3)
        un1=-3*(a-1)*(2*a*a-10*a+11)
        # The first physical row model is verified, not a duplicate fit.
        XU,XB=numerator_model(J(X*kn))
        rz=2*D*bscale
        assert G(rz)*(G(pn0)+G(pn1)*X+G(pn2)*X**2)==G(4*Eb)*(G(rz)*X+XB)
        assert G(rz)*(G(un0)+G(un1)*X)==G(2*Eb*Cscale)*XU
        U,B=numerator_model(sum(G(r)*X**j for j,r in enumerate(rs)))
        BU=pn2*B[(1,)]-pn1*B[(2,)]
        B0=4*Eb*B[(2,)]+pn2*B[(0,)]-pn0*B[(2,)]
        MU=pn2*Cscale*U[(1,)]-B[(2,)]*(4*Eb+2*un1)
        # BU, B0, MU clear 4*Eb*bscale from A2, B2+A1, M.
        Omega=G(o0)+G(o1)*X+G(o2)*X**2
        DD=G(f3)*Cp*Omega-G(cn1*o2)*fnum
        assert DD.degree()==2
        # Clear 2*D*Cscale from d2 and from gamma=2*H/(2*D*Cscale).
        fd=DD[(2,)]*B0*B0-DD[(1,)]*B0*BU+DD[(0,)]*BU*BU
        fm=2*H*o2*BU-DD[(2,)]*MU
        faces=(deflate(fd,(4,0,0,0,2,2,2)),deflate(fm,(2,0,1,0,1,1,1)))
        assert tuple(f.degree(a) for f in faces)==(24,17)
    return output,ratios,faces

def affine_first_model(a):
    e=sep(4*a**3-24*a*a+39*a-17)
    p=scale([2*(a-2)*(a-1)*(2*a-3),-2*(a+1)*(3*a-5),3*a-5],one/(4*e))
    ux=scale([(a-2)*(a-1)*(2*a-3),-3*(a-1)*(2*a*a-10*a+11)],one/(2*e))
    return p,ux

def affine_terminal_model(old,K,C,gamma,Q,t):
    R=RT(old[t])
    FR=add(*(scale(Qi,peval(R,i)/(sep(peval(Qi,i))*sep(peval(K,i))))
              for j,i in enumerate(old) for Qi in (hull(old[:j]+old[j+1:]),)))
    Ur=scale(quo(sub(mul(K,FR),R),Q),one/gamma)
    return Ur,sub(mul(C,Ur),FR)

def data(a,t):
    old=(one,a,2*a-one)
    T=old[t]
    K,C=u["ap"]["old_data"](a)
    gamma=sep(K[2]*(C[1]+one/3))
    for x in old:sep(peval(K,x))
    Q=hull(old)
    QT=hull(old[:t]+old[t+1:])
    q=[M([zero]*j+Q) for j in range(4)]
    Om=u["omega_polynomial"](q,lambda a,b:a*b,lambda a,b:a-b)
    X=[zero,one]
    J=lambda P:[zero]+[v/(j+1)for j,v in enumerate(P)]
    f=sub(J(K),K)
    k=sep(peval(K,T))
    Delta=lambda R:M(mul([-T,one],sub(J(R),R)))
    d0,d1,dc=Delta(QT),Delta(Q),Delta([zero]+Q)
    Ds=[dc,-d1]
    rho=quo(sub(scale(f,-one/k),C),[-T,one])
    E=add(scale(C,d0),scale(rho,d1))
    Phi=quo(add(scale(mul(C,Om),k),scale(f,peval(Om,T))),[-T,one])
    A=sub(scale(mul(f,Ds),Om[2]),scale(mul(Om,E),k))
    assert all(c.contains0() for c in A[4:])
    A=A[:4]
    N=add(scale(A,T),mul(Ds,Phi))
    p,ux=affine_first_model(a)
    def p_val(y):
        Ay,Ny=peval(A,y),peval(N,y)
        hy=peval(C,y)
        Dy,Ey=peval(Ds,y),peval(E,y)
        diff=Ny-y*Ay
        Cz=C[0]*Ay+C[1]*Ny
        W=Dy*gamma*peval(QT,y)*Ay+diff*(Dy*hy*K[2]+k*Ey)
        Dp=Dy*(gamma*hy*((QT[1]+y)*Ay+Ny)-gamma*C[1]*peval(QT,y)*Ay-hy*Cz*K[2])-k*Cz*Ey
        LX=Ay*(p[1]+p[2]*y)+p[2]*Ny
        HX=Ay*(y+ux[0])+ux[1]*Ny+(diff-2*Ay)*peval(p,y)
        return LX*W+HX*Dp
    return p_val,T
def result(P,Q):
    n,m=len(P)-1,len(Q)-1
    rows=[[zero]*j+A[::-1]+[zero]*(k-1-j) for A,k in ((P,m),(Q,n)) for j in range(k)]
    return u["numeric_det"](rows)
def iv(poly,model=None):
    from functools import cache
    ms=[M([zero]*j+[one]) for j in range(7)]
    pw=[[v**i for i in range(5)] for v in ms]
    @cache
    def model_factor(powers):
        p=[one]
        for j,e in enumerate(powers):
            for _ in range(e):
                p=mul(p,model[j])
        return p
    out=[zero]*(poly.degree(poly.ring.gens[0])+1)
    for (j,*mp),c in poly.items():
        x=one*int(c.numerator)/int(c.denominator)
        for i,p in enumerate(mp[:7]):
            x*=pw[i][p]
        val=model_factor(tuple(mp[7:]))
        if len(out)<j+len(val):
            out.extend([zero]*(j+len(val)-len(out)))
        for i,p in enumerate(val,j):
            out[i]+=x*p
    return out

def project_sample(a,t):
    # All coefficient arrays are in y. This runs only for the exact a=0 sample.
    old=(one,a,2*a-one)
    T=old[t]
    K,C=u["ap"]["old_data"](a)
    gamma=sep(K[2]*(C[1]+one/3))
    Q=hull(old)
    QT=hull(old[:t]+old[t+1:])
    J=lambda P:[zero]+[v/(j+1) for j,v in enumerate(P)]
    f=sub(J(K),K)
    qs=[M([zero]*j+Q) for j in range(4)]
    Om=u["omega_polynomial"](qs,lambda a,b:a*b,lambda a,b:a-b)
    X=[zero,one]
    k=sep(peval(K,T))
    Delta=lambda R:M(mul([-T,one],sub(J(R),R)))
    d0,d1,dc=Delta(QT),Delta(Q),Delta([zero]+Q)
    Ds=[dc,-d1]
    rho=quo(sub(scale(f,-one/k),C),[-T,one])
    E=add(scale(C,d0),scale(rho,d1))
    Phi=quo(add(scale(mul(C,Om),k),scale(f,peval(Om,T))),[-T,one])
    def cut_degree(P,n):
        # The independent rational identities prove the exact degree cutoffs.
        assert all(v.contains0() for v in P[n+1:])
        return P[:n+1]
    A=cut_degree(sub(scale(mul(f,Ds),Om[2]),scale(mul(Om,E),k)),3)
    N=add(scale(A,T),mul(Ds,Phi))
    p,Ux=affine_first_model(a)
    Ur,Br=affine_terminal_model(old,K,C,gamma,Q,t)
    W0=cut_degree(sub(mul(Ds,sub(scale(QT,gamma),scale([zero]+C,K[2]))),
                      scale([zero]+E,k)),2)
    W1=add(scale(mul(Ds,C),K[2]),scale(E,k))
    Dp0=cut_degree(sub(mul(Ds,sub(sub(scale(mul(C,QT[1:]),gamma),scale(QT,gamma*C[1])),
                                    scale(C,C[0]*K[2]))),scale(E,k*C[0])),1)
    Dp1=cut_degree(sub(scale(mul(Ds,C),gamma-C[1]*K[2]),scale(E,k*C[1])),1)
    Wh=add(mul(A,W0),mul(N,W1))
    Dh=add(mul(A,Dp0),mul(N,Dp1))
    def row(U,B,is_x):
        L=add(mul(A,B[1:]),scale(N,B[2]))
        TT=add(mul(A,sub(add([U[0]],X if is_x else [zero]),mul([2*one,one],B))),
               mul(N,add([U[1]],B)))
        return add(mul(L,Wh),mul(TT,Dh))
    CX,CR=row(Ux,p,True),row(Ur,Br,False)
    assert len(CX)==len(CR)==11
    sep(CX[-1]);sep(CR[-1])
    # Test the cleared code against the original normalized second
    # calibration, not just A(z-T)=D*Phi. This detects a sign drift.
    y0=3*one
    ay,dy,ey=sep(peval(A,y0)),sep(peval(Ds,y0)),peval(E,y0)
    cy=sep(peval(C,y0))
    z0=peval(N,y0)/ay
    h2=-ey/(cy*dy)
    hz=one+(z0-T)*(peval(rho,y0)/cy+h2*(z0-y0))
    assert (k*cy*peval(Om,y0)*hz+peval(f,y0)*peval(Om,z0)).contains0()
    assert margin(z0-y0) and margin(z0-T)
    wx=dy*(gamma*peval(QT,y0)+cy*K[2]*(z0-y0))+k*(z0-y0)*ey
    dx=dy*(gamma*cy*(QT[1]+y0+z0)-gamma*C[1]*peval(QT,y0)
           -cy*peval(C,z0)*K[2])-k*peval(C,z0)*ey
    valx=(p[1]+p[2]*(y0+z0))*wx+(y0+peval(Ux,z0)+(z0-y0-2)*peval(p,y0))*dx
    valr=(Br[1]+Br[2]*(y0+z0))*wx+(peval(Ur,z0)+(z0-y0-2)*peval(Br,y0))*dx
    assert (peval(CX,y0)-ay*ay*valx).contains0()
    assert (peval(CR,y0)-ay*ay*valr).contains0()
    assert margin(result(CX,CR))>(1<<420)*Ball.unit
    assert margin(result(A,Phi))>(1<<24)*Ball.unit
    assert margin(sum(e*dc**i*d1**(2-i) for i,e in enumerate(E)))>Ball.unit//256


def center_coefficients(t):
    # Same guarded monomial functional as in the published common-row rank guard.
    A=[zero,one]
    T=([one],A,[-one,2*one])[t]
    a1=[-one,one];a2=[-2*one,one];a3=[-3*one,one]
    v=[mul(mul(a3,a3),[7*one,-6*one,one]),
       mul(mul(a3,a2),[5*one,-5*one,one]),
       scale(mul(mul(a3,a1),mul(a2,a2)),2),
       scale(mul(mul(a2,a2),mul(a1,a1)),6),
       scale(mul(mul(a1,a1),mul(a1,a1)),24)]
    cf=[add([r0],scale(T,r1),scale(mul(T,T),r2)) for r0,r1,r2 in zip(u["R0"],u["R1"],u["R2"])]
    return add(*(mul(w,vi) for w,vi in zip(cf,v)))


def boxes(P,depth,count):
    sep(P[-1])
    cc=cover(P,depth)
    assert len(cc)==count
    cc=[tighten(P,b) for b in cc]
    assert all(b is not None for b in cc)
    return cc

def first_clock_guards(lead):
    # These leading coefficients are exact low-degree polynomials, not
    # truncated numerical expansions. Their deflation only uses old guards.
    first=[]
    degrees=((11,21),(10,20),(13,23))
    counts=((5,11),(4,10),(7,11))
    for ti,pair in enumerate(lead):
        for j,F in enumerate(pair):
            assert F.degree(F.ring.gens[0])==degrees[ti][j]
            for a in boxes(iv(F),80,counts[ti][j]):
                px,T=data(a,ti)
                first.append(max(margin(px(y)) for y in (zero,one,3*one,-2*one,T)))
    assert len(first)==48 and min(first)>Ball.unit//(1<<25)

    print("Fixed-a regular: 48 leading-degree boxes, each with a nonzero first-clock probe.")


def cardinal_z_guard(ratios):
    # The two z-rows could be identically zero only here. These
    # checks are independent of masks and penultimate placement.
    centre=[]
    for ti,count in enumerate((2,4,4)):
        cf=center_coefficients(ti)
        assert len(cf)==(5,7,7)[ti]
        for a in boxes(cf,85,count):
            old=(one,a,2*a-one)
            K,C=u["ap"]["old_data"](a)
            gamma=sep(K[2]*(C[1]+one/3))
            T,B=affine_terminal_model(old,K,C,gamma,hull(old),ti)
            p,ux=affine_first_model(a)
            sep(p[2])
            centre.append(p[2]*(T[1]+B[0])-B[2]*(ux[1]+p[0]))
    assert len(centre)==10 and min(map(margin,centre))>Ball.unit//32

    slopes,cuts=[],[]
    for (j,k),poly,degree,count in zip(((0,1),(0,2),(1,2)),ratios,(5,8,7),(5,6,5)):
        assert poly.degree(poly.ring.gens[0])==degree
        for a in boxes(iv(poly),85,count):
            old=(one,a,2*a-one)
            K,C=u["ap"]["old_data"](a)
            gamma=sep(K[2]*(C[1]+one/3))
            Q=hull(old)
            q=[M([zero]*v+Q) for v in range(4)]
            Om=u["omega_polynomial"](q,lambda a,b:a*b,lambda a,b:a-b)
            oj=sep(peval(Om,old[j]))
            kj=sep(peval(K,old[j]))
            i=old[3-j-k]
            zeta=K[2]*oj-kj*Om[2]
            # If y were physical it cannot be either factored old root.
            slope=sep(gamma*oj-zeta*C[1])
            y=(gamma*oj*i+zeta*C[0])/slope
            z=2*(a+1)-y
            p,ux=affine_first_model(a)
            slopes.append(slope)
            cuts.append(y+peval(ux,z)+(z-y-2)*peval(p,y))
    assert len(slopes)==len(cuts)==16
    assert min(map(margin,slopes))>Ball.unit//(1<<14)
    assert min(map(margin,cuts))>Ball.unit//64
    print("Shared z-identity guard: 2+4+4 centre slopes >1/32; "
          "5+6+5 affine slopes >2^-14 and row cuts >1/64.")


def first_coordinate_guard(faces):
    def probe(a,ti):
        old=(one,a,2*a-one)
        K,C=u["ap"]["old_data"](a)
        gamma=sep(K[2]*(C[1]+one/3))
        Q=hull(old)
        q=[M([zero]*v+Q) for v in range(4)]
        Om=u["omega_polynomial"](q,lambda a,b:a*b,lambda a,b:a-b)
        S=mul(C,Om)
        f=sub([zero]+[v/(j+1) for j,v in enumerate(K)],K)
        p,ux=affine_first_model(a)
        Ur,B=affine_terminal_model(old,K,C,gamma,Q,ti)
        def at(y):
            px,bx=peval(p,y),peval(B,y)
            sy,fy=peval(S,y),peval(f,y)
            N=add(scale(K,sy),scale(Om,fy))
            DD=quo(sub(scale(f,sy),scale(S,fy)),[-y,one])
            LX,LR=[p[1]+p[2]*y,p[2]],[B[1]+B[2]*y,B[2]]
            HX=add([y],ux,scale([-y-2,one],px))
            TR=add(Ur,scale([-y-2,one],bx))
            EX=add(mul(LX,N),mul(HX,DD))
            CC=sub(mul(LX,TR),mul(LR,HX))
            assert len(EX)==4 and len(CC)==3
            return margin(result(EX,CC))
        return max(at(y) for y in (zero,one,-one,2*one,-2*one,3*one,old[ti]))

    A=[zero,one]
    out=[]
    for ti,T in enumerate(([one],A,[-one,2*one])):
        model=[add([c0],scale(T,c1),scale(mul(T,T),c2))
               for c0,c1,c2 in zip(u["R0"],u["R1"],u["R2"])]
        fs=[center_coefficients(ti)]+[iv(p,model) for p in faces]
        deg=((4,24,17),(6,28,19),(6,28,19))[ti]
        counts=((2,12,11),(4,16,13),(4,16,15))[ti]
        for F,d,n in zip(fs,deg,counts):
            assert len(F)==d+1
            for a in boxes(F,80,n):
                out.append(probe(a,ti))
    assert len(out)==93 and min(out)>Ball.unit//(1<<8)
    print("Shared first-clock finiteness: 93 centre or infinity-face boxes; formal z-resultants >2^-8.")


def small_fibre_identities():
    from sympy import Rational, cancel, expand, symbols, Poly
    y,z,t,k,k1,k2,c0,c1,q0,q1,m0,m1,m2,o0,o1,o2=symbols(
        "y z t k k1 k2 c0 c1 q0 q1 m0 m1 m2 o0 o1 o2")
    C=c0+c1*(y-t)
    K=k+k1*(y-t)+k2*(y-t)**2
    f=k2*(c1+Rational(1,3))*(y-t)*(q0+q1*(y-t)+(y-t)**2)-C*K
    O=o0+o1*y+o2*y*y
    OT=O.subs(y,t)
    phi=cancel((k*C*O+f*OT)/(y-t))
    d1=m1-t*m0;d2=m2-t*m1;D=d2-y*d1
    rho=cancel((-f/k-C)/(y-t))
    E=C*m0+rho*d1
    A=cancel(f*D*o2-k*O*E)
    ell=m0*o0+m1*o1+m2*o2
    G0=phi*(m2-y*m1)+f*t*ell
    G1=phi*(y*m0-m1)-f*ell
    assert cancel(G1+A)==0 and cancel(G0+t*G1-D*phi)==0
    assert Poly(phi,y).degree()==2 and Poly(A,y).degree()==3
    assert Poly(cancel(G0+(y+2)*G1),y).degree()==4
    p0,p1,p2,B0,B1,B2,u0,u1,r0,r1,fi,gi,hi,Ri=symbols(
        "p0 p1 p2 B0 B1 B2 u0 u1 r0 r1 fi gi hi Ri")
    p=p0+p1*y+p2*y*y
    B=B0+B1*y+B2*y*y
    Ai=B*(gi-y*fi)-Ri*p
    Bi=B*hi-Ri*(1-p)
    X0=(p1+2*(y+1)*p2)*Ai+(y+u0+(y+2)*u1)*Bi
    X1=p2*Ai+(u1+p)*Bi
    R0=(B1+2*(y+1)*B2)*Ai+(r0+(y+2)*r1)*Bi
    R1=B2*Ai+(r1+B)*Bi
    assert all(Poly(expand(F),y).degree()<=4 for F in (X0,X1))
    assert all(Poly(expand(p2*F-B2*G),y).degree()<=3
               for F,G in ((R0,X0),(R1,X1)))

    cc=p2*B0-B2*p0
    ss=p2*r1-B2*u1+cc
    difference=p2*(r0+r1*z+(z-y-2)*B)-B2*(y+u0+u1*z+(z-y-2)*p)
    assert cancel(difference.subs(B1,B2*p1/p2)-(ss*z+p2*r0-B2*u0-2*cc-(B2+cc)*y))==0

def close_singular(u, shared):
    Ball,one,zero,peval,sep,margin,hull,add,mul,scale,sub,cover,tighten,M,mu,RT=(
        u[k]for k in ("Ball","one","zero","peval","sep","margin","hull","add","mul",
                       "scale","sub","cover","tighten","M","mu","RT"))
    cuts=[]
    for ti,(F,n) in enumerate(zip(shared["primitive_pivot_polys"](),(7,6,5))):
        P=iv(F);sep(P[-1])
        boxes=cover(P,95)
        assert len(boxes)==n
        for ai in boxes:
            a=tighten(P,ai)
            assert a is not None
            for guard in (a-1,a-2,a-3,3*a-5,a**3-7*a*a+10*a-2,
                          a*a-4*a+2,4*a**3-24*a*a+39*a-17):
                sep(guard)
            old=(one,a,2*a-one)
            T=old[ti];Q_T=hull(old[:ti]+old[ti+1:])
            K,C,gamma,Q,model,_=shared["linked_data"](u,old)
            Delta=lambda g:M(mul([-T,one],mu(g)))
            d0,d1,d2=Delta(Q_T),sep(Delta(Q)),Delta([zero]+Q)
            y=d2/d1
            for i in old:sep(y-i)
            Cy=sep(peval(C,y));k=sep(peval(K,T))
            lam=gamma*peval(Q_T,y)-Cy*(K[1]+K[2]*(y+T))
            assert (Cy*d0-lam*d1/k).contains0()
            f=mu(K);ff=mu(f);g=mu([zero]+K)
            Ux,Bx=model([zero,zero]+[c/(j+2)for j,c in enumerate(K)])
            p=add([zero,one],Bx)
            R=RT(T);UR,BR=model(R)
            B=peval(BR,y);p_y=peval(p,y)
            y2=y+2
            X0,X1=p[1]+2*(y+1)*p[2],p[2]
            X2,X3=y+peval(Ux,y2),Ux[1]+p_y
            R0,R1=BR[1]+2*(y+1)*BR[2],BR[2]
            R2,R3=peval(UR,y2),UR[1]+B
            for k0,i in enumerate(old):
                if ti==k0:continue
                Ri=peval(R,i)
                A_i=B*(peval(g,i)-y*peval(f,i))-Ri*p_y
                B_i=B*peval(ff,i)-Ri*(one-p_y)
                x0,x1=A_i*X0+B_i*X2,A_i*X1+B_i*X3
                r0,r1=A_i*R0+B_i*R2,A_i*R1+B_i*R3
                det=x0*r1-x1*r0
                cuts.append(margin(det))
                if not margin(det):print("unresolved",ti,k0,a,y,det,flush=True)
    assert len(cuts)==36 and min(cuts)>1024*Ball.unit
    print("Affine linked zero mask / non-old penultimate: D*=0 has 7+6+5 old boxes and 36 actual old-third cuts >2^10.")

def center_fibres(u,linked_data):
    Ball,one,zero,peval,sep,margin,hull,add,mul,scale,sub,quo,cover,tighten,M,mu,RT,R0,R1,R2=(
        u[k]for k in ("Ball","one","zero","peval","sep","margin","hull","add","mul",
                       "scale","sub","quo","cover","tighten","M","mu","RT","R0","R1","R2"))
    X=[zero,one]
    tests=[];seen=[];denominators=[]
    for ti,(count,degree) in enumerate(((2,4),(4,6),(4,6))):
        pTheta=center_coefficients(ti)
        assert len(pTheta)==degree+1
        aa=boxes(pTheta,90,count)
        seen.append(0)
        for a in aa:
            for guard in (a-1,a-2,a-3,3*a-5,a**3-7*a*a+10*a-2,
                          a*a-4*a+2,4*a**3-24*a*a+39*a-17):
                sep(guard)
            old=(one,a,2*a-one);T=old[ti]
            K,C,ga,Q,model,_=linked_data(u,old)
            QT=hull(old[:ti]+old[ti+1:]); k=sep(peval(K,T))
            q=[M([zero]*j+Q)for j in range(4)]
            O=u["omega_polynomial"](q,lambda x,y:x*y,lambda x,y:x-y)
            Delta=lambda p0:M(mul([-T,one],mu(p0)))
            m0,m1,m2=[Delta([zero]*j+QT)for j in range(3)]
            ell=Delta(mul(QT,O));D=[m2-T*m1,T*m0-m1]
            f=mu(K)
            SO=mul(C,O)
            Phi=quo(add(scale(SO,k),scale(f,peval(O,T))),[-T,one])
            A=sub(scale(f,ell),mul(Phi,[-m1,m0]))
            Ux,Bx=model([zero,zero]+[c/(j+2)for j,c in enumerate(K)])
            p=add(X,Bx)
            R=RT(T);Ur,Br=model(R)
            assert (Br[1]+2*(a+1)*Br[2]).contains0()
            c=p[2]*Br[0]-Br[2]*p[0]
            den=sep(p[2]*Ur[1]-Br[2]*Ux[1]+c)
            denominators.append(margin(den))
            z0=(-p[2]*Ur[0]+Br[2]*Ux[0]+2*c)/den
            z1=(Br[2]+c)/den
            PF=sub(mul([z0-T,z1],A),mul(D,Phi))
            sep(PF[-1])
            for y0 in cover(PF,90):
                y=tighten(PF,y0)or y0;seen[-1]+=1
                z=z0+z1*y
                sy=peval(SO,y);fy=peval(f,y)
                n=sy*peval(K,z)+fy*peval(O,z)
                d=peval(quo(sub(scale(f,sy),scale(SO,fy)),[-y,one]),z)
                lX=p[1]+(y+z)*p[2];hX=y+peval(Ux,z)+(z-y-2)*peval(p,y)
                E=lX*n+hX*d
                tests.append(margin(E))
    assert len(denominators)==10 and min(denominators)>Ball.unit//32
    assert seen==[6,14,12] and len(tests)==32 and min(tests)>Ball.unit//65536
    print("Affine linked zero mask / non-old penultimate: Theta=0 has 2+4+4 old boxes and 32 actual X cardinal cuts >2^-16.")

def prefix_rank_polys(affine):
    from sympy import QQ
    from sympy.polys.rings import ring
    A,a,*co=ring("a,m0,m1,m2,m3,m4,m5,m6,r0,r1,r2,r3,r4",QQ)
    P,X,G,D,S2,e,H,Gb,b,Q,Kn,Cn,J,M,p=affine(A,a,co[:7])
    old=(A.one,a,b)
    f=J(Kn)-Kn; g=J(X*Kn)-X*Kn; h=J(f)-f
    cs=3*S2*D
    R=sum(G(r)*X**j for j,r in enumerate(co[7:]))
    U,t=ring("a",QQ)
    def strip(F):
        rows={}
        for (k,*m),c in F.items():rows.setdefault(tuple(m),{})[(k,)]=c
        rows={m:U.from_dict(c)for m,c in rows.items()}
        orders=[]
        for divisor in (t-1,t-2,t-3,3*t-5,t**3-7*t*t+10*t-2,
                        t*t-4*t+2,4*t**3-24*t*t+39*t-17):
            assert divisor and divisor.degree(t)>0
            n=0
            while True:
                scaled={m:p.div(divisor)for m,p in rows.items()}
                if any(r for q,r in scaled.values()):break
                rows={m:q for m,(q,r)in scaled.items()}
                n+=1
            orders.append(n)
        return A.from_dict({(k,)+m:c for m,p in rows.items()for (k,),c in p.items()}),orders
    for ti,T in enumerate(old):
        Delta=lambda p:M((X-G(T))*(J(p)-p))
        for ii,i in enumerate(old):
            if ti==ii:continue
            jj=3-ti-ii;j=old[jj]
            ci=Cn.evaluate(X,i)
            Ag=G(ci)*g+G(cs*i)*h
            Bg=G(ci)*f+G(cs)*h
            L=lambda p:R.evaluate(X,j)*p.evaluate(X,i)-R.evaluate(X,i)*p.evaluate(X,j)
            E=Delta(Ag)*L(Bg)-Delta(Bg)*L(Ag)
            F=E.exquo(ci)
            check=ci*(Delta(g)*L(f)-Delta(f)*L(g))+cs*(Delta(g)*L(h)-Delta(h)*L(g)+i*(Delta(h)*L(f)-Delta(f)*L(h)))
            assert F==check and F
            F,o=strip(F)
            caps=(F.degree(a),max(ex[0]+(2 if ti else 0)*sum(ex[8:13])for ex in F))
            expected={
                (0,1):((4,2,1,0,0,0,0),(12,12)), (0,2):((4,2,1,0,1,0,0),(9,9)),
                (1,0):((4,2,1,0,0,1,0),(7,9)), (1,2):((4,2,1,0,1,0,0),(7,9)),
                (2,0):((4,2,1,0,0,1,0),(7,9)), (2,1):((4,2,1,0,0,0,0),(10,12)),
            }[(ti,ii)]
            assert (tuple(o),caps)==expected
            yield ti,ii,jj,F


def close_prefix_rank(u, linked_data, formal):
    Ball,one,zero,peval,sep,margin,add,mul,scale,sub,cover,tighten,M,mu,RT=(
        u[k]for k in ("Ball","one","zero","peval","sep","margin","add","mul",
                       "scale","sub","cover","tighten","M","mu","RT"))
    R0,R1,R2=(u[k]for k in ("R0","R1","R2"))
    allcuts=[];counts=[];bad=[];slopes=[]
    for ti,ii,jj,F in prefix_rank_polys(formal["affine"]):
        T=([one],[zero,one],[-one,2*one])[ti]
        U=mul(T,T)
        cols=[add([r0],scale(T,r1),scale(U,r2))for r0,r1,r2 in zip(R0,R1,R2)]
        P=iv(F,cols);sep(P[-1])
        assert len(P)-1=={(0,1):12,(0,2):9,(1,0):9,(1,2):9,(2,0):9,(2,1):12}[(ti,ii)]
        boxes=cover(P,95);counts.append(len(boxes))
        for a0 in boxes:
            a=tighten(P,a0)or a0
            if any(x.contains0() for x in (a-1,a-2,a-3,3*a-5,a**3-7*a*a+10*a-2,
                    a*a-4*a+2,4*a**3-24*a*a+39*a-17)):
                bad.append(("old",ti,ii,a))
                continue
            old=(one,a,2*a-one);T,i,j=(old[k]for k in (ti,ii,jj))
            K,C,_,Q,model,_=linked_data(u,old)
            f=mu(K);g=mu([zero]+K);h=mu(f)
            c=peval(C,i)
            # Algebraic rows: no division by the potentially small old C_i.
            Ag=add(scale(g,c),scale(h,i));Bg=add(scale(f,c),h)
            Delta=lambda f0:M(mul([-T,one],mu(f0)))
            R=RT(T);Ri,Rj=peval(R,i),peval(R,j)
            L=lambda f0:Rj*peval(f0,i)-Ri*peval(f0,j)
            d0,d1,l0,l1=Delta(Ag),Delta(Bg),L(Ag),L(Bg)
            dm,lm=margin(d1),margin(l1)
            if not dm and not lm:
                bad.append(("both affine slopes",ti,ii,a,d0,d1,l0,l1))
                continue
            slopes.append(max(dm,lm))
            y=d0/d1 if dm>=lm else l0/l1
            Ux,Bx=model([zero,zero]+[v/(n+2)for n,v in enumerate(K)])
            p_y=peval(add([zero,one],Bx),y)
            _,Br=model(R);B=peval(Br,y)
            A_i=B*(peval(g,i)-y*peval(f,i))-Ri*p_y
            B_i=B*peval(h,i)-Ri*(one-p_y)
            cut=c*A_i+(i-y)*B_i
            if not margin(cut):
                bad.append(("paid",ti,ii,a,y,cut,[int((y-q0).contains0())for q0 in old],int(c.contains0())))
            else:allcuts.append(margin(cut))
    assert not bad,bad
    assert counts==[8,5,5,5,7,8] and len(slopes)==38 and min(slopes)>0
    assert len(allcuts)==38 and min(allcuts)>Ball.unit//512
    print("Affine linked zero mask / non-old penultimate: all six first-three rank drops cut,",
          counts,"old boxes, 38 actual old-third cuts >2^-9.")


def slope_zero_polys(formal):
    from math import factorial
    from sympy import QQ
    from sympy.polys.rings import ring
    A,a,*rs=ring("a,r0,r1,r2,r3,r4",QQ)
    P,X,G,D,S2,e,H,_,b,Q,Kn,Cn,J,_,px=formal["affine"](A,a,[A.zero]*7)
    old=(A.one,a,b)
    h=3*a-5
    mu=lambda p:J(p)-p
    f=mu(Kn);g=mu(X*Kn);f2=mu(f)
    def norm(R):
        I=G(S2*e*R.evaluate(X,old[0]))*Q.exquo(X-1)
        I+=G(2*e*R.evaluate(X,a))*Q.exquo(X-G(a))
        I-=G(D*R.evaluate(X,b))*Q.exquo(X-G(b))
        U=(Kn*I-2*G(D*(a-1)**2*S2*e)*R).exquo(Q)
        return ((Cn*U-2*G(H)*I).exquo(G(D*S2*(a-1)**2)),3*U.exquo(G((a-1)**2)))
    Bx,Ux=norm(J(X*Kn))
    assert Bx==G(H)*(px-4*G(e)*X)
    ux=(Ux.exquo(G(H)))
    R=sum(G(c)*X**j for j,c in enumerate(rs))
    B,U=norm(R)
    B2=B[2,]
    VR=(B[1,]+2*(a+1)*B2).exquo(2*e)
    ell=sum(factorial(j)*r for j,r in enumerate(rs))
    N=h*VR;Y=(4-a)*N-H*ell
    assert h==px[2,]
    assert ((G(h)*(G(U[1,])+B)-G(B2)*(G(ux[1,])+px)).exquo(G(2*e))
            ==G(N)*(X+G(a-4))+G(H*ell))
    T0=(G(h)*(U+2*G(U[1,]))-G(B2)*(ux+2*G(ux[1,])+4*G(e)*X)).exquo(G(2*e))
    for ii,i in enumerate(old):
        Ri=R.evaluate(X,i)
        Ai=B*(G(g.evaluate(X,i))-G(f.evaluate(X,i))*X)-G(H*Ri)*px
        Bi=G(f2.evaluate(X,i))*B-G(H*Ri)*(4*G(e)-px)
        if ii==2:
            Ai=Ai.exquo(G(e));Bi=Bi.exquo(G(e))
        intercept=G(N)*Ai+T0*Bi
        assert intercept.degree()<=3
        F=sum(c*Y**j*N**(3-j)for (j,),c in intercept.items())
        F,orders=formal["saturate"](F)
        assert orders==[6,4,2,0,0,0,0,0]
        assert F.degree(a)==(21,25,22)[ii]
        assert max(ex[0]+2*sum(ex[1:])for ex in F)==(31,35,32)[ii]
        yield ii,F


def close_lowered_slope(u,linked_data,formal):
    Ball,one,zero,peval,sep,margin,hull,add,mul,scale,quo,cover,tighten,M,mu,RT=(
        u[k]for k in ("Ball","one","zero","peval","sep","margin","hull","add","mul",
                       "scale","quo","cover","tighten","M","mu","RT"))
    X=[zero,one]
    polys=dict(slope_zero_polys(formal))
    degrees,counts,cuts=[],[],[]
    for ti in range(3):
        enc=(formal["terminal_polynomial_enclosure"](u,terminal_b=ti==2) if ti else
             formal["enclose_coefficients"](one,zero,RT(one)))
        for ii in range(3):
            if ti==ii:continue
            P=enc(polys[ii])
            sep(P[-1]);degrees.append(len(P)-1)
            boxes=cover(P,95);counts.append(len(boxes))
            for a0 in boxes:
                a=tighten(P,a0)or a0
                for h in formal["old_guards"](a)[:7]:sep(h)
                old=(one,a,2*a-one);T=old[ti];i=old[ii]
                K,C,_,Q,model,_=linked_data(u,old)
                QT=hull(old[:ti]+old[ti+1:]);k=sep(peval(K,T))
                f=mu(K);g=mu([zero]+K);h=mu(f)
                Ux,Bx=model([zero,zero]+[v/(j+2)for j,v in enumerate(K)])
                p=add(X,Bx);R=RT(T);Ur,Br=model(R)
                B2,p2=Br[2],p[2]
                c0=p2*(Ur[1]+Br[0])-B2*(Ux[1]+p[0])
                c1=sep(p2*Br[1]-B2*p[1])
                y=-c0/c1
                # Actual X/endpoint affine determinant. No z lift.
                beta=peval(Br,y);py=peval(p,y);Ri=peval(R,i)
                Ai=beta*(peval(g,i)-y*peval(f,i))-Ri*py
                Bi=beta*peval(h,i)-Ri*(one-py)
                x0=(p[1]+2*(y+1)*p2)*Ai+(y+peval(Ux,y+2))*Bi
                x1=p2*Ai+(Ux[1]+py)*Bi
                q=[M([zero]*j+Q)for j in range(4)]
                O=u["omega_polynomial"](q,lambda x,z:x*z,lambda x,z:x-z)
                Phi=peval(quo(add(scale(mul(C,O),k),scale(f,peval(O,T))),[-T,one]),y)
                Delta=lambda v:M(mul([-T,one],mu(v)))
                m0,m1,m2=[Delta([zero]*j+QT)for j in range(3)]
                A=peval(f,y)*Delta(mul(QT,O))-Phi*(y*m0-m1)
                Ds=m2-T*m1-y*(m1-T*m0)
                cuts.append(margin(x0*A-x1*((y+2-T)*A-Ds*Phi)))
    assert degrees==[25,22,31,32,31,35] and counts==[13,12,15,14,13,17]
    assert len(cuts)==84 and min(cuts)>Ball.unit//(1<<29)
    print("Affine linked zero mask / non-old penultimate: lowered slope nonzero,",
          counts,"old boxes, all 84 X/endpoint determinants >2^-29.")


def close_terminal_model_zero_third(u,linked_data,formal):
    Ball,one,zero,peval,sep,margin,hull,add,mul,scale,sub,quo,cover,tighten,M,mu,RT=(
        u[k]for k in ("Ball","one","zero","peval","sep","margin","hull","add","mul",
                       "scale","sub","quo","cover","tighten","M","mu","RT"))
    R0,R1,R2=(u[k]for k in ("R0","R1","R2"))
    OCs=([one],[zero,one],[-one,2*one])
    X=[zero,one]
    degrees,counts,lifts,cuts=[],[],[],[]
    for ti in range(3):
        Tvar=OCs[ti];Tvar2=mul(Tvar,Tvar)
        Rvar=[add([r0],scale(Tvar,r1),scale(Tvar2,r2))for r0,r1,r2 in zip(R0,R1,R2)]
        for ii in range(3):
            if ti==ii:continue
            P=Rvar[-1]
            for row in Rvar[-2::-1]:P=add(mul(P,OCs[ii]),row)
            sep(P[-1]);degrees.append(len(P)-1)
            boxes=cover(P,105);counts.append(len(boxes));lifts.append(0)
            for a0 in boxes:
                a=tighten(P,a0)or a0
                for v in formal["old_guards"](a)[:7]:sep(v)
                old=(one,a,2*a-one);T=old[ti];i=old[ii]
                K,C,_,Q,model,_=linked_data(u,old)
                QT=hull(old[:ti]+old[ti+1:]);k=sep(peval(K,T))
                f=mu(K);g=mu([zero]+K);h=mu(f)
                yi=[peval(g,i),-peval(f,i)];hi=sep(peval(h,i))
                Ux,Bx=model([zero,zero]+[v/(j+2)for j,v in enumerate(K)])
                p=add(X,Bx);R=RT(T);Ur,Br=model(R)
                assert peval(R,i).contains0()
                B2,p2=Br[2],p[2]
                l0=[p[1]+2*p2,2*p2]
                t0=[Ux[0]+2*Ux[1],one+Ux[1]]
                x0=add(mul(l0,yi),scale(t0,hi))
                x1=add(scale(yi,p2),scale(add([Ux[1]],p),hi))
                c0=p2*(Ur[0]+2*Ur[1])-B2*(Ux[0]+2*Ux[1])
                c1=p2*Ur[1]-B2*(one+Ux[1])
                s0=p2*(Ur[1]+Br[0])-B2*(Ux[1]+p[0])
                s1=p2*Br[1]-B2*p[1]
                j0=add(scale(yi,s1),scale([c0,c1],hi))
                j1=scale([s0,s1],hi)
                L=sub(mul(j0,x1),mul(j1,x0))
                assert len(L)<=4
                qs=[M([zero]*l+Q)for l in range(4)]
                O=u["omega_polynomial"](qs,lambda x,z:x*z,lambda x,z:x-z)
                Phi=quo(add(scale(mul(C,O),k),scale(f,peval(O,T))),[-T,one])
                Delta=lambda v:M(mul([-T,one],mu(v)))
                m0,m1,m2=[Delta([zero]*l+QT)for l in range(3)]
                A=sub(scale(f,Delta(mul(QT,O))),mul(Phi,[-m1,m0]))
                Ds=[m2-T*m1,T*m0-m1]
                e0=sub(mul([2*one-T,one],A),mul(Ds,Phi))
                E=sub(mul(A,j0),mul(e0,j1))
                assert len(E)<=6
                sep(L[-1])
                for y0 in cover(L,105):
                    y=tighten(L,y0)or y0;lifts[-1]+=1
                    cuts.append(margin(peval(E,y)))
    assert degrees==counts==[4,4,2,6,2,6] and lifts==[8,10,2,14,6,14]
    assert len(cuts)==54 and min(cuts)>Ball.unit//(1<<34)
    print("Affine linked zero mask / non-old penultimate: actual R_T(i) nonzero,",
          counts,"old boxes,",lifts,"first-clock lifts, all 54 endpoint cuts >2^-34.")


def nonold_penultimate_terminal_b_algebra(formal):
    from sympy import QQ
    from sympy.polys.rings import ring
    A,a,m0,m1,m2,o0,o1,o2=ring("a,m0,m1,m2,o0,o1,o2",QQ)
    P,X,G,D,S2,e,H,Gb,b,Q,Kn,Cn,J,_,p=formal["affine"](A,a,[A.zero]*7)
    cs=3*D*S2
    assert Kn.evaluate(X,b)==-S2*e
    q=Cn[1,];kn2=Kn[2,]
    QT=Q.exquo(X-G(b))
    # The exact D-pole identity cancels only after the first-clock graph.
    for v in (Cn-G(q)*(X-G(b)),Kn-G(kn2)*QT):
        v.exquo(G(D))
    (2*H-q*kn2).exquo(D)
    # The S2 pole cancels directly; the centre 1 is a root of Q_T.
    G(Kn.evaluate(X,b)).exquo(G(S2))
    for v in (Cn-G(q)*(X-1),Kn-G(kn2)*(X-G(a))*(X-G(b))):
        v.exquo(G(S2))
    (2*H-q*kn2).exquo(S2)
    d1=m1-b*m0;Ds=G(m2-b*m1)-G(d1)*X
    f=J(Kn)-Kn
    O=G(o0)+G(o1)*X+G(o2)*X*X
    phi=(G(-e)*Cn*O+G(3*D*O.evaluate(X,b))*f).exquo(X-G(b))
    L=G(3*D*(o0*m0+o1*m1+o2*m2))*f
    A0=L-phi*(G(m0)*X-G(m1))
    Z=G(b)*L+phi*(G(m2)-G(m1)*X)
    assert Z==G(b)*A0+Ds*phi
    Bstar=G(Kn[0,]*m0+Kn[1,]*m1+Kn[2,]*m2)*Cn-2*G(H*d1)*QT
    Wh=2*G(H)*Ds*QT*A0+(Z-X*A0)*Bstar
    Dh=2*G(H)*Ds*(Cn*((G(QT[1,])+X)*A0+Z)-G(q)*QT*A0)-(G(Cn[0,])*A0+G(q)*Z)*Bstar
    Dscaled=Dh.exquo(G(D*S2))
    def deg(f):
        return f.degree(),max(v[0]+2*sum(v[1:4])+4*sum(v[4:])for c in f.values()for v in c)
    assert [deg(v)for v in (phi,A0,Z,Wh,Dh,Dscaled)]==[(2,11),(3,13),(3,13),(5,23),(4,28),(4,23)]

    h=3*a-5
    R2=(f-G(f.evaluate(X,b))).exquo(X-G(b))
    f.evaluate(X,b).exquo(e)
    (G(kn2)*p-3*G(h)*R2).exquo(G(e))
    ell=(Kn-G(Kn.evaluate(X,b))).exquo(X-G(b))
    ux=G(p[0,])-6*G((a-1)*(2*a*a-10*a+11))*X
    (G(kn2)*ux+3*G(h)*ell).exquo(G(e))
    assert e.gcd(e.diff(a)*H*D*S2*h*kn2)==A.one
    assert e.gcd(R2[1,]**2-4*R2[0,]*R2[2,])==A.one
    for v in (phi,A0,Z,Wh,Dscaled):
        for c in v.prem(R2).values():c.exquo(e)
    print("E_b pole has two simple finite P centres; p_n and both endpoint multipliers vanish there.",flush=True)


def nonold_penultimate_role_algebra(formal,side,third_one=False,third_a=False,terminal_b=False):
    from sympy import QQ, GF, Matrix, Rational
    from sympy.polys.rings import ring
    A,a,*r=ring("a,r0,r1,r2,r3,r4",QQ)
    P,X,G,D,S2,e,H,Gb,b,Q,Kn,Cn,J,_,p=formal["affine"](A,a,[A.zero]*7)
    cs=3*S2*D;q=Cn[1,];m=-Cn[0,];h=3*a-5
    u0=p[0,];u1=-6*(a-1)*(2*a*a-10*a+11)
    Py=p[0,]*q*q+p[1,]*m*q+h*m*m
    assert H.gcd(q*cs*e*h)==A.one and H.gcd(Gb)==A.one
    ((q-cs)*Py+4*e*cs*q*q).exquo(H)
    (-cs*q*(p[1,]*q+h*m)+4*e*m*q*q+u0*q**3-(m+2*q)*Py).exquo(H)
    (-cs*h*q+u1*q*q+Py).exquo(H)
    if terminal_b:nonold_penultimate_terminal_b_algebra(formal)
    R=sum(G(v)*X**j for j,v in enumerate(r))
    I=G(S2*e*R.evaluate(X,A.one))*Q.exquo(X-1)+G(2*e*R.evaluate(X,a))*Q.exquo(X-G(a))-G(D*R.evaluate(X,b))*Q.exquo(X-G(b))
    U=(Kn*I-2*G(D*(a-1)**2*S2*e)*R).exquo(Q)
    U=3*U.exquo(G((a-1)**2))
    B=(Cn*U-6*G(H)*I.exquo(G((a-1)**2))).exquo(G(cs))
    assert max(c.degree(a)for v in (B,U)for c in v.values())==6
    Cn.evaluate(X,b).exquo(Gb)
    F=J(Kn)-Kn;g=J(X*Kn)-X*Kn;f2=J(F)-F
    assert G(cs)*F+Cn*Kn==2*G(H)*Q
    if terminal_b:
        r2=(F-G(F.evaluate(X,b))).exquo(X-G(b))
        for c in B.prem(r2).values():c.exquo(e)
    assert D.gcd(h)==A.one
    for f in (Cn-G(Cn[1,])*(X-1),Kn-G(Kn[2,])*(X-G(a))*(X-G(b))):
        f.exquo(G(S2))
    if third_a:
        assert not side and not third_one
        i=a;Ra=R.evaluate(X,a)
        hi=f2.evaluate(X,a);alpha=G(g.evaluate(X,a))-G(F.evaluate(X,a))*X
        A_b=B*alpha-G(H*Ra)*p
        B_b=G(hi)*B-G(H*Ra)*(4*G(e)-p)
        Ga=a**5-14*a**4+60*a**3-90*a*a+45*a-6
        assert Cn.evaluate(X,a)==-(a-2)*Ga
        assert not A_b.evaluate(X,i).rem(Ga) and not B_b.evaluate(X,i).rem(Ga)
        Li=(4*G(e)-p)*alpha-G(hi)*p
        for v in (Li,B_b):
            d=v.degree()
            sum(c*m**j*q**(d-j) for (j,),c in v.items()).exquo((a-2)**3)
        assert tuple(hi.evaluate(a,j)for j in (1,2,3))==(A(5)/6,A(4)/3,A(4))
        assert Ga.gcd(H*D*S2*e*h)==A.one and Ga.gcd(Ga.diff(a))==A.one
    elif third_one:
        assert side or terminal_b
        i=A.one;Rb=R.evaluate(X,i)
        hi=f2.evaluate(X,i);alpha=G(g.evaluate(X,i))-G(F.evaluate(X,i))*X
        A_b=B*alpha-G(H*Rb)*p
        B_b=G(hi)*B-G(H*Rb)*(4*G(e)-p)
        G1=4*a*a-7*a+1
        Cn.evaluate(X,i).exquo((a-3)*S2*G1)
        assert not A_b.evaluate(X,i).rem(G1) and not B_b.evaluate(X,i).rem(G1)
        centre=1-2*(a-3)/3
        Li=(4*G(e)-p)*alpha-G(hi)*p
        for v in (Cn,Li,B_b):
            v.evaluate(X,centre).exquo((a-3)**2)
        assert hi.evaluate(a,3)==A(4)
        assert G1.gcd(H*D*S2*e*h)==A.one and G1.gcd(G1.diff(a))==A.one
    else:
        Rb=R.evaluate(X,b)
        A_b=(B*(G(g.evaluate(X,b))-G(F.evaluate(X,b))*X)-G(H*Rb)*p).exquo(G(e))
        B_b=(G(f2.evaluate(X,b))*B-G(H*Rb)*(4*G(e)-p)).exquo(G(e))
        assert not A_b.evaluate(X,b).rem(Gb) and not B_b.evaluate(X,b).rem(Gb)
        assert Gb.gcd(H*D*S2*e*h)==A.one and Gb.gcd(Gb.diff(a))==A.one
    assert [f.degree()for f in (A_b,B_b)]==[3,2]
    assert max(c.degree(a)for v in (A_b,B_b)for c in v.values())==(13 if third_a else 9 if third_one else 10)

    # Nonidentity witness for the old pole units, not a real head sample.
    mo=(3,5,7,11,19,29,43)
    mat=Matrix([[mo[i+j]for j in range(5)]for i in range(3)]+[
               [Rational(mo[i+j+1],j+1)for j in range(5)]for i in range(2)])
    inv=mat.inv()
    rr=(inv*Matrix([1,0,0,1,0]),inv*Matrix([0,1,0,0,1]),inv*Matrix([0,0,1,0,0])) if side or terminal_b else (inv*Matrix([1,1,1,1,1]),)
    prime=1000033
    K,y,t=ring("y,a",GF(prime))
    def resval(c):
        n,d=c.as_numer_denom()
        return int(n)*pow(int(d),-1,prime)
    rc=[sum(K.domain(resval(v[i]))*(2*t-1 if terminal_b else t)**j for j,v in enumerate(rr))for i in range(5)]
    def to_mod(f):
        out=K.zero
        for (j,),p0 in f.items():
            for (k,*es),c in p0.items():
                u=K.from_dict({(j,k):K.domain(int(c.numerator)*pow(int(c.denominator),-1,prime))})
                for v,w in zip(rc,es):
                    if w:u*=v**w
                out+=u
        return out
    # Weighted H gain uses the U^2 coefficient of W, not a tail root.
    dB=to_mod(G(B[1,]+2*(a+1)*B[2,]))
    units=tuple(int(dB.evaluate(t,K.domain(j))[0,]) for j in (1,2,3))
    if terminal_b:
        assert units==(502257,720102,231734)
    else:
        assert units==((502257,260066,29958) if side else (502257,79928,370260))
    Ab,Bb=map(to_mod,(A_b,B_b))
    assert Ab.degree(0)==3 and Bb.degree(0)==2
    assert Ab.resultant(Bb).degree()==((75 if terminal_b else 65) if third_a else 55 if third_one else 60 if side else 50)
    label="a" if third_a else "1" if third_one else "b"
    print(f"Non-old penultimate/third {label}: weighted H identities and padded receipt norm degree checked.")


def nonold_penultimate_role_rows(a,u,frame,side,third_one=False,third_a=False,terminal_b=False):
    one,zero,peval,sep,hull,add,mul,scale,sub,quo,M,mu,RT=(
      u[k]for k in ("one","zero","peval","sep","hull","add","mul","scale","sub","quo","M","mu","RT"))
    old=frame["old_polys"](a,u)
    b,D,S2,e,H,Gb,h,x1,xa,xb,_,Q,_,Kn,cs,Cn=old
    T=b if terminal_b else a if side else one
    QT=mul(x1 if side or terminal_b else xa,xa if terminal_b else xb)
    R=RT(T)
    Br0,Ur0,Fs=frame["old_model"](a,u,R,old)
    Br=scale(Br0,one/sep(D*S2*(a-1)**2))
    Ur=scale(Ur0,3*one/sep((a-1)**2))
    p0=2*(a-2)*(a-1)*(2*a-3)
    px=[p0,-2*(a+1)*h,h]
    ux=[p0,-6*(a-1)*(2*a*a-10*a+11)]
    f=mu(Kn);g=mu([zero]+Kn);ff=mu(f)
    if third_a:
        rb=peval(R,a)
        Ai=sub(mul(Br,[peval(g,a),-peval(f,a)]),scale(px,H*rb))
        Bi=sub(scale(Br,peval(ff,a)),scale(sub([4*e],px),H*rb))
    elif third_one:
        rb=peval(R,one)
        Ai=sub(mul(Br,[peval(g,one),-peval(f,one)]),scale(px,H*rb))
        Bi=sub(scale(Br,peval(ff,one)),scale(sub([4*e],px),H*rb))
    else:
        rb=peval(R,b)
        Ai=scale(sub(mul(Br,[peval(g,b),-peval(f,b)]),scale(px,H*rb)),one/sep(e))
        Bi=scale(sub(scale(Br,peval(ff,b)),scale(sub([4*e],px),H*rb)),one/sep(e))
    n=(h*Br[1]-Br[2]*px[1])/sep(2*e)
    j0c=scale(sub(scale(add(Ur,[2*Ur[1]]),h),
                scale(add(ux,[2*ux[1],4*e]),Br[2])),one/sep(2*e))
    j1c=scale(sub(scale(add([Ur[1]],Br),h),scale(add([ux[1]],px),Br[2])),one/sep(2*e))
    assert j1c[2].contains0()
    j1c=j1c[:2]
    j0=add(scale(Ai,n),mul(j0c,Bi));j1=mul(j1c,Bi)
    x0=add(mul([px[1]+2*h,2*h],Ai),mul([ux[0]+2*ux[1],4*e+ux[1]],Bi))
    x1=add(scale(Ai,h),mul(add([ux[1]],px),Bi))
    W=scale(sub(mul(j0,x1),mul(j1,x0)),one/sep(h))
    def fit(p,n):
        assert all(v.contains0()for v in p[n+1:]),(a,p,n)
        return p[:n+1]+[zero]*max(0,n-len(p)+1)
    W=fit(W,7)
    qs=[M([zero]*i+Q)for i in range(4)]
    O=u["omega_polynomial"](qs,lambda x,y:x*y,lambda x,y:x-y)
    # k_n(T),c_s have common factors D, D*S2, S2 at T=1,a,b.
    k_t,c_t=(-e,3*D) if terminal_b else (-one,3*one) if side else (one,3*S2)
    phi=quo(add(scale(mul(Cn,O),k_t),scale(f,c_t*peval(O,T))),[-T,one])
    delta=lambda v:M(mul([-T,one],mu(v)))
    mm0,mm1,mm2=[delta([zero]*j+QT)for j in range(3)]
    d1=mm1-T*mm0;Ds=[mm2-T*mm1,-d1]
    L=scale(f,c_t*delta(mul(QT,O)))
    A=fit(sub(L,mul(phi,[-mm1,mm0])),3)
    Z=fit(add(scale(L,T),mul(phi,[mm2,-mm1])),3)
    assert all(v.contains0()for v in sub(Z,add(scale(A,T),mul(Ds,phi))))
    ep0=sub(mul([2*one,one],A),Z)
    Jp=fit(sub(mul(j0,A),mul(j1,ep0)),7)
    # D_* C_n K_{n,2}+E_n; this identity avoids the moving rho quotient.
    Bstar=sub(scale(Cn,delta(mul(Kn,QT))),scale(QT,2*H*d1))
    hyaz=add(scale(A,Cn[0]),scale(Z,Cn[1]))
    Wh=fit(add(scale(mul(mul(Ds,QT),A),2*H),mul(sub(Z,[zero]+A),Bstar)),5)
    Dh=fit(sub(scale(mul(Ds,sub(
                 mul(Cn,add(mul([QT[1],one],A),Z)),scale(mul(QT,A),Cn[1]))),2*H),
                 mul(hyaz,Bstar)),4)
    PE=fit(sub(mul(Ai,scale(Dh,one/sep(D*S2))),scale(mul(Bi,Wh),3)),7)
    Px=fit(sub(mul(x0,A),mul(x1,ep0)),8)
    return W,PE,Jp,Px,Ai,Bi,H

def nonold_penultimate_role_res(f,g,u,pr,frame):
    v=frame["resultant"](f,g,u)
    if v is not None:return v
    one,zero=u["one"],u["zero"]
    n,m=len(f)-1,len(g)-1
    mat=[[zero]*j+P[::-1]+[zero]*(k-j-1)for P,k in ((f,m),(g,n))for j in range(k)]
    return pr["numeric_det"](mat)

def close_nonold_penultimate_role(side,third_one=False,third_a=False,terminal_b=False):
    from time import monotonic
    formal=run_path(str(base/"sdirk16-affine-linked-terminal-one-third-replay.py"))
    nonold_penultimate_role_algebra(formal,side,third_one,third_a,terminal_b)
    frame=run_path(str(base/"sdirk16-affine-linked-terminal-one-old-a-exclusion.py"))
    u,_,Ball,pr=frame["setup"](4608)
    one,zero,peval,sep=(u[k]for k in ("one","zero","peval","sep"))
    t0=monotonic()
    label="b" if terminal_b else "a" if side else "1"
    if terminal_b:
        assert not side and third_a!=third_one
        deg,norm_deg,rcap,caps,count=((274,57,6,(38,38,36,31),102) if third_a
                                     else (242,37,2,(30,34,32,27),94))
    elif third_a:
        assert not side and not third_one
        deg,norm_deg,rcap,caps,count=236,47,4,(32,34,30,27),92
    elif third_one:
        assert side
        deg,norm_deg,rcap,caps,count=233,37,2,(30,31,29,24),87
    else:
        deg,norm_deg,rcap,caps,count=((244,42,6,(32,32,30,25),84) if side
                                    else (215,32,4,(26,31,27,24),81))
    a0=-10*one+one/512;step=one/16
    def value(a):
        W,PE,Jp,Px,Ai,Bi,H=nonold_penultimate_role_rows(a,u,frame,side,third_one,third_a,terminal_b)
        kn=nonold_penultimate_role_res(Ai,Bi,u,pr,frame)/sep(H)**3
        if third_a:
            Ga=a**5-14*a**4+60*a**3-90*a*a+45*a-6
            old_factor=Ga**4*(a-2)**4
        elif third_one:
            old_factor=(4*a*a-7*a+1)**4*(a-3)**4
        else:
            Gb=2*a**3-14*a*a+23*a-9
            old_factor=Gb**4
        if terminal_b:old_factor*=(4*a**3-24*a*a+39*a-17)**4
        v=nonold_penultimate_role_res(W,PE,u,pr,frame)/sep(H**18*old_factor*kn**2)
        return v,kn
    out=[]
    for j in range(deg+1):
        a=a0+j*step
        out.append(value(a))
        if not j%40:print("ordinary WE sample",j,monotonic()-t0,flush=True)
    F=frame["newton"]([v[0]for v in out],a0,step,u)
    norm=frame["newton"]([v[1]for v in out[:norm_deg+1]],a0,step,u)
    assert len(F)==deg+1 and len(norm)==norm_deg+1
    sep(F[-1]);sep(norm[-1])
    for a in (91*one/128,899*one/512,8879*one/512,one/7):
        fv,kv=value(a)
        assert (peval(F,a)-fv).contains0() and (peval(norm,a)-kv).contains0(),a
    nk=[a0+j*step for j in range(rcap+1)]
    rb=frame["newton"]([peval(u["RT"](2*a-one if terminal_b else a if side else one),a if third_a else one if third_one else 2*a-one)
                         for a in nk],a0,step,u)
    print("WE core / receipt norm leads",deg,norm_deg,monotonic()-t0,flush=True)
    B=frame["exact_cover"](F,Ball,155)
    assert len(B)==count
    print("WE ordinary old cover",len(B),monotonic()-t0,flush=True)
    d0=-4*one+one/512;dh=one/4
    samples=[nonold_penultimate_role_rows(d0+j*dh,u,frame,side,third_one,third_a,terminal_b)for j in range(max(caps)+1)]
    pad=(7,7,7,8)
    polys=[[frame["newton"]([v[k][j]for v in samples],d0,dh,u)
            for j in range(pad[k]+1)]for k in range(4)]
    for k,de in enumerate(caps):
        assert all(all(x.contains0()for x in v[de+1:])for v in polys[k]),(k,de)
        polys[k]=[x[:de+1]for x in polys[k]]
    def local(P,a):
        m=(a.lo+a.hi)//2
        c=Ball(m);r=a-c
        return [peval(x,c)+r*peval([i*v for i,v in enumerate(x)if i],a)for x in P]
    for j,a in enumerate(B):
        if not j%12:print("local start",j,monotonic()-t0,flush=True)
        guards=(a-1,a-2,a-3,3*a-5,a**3-7*a*a+10*a-2,a*a-4*a+2,4*a**3-24*a*a+39*a-17,
                peval(rb,a))
        assert all(not v.contains0()for v in guards),(j,a,"old scales")
        W,PE,Jp,Px=[local(P,a)for P in polys]
        roots=frame["joint_cover"](W,PE,Ball,required=(Jp,Px),depth=103)
        assert roots==[],(j,a,roots)
    third="a" if third_a else "1" if third_one else "b"
    print(f"Affine linked zero mask / non-old penultimate: terminal {label}, actual third {third} excluded.",
          count,"empty first-clock covers; no restore or second-clock lift.",flush=True)



if __name__=="__main__":
    if argv[1:] in (["--terminal-one-third-b"],["--terminal-a-third-b"],["--terminal-a-third-one"],
                    ["--terminal-one-third-a"],["--terminal-b-third-one"],["--terminal-b-third-a"]):
        close_nonold_penultimate_role(argv[1]in ("--terminal-a-third-b","--terminal-a-third-one"),
                                     argv[1]in ("--terminal-a-third-one","--terminal-b-third-one"),
                                     argv[1]in ("--terminal-one-third-a","--terminal-b-third-a"),
                                     argv[1]in ("--terminal-b-third-one","--terminal-b-third-a"))
        raise SystemExit
    small_fibres=argv[1:]==["--small-fibres"]
    assert small_fibres or argv[1:] in ([],["--old-terminal-fibres"])
    old_fibres=bool(argv[1:])
    if small_fibres:
        small_fibre_identities()
    elif old_fibres:
        infinity_identity_guard()
    else:
        scalar_guard()
    if not small_fibres:
        lp,oratio,faces=leading_polys(with_faces=old_fibres)
    run_path(str(base/"sdirk16-triple-port.py"))
    from witness import Ball
    saved=Ball.bits,Ball.unit
    try:
        Ball.bits=896
        Ball.unit=1<<896
        P=run_path(str(base/"sdirk16-nonsparse-linked-one-old-penultimate.py"))
        P["prepare"]()
        u=P["prepare"].__globals__
        (one,zero,peval,sep,margin,hull,RT,add,mul,scale,sub,quo,cover,tighten,M)=(
            u[k] for k in ("one","zero","peval","sep","margin","hull","RT","add","mul",
                           "scale","sub","quo","cover","tighten","M"))
        u["u"]["omega_guard"]()
        if small_fibres:
            shared=run_path(str(base/"sdirk16-affine-masked-terminal-hankel.py"))
            formal=run_path(str(base/"sdirk16-affine-linked-terminal-one-third-replay.py"))
            close_singular(u,shared)
            center_fibres(u,shared["linked_data"])
            close_prefix_rank(u,shared["linked_data"],formal)
            close_lowered_slope(u,shared["linked_data"],formal)
            close_terminal_model_zero_third(u,shared["linked_data"],formal)
        elif old_fibres:
            first_coordinate_guard(faces)
        else:
            for ti in range(3):
                project_sample(zero,ti)
            print("Finite-a nonidentity: all three regular degree-10 Sylvesters and both small exceptional samples pass.")
            first_clock_guards(lp)
        if not small_fibres:
            cardinal_z_guard(oratio)
    finally:
        Ball.bits,Ball.unit=saved
