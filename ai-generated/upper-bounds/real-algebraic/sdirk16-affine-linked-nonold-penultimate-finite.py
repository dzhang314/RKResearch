#!/usr/bin/env python3
"""Affine zero-mask linked old terminal/non-old penultimate: finite ordered clocks."""
from pathlib import Path
from runpy import run_path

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

def leading_polys():
    from sympy import QQ
    from sympy.polys.rings import ring
    R,a,m0,m1,m2,m3,m4,m5,m6=ring("a,m0,m1,m2,m3,m4,m5,m6",QQ)
    M=(m0,m1,m2,m3,m4,m5,m6)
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
    def deflate(p):
        groups={}
        for (j,*m),c in p.items():
            groups.setdefault(tuple(m),{})[(j,)]=c
        groups={m:R1.from_dict(g) for m,g in groups.items()}
        for d in guards1:
            while True:
                cuts={m:g.div(d) for m,g in groups.items()}
                if any(r for q,r in cuts.values()):
                    break
                groups={m:q for m,(q,r) in cuts.items()}
        return R.from_dict({(j,)+m:c for m,g in groups.items() for (j,),c in g.items()})
    output=[]
    for T in (R.one,a,b):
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
    return output,ratios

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
    e=4*a**3-24*a*a+39*a-17
    sep(e)
    p=scale([2*(a-2)*(a-1)*(2*a-3),-2*(a+1)*(3*a-5),3*a-5],one/(4*e))
    ux=scale([(a-2)*(a-1)*(2*a-3),-3*(a-1)*(2*a*a-10*a+11)],one/(2*e))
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
    HD=lambda P:sum(x*dc**i*d1**(2-i)for i,x in enumerate(P))
    return p_val,A,Phi,HD(E),d1,dc,T
def result(P,Q):
    n,m=len(P)-1,len(Q)-1
    rows=[[zero]*j+A[::-1]+[zero]*(k-1-j) for A,k in ((P,m),(Q,n)) for j in range(k)]
    return u["numeric_det"](rows)
def iv(poly):
    ms=[M([zero]*j+[one]) for j in range(7)]
    pw=[[v**i for i in range(5)] for v in ms]
    out=[zero]*(poly.degree(poly.ring.gens[0])+1)
    for (j,*mp),c in poly.items():
        x=one*int(c.numerator)/int(c.denominator)
        for i,p in enumerate(mp):
            x*=pw[i][p]
        out[j]+=x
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
    e=sep(4*a**3-24*a*a+39*a-17)
    p=scale([2*(a-2)*(a-1)*(2*a-3),-2*(a+1)*(3*a-5),3*a-5],one/(4*e))
    Ux=scale([(a-2)*(a-1)*(2*a-3),-3*(a-1)*(2*a*a-10*a+11)],one/(2*e))
    R=RT(T)
    FR=add(*(scale(Qi,peval(R,i)/(sep(peval(Qi,i))*sep(peval(K,i))))
              for j,i in enumerate(old) for Qi in (hull(old[:j]+old[j+1:]),)))
    Ur=scale(quo(sub(mul(K,FR),R),Q),one/gamma)
    Br=sub(mul(C,Ur),FR)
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


def exceptional_guards(lead,ratios):
    def boxes(P,depth,count):
        sep(P[-1])
        cc=cover(P,depth)
        assert len(cc)==count
        cc=[tighten(P,b) for b in cc]
        assert all(b is not None for b in cc)
        return cc

    # These leading coefficients are exact low-degree polynomials, not
    # truncated numerical expansions. Their deflation only uses old guards.
    first=[]
    degrees=((11,21),(10,20),(13,23))
    counts=((5,11),(4,10),(7,11))
    for ti,pair in enumerate(lead):
        for j,F in enumerate(pair):
            assert F.degree(F.ring.gens[0])==degrees[ti][j]
            for a in boxes(iv(F),80,counts[ti][j]):
                px,_,_,_,_,_,T=data(a,ti)
                first.append(max(margin(px(y)) for y in (zero,one,3*one,-2*one,T)))
    assert len(first)==48 and min(first)>Ball.unit//(1<<25)

    # If both z rows were zero polynomials, a lies in one of these
    # centre-derivative or old Omega-ratio fibres. Neither exceptional
    # first-clock condition survives on any such fibre.
    ratio_boxes=[]
    for p,degree,count in zip(ratios,(5,8,7),(5,6,5)):
        assert p.degree(p.ring.gens[0])==degree
        ratio_boxes.extend(boxes(iv(p),85,count))
    hd,ar=[],[]
    for ti,count in enumerate((2,4,4)):
        for a in boxes(center_coefficients(ti),85,count)+ratio_boxes:
            _,A,Phi,ED,_,_,_=data(a,ti)
            hd.append(margin(ED))
            ar.append(margin(result(A,Phi)))
    assert len(hd)==len(ar)==58
    assert min(hd)>Ball.unit//(1<<14) and min(ar)>Ball.unit//(1<<65)
    print("Fixed-a regular: 48 leading-degree boxes, each with a nonzero first-clock probe.")
    print("Fixed-a exceptional: 58 suspect z-identity boxes; both exceptional first-clock conditions separate.")


if __name__=="__main__":
    scalar_guard()
    lp,oratio=leading_polys()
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
        for ti in range(3):
            project_sample(zero,ti)
        print("Finite-a nonidentity: all three regular degree-10 Sylvesters and both small exceptional samples pass.")
        exceptional_guards(lp,oratio)
    finally:
        Ball.bits,Ball.unit=saved
