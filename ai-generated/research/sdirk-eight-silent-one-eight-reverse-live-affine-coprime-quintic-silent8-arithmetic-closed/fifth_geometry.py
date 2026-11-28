"""Fraction-free true two-row arithmetic fifth analysis, with no shared-root input."""
from arith_model import *
Y=fmpq_mpoly_ctx.get(('t','u','g','r','s','y'),ordering='lex')
tt,uu,gg,rr,ss,yy=Y.gens()
TMY=tt*tt-Q(1,2);UMY=uu**3-4*uu*uu-uu+2
zY=Y.constant(0);iY=Y.constant(1)
def lift(A):
    return Y.from_dict({tuple(e)+(0,):v for e,v in A.to_dict().items()})
def rd(A):
    return (A%TMY)%UMY if not isinstance(A,(int,Q)) else Y.constant(A)
def cz(A,i,j):
    return Y.from_dict({e[:i]+(0,)+e[i+1:]:x for e,x in A.to_dict().items() if e[i]==j})
def Az(A,i,X):
    B=zY
    for k in range(A.degrees()[i],-1,-1):B=rd(B*X+cz(A,i,k))
    return B
def qmon(A,B,i):
    deg=B.degrees()[i]
    assert cz(B,i,deg)==1
    D=zY;X=Y.gens()[i]
    while A and A.degrees()[i]>=deg:
        j=A.degrees()[i]-deg
        C=cz(A,i,j+deg)*X**j
        D+=C;A=rd(A-C*B)
    assert not A
    return D
def ley(C0,X):
    B=zY
    for q in reversed(C0):B=rd(X*B+q)
    return B
def line(A,B,ha,hb,va,vb,ivA,ivB,ivAB,Z):
    return rd(((B-Z)*ivA*va+(Z-A)*ivB*vb)*ivAB)
def moments(Y,h):
    return [rd(Y-1-2*h),rd(Y*Y/2-Y-2*h),rd(Y**3/3-Y*Y-Q(4,3)*h)]

@lru_cache(None)
def geometry():
    # Early literals independent of hidden ranks in any quintic profile.
    A0,B0,m0=map(red,(2+2*t,3+4*t,(1+6*t)/2))
    ha0,hb0=map(red,((A0-1)/2,(B0-1-m0)/2))
    ia,ib,iab,idn=map(inv_constant,(ha0,hb0,red(B0-A0),red(-Q(4,3)+2*(A0+B0)-2*A0*B0)))
    A,B,m,ha,hb,ia,ib,iab,idn=map(lift,(A0,B0,m0,ha0,hb0,ia,ib,iab,idn))
    H4=ley([rd(C*idn) for C in (A*B,-A-B-A*B,1+(A+B)/2,-Q(1,3))],ss)
    lA,lB=[ley(L4,gg*w) for w in (A,B)]
    E2=rd((ss-A)*(ss-B))
    assert Az(H4,4,A)==ha and Az(H4,4,B)==hb
    T2,T3=map(rd,(A**3+A-1-A**4/4,B**3+B-1-m+m*A**3-B**4/4))
    L=lambda va,vb,W:line(A,B,ha,hb,va,vb,ia,ib,iab,W)
    ellS,ellY=L(lA,lB,ss),L(lA,lB,yy)
    AellS,AellY=L(ha,hb+m*ha,ss),L(ha,hb+m*ha,yy)
    TellS,TellY=L(T2,T3,ss),L(T2,T3,yy)
    m0,m1,m2=moments(ss,H4)
    alpha=rd((B*m0-m1)*iab)
    beta=rd(m0-alpha)
    assert rd(alpha*A*A+beta*B*B)==m2
    R_A=qmon(rd(H4+alpha*ha+beta*hb-AellS*H4),E2,4)
    R_T=qmon(rd(ss**3-ss**4/4+2*H4+alpha*A**3+beta*B**3-TellS*H4),E2,4)
    D=qmon(rd(ley(L4,gg*ss)-ellS*H4),E2,4)
    RAY,RTY,DY,hy=[Az(f,4,yy) for f in (R_A,R_T,D,H4)]
    e3=rd((yy-A)*(yy-B)*(yy-ss))
    ph=rd(hy-cz(H4,4,3)*e3)
    pc=rd(yy**3-e3)
    assert ph.degrees()[5]==pc.degrees()[5]==2
    A0=rd(sum(cz(ph,5,j)*m for j,m in enumerate(moments(yy,zY))))
    A1=rd(1-AellY+sum(cz(ph,5,j)*m for j,m in enumerate((-2,-2,-Q(4,3)))))
    B0=rd(yy**3-yy**4/4+sum(cz(pc,5,j)*m for j,m in enumerate(moments(yy,zY))))
    B1=rd(2-TellY+sum(cz(pc,5,j)*m for j,m in enumerate((-2,-2,-Q(4,3)))))
    PA=qmon(rd(D*RAY-R_A*DY),yy-ss,5)
    PT=qmon(rd(D*RTY-R_T*DY),yy-ss,5)
    E=rd(D*A1+R_A*ellY); G=rd(D*B1+R_T*ellY)
    assert rd(D*(A0+A1*hy)-R_A*(ley(L4,gg*yy)-ellY*hy))==rd(e3*PA)
    assert rd(D*(B0+B1*hy)-R_T*(ley(L4,gg*yy)-ellY*hy))==rd(e3*PT)
    DD=qmon(rd(R_T*RAY-R_A*RTY),yy-ss,5)
    Q5=rd(PA*B1-PT*A1+ellY*DD)
    assert rd(D*Q5)==rd(PA*G-PT*E)
    assert Q5.degrees()[5]==2
    J=rd(R_T*A1-R_A*B1)
    kap=rd(Q(729,56)-Q(129,7)*tt)
    assert rd(R_T*(A0+A1*hy)-R_A*(B0+B1*hy))==rd(kap*e3*(ss+yy-6-4*tt))
    print('arithmetic fifth geometry: Q5 deg(y)',Q5.degrees()[5],
          '; paired linear coefficients',E.degrees()[5],G.degrees()[5],
          '; cross J deg(y)',J.degrees()[5],flush=True)
    return (E,G,PA,PT,Q5,J,kap), (A,B,m,ha,hb,H4,D,R_A,R_T,ellY)

def fifth_from_arith(data):
    # data is the full output (flattened) of the exact early chart.
    H,L,T,F,K,Hraw,Lraw,D0,*rs=data
    C0,X0,V,Delta,la,lb,a,b,x,c,k,R=rs[:12]
    A,B,ha,hb,H4=rs[12:]
    (E,G,PA,PT,Q5,J,kap),ge=geometry()
    assert all(x==lift(y) for x,y in zip((ge[0],ge[1],ge[5],ge[6]),(A,B,H4,D0)))
    Hb,Lb0,Mb,RR,Cc=[lift(v) for v in (Hraw,Lraw,K,R,C0)]
    hsec=qmon(rd(Az(Hb,4,yy)-Hb),yy-ss,5)
    lsec=qmon(rd(Az(Lb0,4,yy)-Lb0),yy-ss,5)
    yyphys=gg*yy
    P0=rd(Cc*(yyphys-rr))
    rex=Az(RR,4,yyphys)
    FA=rd(E*hsec+P0*PA)
    FT=rd(G*hsec+P0*PT)
    MA=rd(E*lsec+PA*rex)
    MT=rd(G*lsec+PT*rex)
    KA=Az(Mb,4,yyphys)
    Fcross=rd(J*hsec+kap*P0*(ss+yy-6-4*tt))
    print('actual fifth normalized clock and ordinal y degrees',
          [v.degrees()[5] for v in (FA,FT,MA,MT,KA,Q5,Fcross)],flush=True)
    return FA,FT,MA,MT,KA,Q5,Fcross
