"""Literal regular arithmetic actual-sixth model, no division by a clock slope."""
from flint import fmpq as Q, fmpq_poly as P, fmpq_mpoly_ctx
from functools import lru_cache

C=fmpq_mpoly_ctx.get(("t","r","gamma","s","y"),ordering="lex")
t,r,g,s,y=C.gens()
zero=C.constant(0)
one=C.constant(1)
tmin=t*t-Q(1,2)

def red(U):
    if isinstance(U,(int,Q)):return C.constant(U)
    return U%tmin

def coeff(U,i,j):
    return C.from_dict({e[:i]+(0,)+e[i+1:]:v for e,v in U.to_dict().items()
                        if e[i]==j})

def at(U,i,z):
    out=zero
    for j in range(U.degrees()[i],-1,-1):
        out=out*z+coeff(U,i,j)
    return red(out)

def poly_t(U):
    a=U.to_dict()
    assert all(e[1:]==(0,0,0,0) for e in a)
    return P([a.get((i,0,0,0,0),0) for i in range(U.degrees()[0]+1)])

def inv_t(U):
    M=P([-Q(1,2),0,1])
    q,a,_=poly_t(red(U)).xgcd(M)
    assert q==1
    a=a%M
    return C.from_dict({(i,0,0,0,0):c for i,c in enumerate(a.coeffs()) if c})

def mono_div(U,V,i):
    d=V.degrees()[i]
    X=C.gens()[i]
    assert coeff(V,i,d)==1
    out=zero
    while U and U.degrees()[i]>=d:
        a=U.degrees()[i]
        term=coeff(U,i,a)*X**(a-d)
        out+=term
        U=red(U-term*V)
        assert not U or U.degrees()[i]<a
    assert not U
    return out

def ev(c,x):
    p=zero
    for a in reversed(c):p=p*x+a
    return red(p)

def L4(x):return ev([1,-20,90,-140,70],x)

def Kcoeff(r):
    L=[1,2*r-1,6*r*r-6*r+1,20*r**3-30*r**2+12*r-1]
    co=[[1,0,0,0],[-1,2,0,0],[1,-6,6,0],[-1,12,-30,20]]
    return [sum((2*j+1)*co[j][i]*L[j] for j in range(4)) for i in range(4)]

def moments(x,h):
    return tuple(map(red,(x-1-2*h,x*x/2-x-2*h,x**3/3-x*x-Q(4,3)*h)))

def dotted(aa,bb):return red(sum(x*y for x,y in zip(aa,bb)))

@lru_cache(None)
def model():
    a,b,m=map(red,(2+2*t,3+4*t,(1+6*t)/2))
    ha,hb=map(red,((a-1)/2,(b-1-m)/2))
    ha0,hb0,ba0=map(inv_t,(ha,hb,b-a))
    h4=[red(u*inv_t(-Q(4,3)+2*(a+b)-2*a*b))
        for u in (a*b,-a-b-a*b,1+(a+b)/2,-Q(1,3))]
    H4=lambda x:ev(h4,x)
    assert H4(a)==ha and H4(b)==hb
    V2,V3=map(red,(a**3+a-1-a**4/4,b**3+b-1-m+m*a**3-b**4/4))
    ell=lambda va,vb,X:red(((b-X)*ha0*va+(X-a)*hb0*vb)*ba0)
    EA=lambda X:ell(ha,hb+m*ha,X)
    ET=lambda X:ell(V2,V3,X)
    Lr,La,Lb,Ly=map(L4,(r,g*a,g*b,g*y))
    QK=Kcoeff(r)
    Ka,Kb,Ky=[ev(QK,g*j) for j in (a,b,y)]
    ellL,ellK=ell(La,Lb,y),ell(Ka,Kb,y)
    Dl,na,nb=map(red,(La*Kb-Lb*Ka,ha*Kb-hb*Ka,hb*La-ha*Lb))
    assert red(na*ellL+nb*ellK)==Dl
    E2=red((y-a)*(y-b));E3=red(E2*(y-s))
    D=mono_div(red(Ly-ellL*H4(y)),E2,4)
    B=mono_div(red(Ky-ellK*H4(y)),E2,4)
    Ds=at(D,4,s); Bs=at(B,4,s)
    Q4=red(na*Ds+nb*Bs)
    assert Q4==mono_div(red(at(na*Ly+nb*Ky,4,s)-Dl*H4(s)),at(E2,4,s),3)
    m2=coeff(Q4,3,2)
    assert m2==red(70*g**4*na)
    W=red(coeff(Q4,3,1)+m2*(s+y))
    assert red((y-s)*W)==red(at(Q4,3,y)-Q4)
    dcol=mono_div(red(D-Ds),y-s,4)

    # Paid fourth and fifth, even for a physically ordinary-silent nonhole.
    Ms=moments(s,H4(s))
    la=red((b*Ms[0]-Ms[1])*ba0)
    lb=red(Ms[0]-la)
    assert red(a*a*la+b*b*lb)==Ms[2]
    RA=mono_div(red(H4(s)+la*ha+lb*hb-EA(s)*H4(s)),at(E2,4,s),3)
    RT=mono_div(red(s**3-s**4/4+2*H4(s)+la*a**3+lb*b**3-ET(s)*H4(s)),at(E2,4,s),3)
    E=[coeff(E3,4,j) for j in range(4)]
    H2=[red(h4[j]-h4[3]*E[j]) for j in range(3)]
    Y2=[-p for p in E[:3]]
    dh=(-2,-2,-Q(4,3))
    My=moments(y,zero)
    a0,a1=dotted(H2,My),red(1+dotted(H2,dh)-EA(y))
    t0,t1=red(y**3-y**4/4+dotted(Y2,My)),red(2+dotted(Y2,dh)-ET(y))
    AB=mono_div(red(mono_div(red(a0+a1*H4(y)),E2,4)-RA),y-s,4)
    TB=mono_div(red(mono_div(red(t0+t1*H4(y)),E2,4)-RT),y-s,4)
    X=red(s+y-6-4*t)
    k=red(Q(729,56)-Q(129,7)*t)
    J=red(RT*a1-RA*t1)
    assert red(RT*AB-RA*TB)==red(k*X)

    CA,CT=map(red,(Ds*a1+RA*ellL,Ds*t1+RT*ellL))
    QA,QT=map(red,(Ds*AB-RA*dcol,Ds*TB-RT*dcol))
    AA,TT=map(red,(Dl*QA+CA*W,Dl*QT+CT*W))
    H5=red(Dl*H4(y)+E3*W)
    assert red(Ds*(Dl*a0+a1*H5)-RA*(Dl*Ly-ellL*H5))==red(E3*AA)
    assert red(Ds*(Dl*t0+t1*H5)-RT*(Dl*Ly-ellL*H5))==red(E3*TT)

    Q5=mono_div(red(a0*CT-t0*CA+Ly*J),E3,4)
    assert red((Ds*a0-RA*Ly)*CT-(Ds*t0-RT*Ly)*CA)==red(Ds*E3*Q5)
    F5=red(W*J+k*Dl*X)
    assert red(RT*AA-RA*TT)==red(Ds*F5)

    # True actual sixth is the root r, with zero amplitude; gamma^4 clearing.
    MV=(g**3*(r-g),g**2*(r*r/2-g*r),g*(r**3/3-g*r*r),r**4/4-g*r**3)
    IH=dotted(h4,MV)
    IE=dotted(E,MV)
    F0,F1=map(red,(g**4*Lr*(RA-h4[3]*RT)-Ds*IH,Ds*IE+g**4*RT*Lr))
    F=red(Dl*F0-W*F1)
    L6,R6=map(red,(F1*QA+CA*F0,F1*QT+CT*F0))
    assert red(F1*AA+CA*F)==red(Dl*L6)
    assert red(F1*TT+CT*F)==red(Dl*R6)
    G=red(J*F0+k*X*F1)
    assert red(RT*L6-RA*R6)==red(Ds*G)
    # True H(r) and L4(r) are both nonzero on the corrected signed chart.
    Hr=red(na*Lr+nb*ev(QK,r))
    # Basic four necessary rows (Q4,Q5,F5,G) do not invert F1.
    return Q4,(Q5,F5,G,F,L6,R6,F0,F1,AA,TT),(g,Dl,na,nb,Ds,Lr,Hr,J),((RA,RT,QA,QT,CA,CT),k,X,W)
