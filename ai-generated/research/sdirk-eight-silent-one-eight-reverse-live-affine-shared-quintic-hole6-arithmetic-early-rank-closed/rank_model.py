"""True compact arithmetic-front model with rank loss at stages 2,3."""
from flint import fmpq as Q, fmpq_poly as P, fmpq_mpoly_ctx
from functools import lru_cache

O=fmpq_mpoly_ctx.get(("t","gamma"),ordering="lex")
tau,G=O.gens()
C=fmpq_mpoly_ctx.get(("v","gamma","s","y"),ordering="lex")
v,g,s,y=C.gens()
one=C.constant(1)
zero=C.constant(0)

def univar(U,i,dimensions):
    a=U.to_dict()
    assert all(all(k==0 for l,k in enumerate(e) if l!=i) for e in a)
    return P([a.get(tuple(k if j==i else 0 for j in range(dimensions)),0)
             for k in range(U.degrees()[i]+1)])

def lift(P,i,n=4,ctx=C):
    return ctx.from_dict({tuple(k if j==i else 0 for j in range(n)):a
                          for k,a in enumerate(P.coeffs()) if a})

def coeff(U,i,j):
    a={}
    for e,z in U.to_dict().items():
        if e[i]==j:
            a[e[:i]+(0,)+e[i+1:]]=z
    return C.from_dict(a)

def ev(c,X):
    Y=0
    for a in reversed(c):
        Y=Y*X+a
    return Y

def L4(x):
    return ev([1,-20,90,-140,70],x)

@lru_cache(None)
def gamma_field():
    a,b=2+2*tau,3+4*tau
    m=(1+6*tau)/2
    ha,hb=(a-1)/2,(b-1-m)/2
    guard=(hb*L4(G*a)-ha*L4(G*b))%(tau*tau-Q(1,2))
    at=lambda i: P([guard.to_dict().get((i,k),0) for k in range(5)])
    A,B=at(0),at(1)
    M=A*A-B*B/2
    M/=M.leading_coefficient()
    assert M.degree()==8 and M[0]
    assert [(f.degree(),e) for f,e in M.factor()[1]]==[(8,1)]
    m,h,_=B.xgcd(M)
    assert m==1
    t=(-A*h)%M
    assert (2*t*t-1)%M==0 and (A+B*t)%M==0
    assert M==P([Q(1,4566800),-Q(8,57085),Q(376,57085),-Q(6177,57085),
                Q(92767,114170),-Q(4824,1631),Q(8172,1631),-Q(876,233),1])
    return M,t

def Kcoeff(r):
    L=[1,2*r-1,6*r*r-6*r+1,20*r**3-30*r*r+12*r-1]
    co=[[1,0,0,0],[-1,2,0,0],[1,-6,6,0],[-1,12,-30,20]]
    return [sum((2*j+1)*co[j][i]*L[j] for j in range(4)) for i in range(4)]

def field_inverse(U,M):
    q=univar(U,1,4)
    z,b,_=q.xgcd(M)
    assert z==1
    return lift(b%M,1)

def mod_s(P,Q,i,red):
    """Monic division in the indicated clock variable over the exact base."""
    j=Q.degrees()[i]
    X=C.gens()[i]
    assert coeff(Q,i,j)==1
    b=zero
    while P and P.degrees()[i]>=j:
        d=P.degrees()[i]
        a=coeff(P,i,d)*X**(d-j)
        b+=a
        P=red(P-a*Q)
        assert not P or P.degrees()[i]<d
    return b,P

def div_monic(P,Q,i,red):
    a,b=mod_s(P,Q,i,red)
    assert not b
    return a

def moments(x,h,red):
    return tuple(map(red,(x-1-2*h,x*x/2-x-2*h,x**3/3-x*x-Q(4,3)*h)))

def profile_sum(q,N):
    return sum(N[i]*x for i,x in enumerate(q))

def mul_poly(a,b,red):
    c=[zero]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return list(map(red,c))

@lru_cache(None)
def model():
    M,t0=gamma_field()
    Gm=lift(M,1)
    def redg(U):
        if isinstance(U,(int,Q)):
            return C.constant(U)
        return U%Gm
    t=lift(t0,1)
    a,b,m=map(redg,(2+2*t,3+4*t,(1+6*t)/2))
    ha,hb=map(redg,((a-1)/2,(b-1-m)/2))
    La,Lb=map(redg,(L4(g*a),L4(g*b)))
    assert redg(hb*La-ha*Lb)==0
    K=Kcoeff(g*v)
    Ka,Kb=map(redg,(ev(K,g*a),ev(K,g*b)))
    Rp=redg(ha*Kb-hb*Ka)
    assert Rp.degrees()[0]==3
    lc,rc=coeff(Rp,0,3),coeff(Rp,0,0)
    inv=lambda U:field_inverse(redg(U),M)
    rmon=redg(Rp*inv(lc))
    assert coeff(rmon,0,3)==1 and redg(rc*inv(rc))==1
    def red(U):
        return redg(redg(U)%rmon)
    assert red(ha*Kb-hb*Ka)==0
    K=tuple(map(red,K))
    Ka,Kb=map(red,(Ka,Kb))
    assert red(La*Kb-Lb*Ka)==0
    hia,hib,bai=map(inv,(ha,hb,b-a))
    den=redg(-Q(4,3)+2*(a+b)-2*a*b)
    h4=list(map(lambda x:redg(x*inv(den)),
                (a*b,-a-b-a*b,1+(a+b)/2,-Q(1,3))))
    H4=lambda X:red(ev(h4,X))
    assert H4(a)==ha and H4(b)==hb
    E2=red((y-a)*(y-b))
    E3=red(E2*(y-s))
    pad2=red((s-a)*(s-b))
    DT=div_monic(red(L4(g*y)-La*hia*H4(y)),E2,3,red)
    BT=div_monic(red(ev(K,g*y)-Ka*hia*H4(y)),E2,3,red)
    assert DT.degrees()[3]==2 and BT.degrees()[3]==1
    d0,d1,d2=[coeff(DT,3,i) for i in range(3)]
    b0,b1=[coeff(BT,3,i) for i in range(2)]
    D=red(d0+d1*s+d2*s*s)
    B=red(b0+b1*s)
    U=red(Ka*D-La*B)
    Kd=red(d1+d2*(s+y))
    V=red(b1*D-B*Kd)
    Vg=red(La*b1-Ka*Kd)
    assert red((y-s)*V)==red(D*BT-B*DT)

    # Literal earlier physical derivative columns, no extra paid moment.
    t2,t3=map(redg,(a**3+a-1-a**4/4,b**3+b-1-m+m*a**3-b**4/4))
    def ell(va,vb,X):
        return redg(((b-X)*hia*va+(X-a)*hib*vb)*bai)
    EA=lambda X:ell(ha,hb+m*ha,X)
    ET=lambda X:ell(t2,t3,X)
    hs=H4(s)
    M0,M1,M2=moments(s,hs,red)
    tap_a=red((b*M0-M1)*bai)
    tap_b=red(M0-tap_a)
    assert red(a*a*tap_a+b*b*tap_b)==M2
    RS_A=red(hs+tap_a*ha+tap_b*hb-EA(s)*hs)
    RS_T=red(s**3-s**4/4+2*hs+tap_a*a**3+tap_b*b**3-ET(s)*hs)
    RA=div_monic(RS_A,pad2,2,red)
    RT=div_monic(RS_T,pad2,2,red)

    E=[coeff(E3,3,i) for i in range(4)]
    h2=[red(h4[i]-h4[3]*E[i]) for i in range(3)]
    p2=[-w for w in E[:3]]
    m0=moments(y,zero,red)
    dh=(-2,-2,-Q(4,3))
    rd=lambda aa,bb:red(sum(x*z for x,z in zip(aa,bb)))
    a0,a1=map(red,(rd(h2,m0),1+rd(h2,dh)-EA(y)))
    t0,t1=map(red,(y**3-y**4/4+rd(p2,m0),2+rd(p2,dh)-ET(y)))
    QA=div_monic(red(a0+a1*H4(y)),E2,3,red)
    QT=div_monic(red(t0+t1*H4(y)),E2,3,red)
    AB=div_monic(red(QA-RA),y-s,3,red)
    TB=div_monic(red(QT-RT),y-s,3,red)
    A=red(U*AB+ha*a1*V+RA*Vg)
    T=red(U*TB+ha*t1*V+RT*Vg)
    H5=red(U*H4(y)+ha*E3*V)
    L5=L4(g*y)
    reach=red(U*L5-La*hia*H5)
    assert red(D*(U*a0+a1*H5)-RA*reach)==red(E3*D*A)
    assert red(D*(U*t0+t1*H5)-RT*reach)==red(E3*D*T)
    J=red(RT*a1-RA*t1)
    k=redg(Q(729,56)-Q(129,7)*t)
    X=red(s+y-6-4*t)
    assert red(RT*AB-RA*TB)==red(k*X)
    G=red(ha*J*V+k*U*X)
    assert G==red(RT*A-RA*T)

    # True row six: h6=0 and v=c6/g. The normalized cubic predecessor
    # polynomial is (U*H4 + ha*V(s,y)*E3)/U, since V is affine in y.
    v0,v1=[coeff(V,3,i) for i in range(2)]
    def con(q,i):return q[i] if 0<=i<len(q) else zero
    for j in range(5):
        H=U*con(h4,j)+ha*(v0*con(E,j)+v1*con(E,j-1))
        E4=con(E,j-1)-y*con(E,j)
        assert red(H-ha*v1*E4)==red(U*con(h4,j)+ha*V*con(E,j))
    Lr=red(L4(g*v))
    MV=[*moments(v,zero,red),red(v**4/4-v**3)]
    IH=rd(h4,MV)
    IE=rd(E,MV)
    F0,F1=map(red,(RA*Lr-D*IH-h4[3]*RT*Lr,D*IE+RT*Lr))
    F=red(U*F0-ha*V*F1)
    CA,CT=map(red,(ha*D*a1+RA*La,ha*D*t1+RT*La))
    AA=red(ha*F1*(D*AB-RA*Kd)+CA*F0)
    TT=red(ha*F1*(D*TB-RT*Kd)+CT*F0)
    assert red(ha*F1*D*A+CA*F)==red(U*AA)
    assert red(ha*F1*D*T+CT*F)==red(U*TT)
    assert coeff(F,3,1)==red(ha*F1*B*d2)
    assert d2==red(70*g**4)
    return M,rmon,lc,rc,red,(A,T,G,F,AA,TT,F0,F1),(D,B,U,pad2,RA,RT,J,V),(a,b,ha,hb,La,Ka)

def projections(red,rows):
    A,T,G,F,AA,TT,F0,F1=rows
    assert [p.degrees()[2:] for p in rows]==[(2,2),(2,2),(4,2),(4,1),
                                             (5,1),(5,1),(2,0),(3,0)]
    def coef(P,j):return coeff(P,3,j)
    a,b,c=[coef(A,i) for i in range(3)]
    d,e,f=[coef(T,i) for i in range(3)]
    x,z=[coef(F,i) for i in range(2)]
    w,l=[coef(AA,i) for i in range(2)]
    R5=red((c*d-a*f)**2-(c*e-b*f)*(b*d-a*e))
    R6=red(z*w-x*l)
    assert R5==red(A.resultant(T,3)) and R6==red(F.resultant(AA,3))
    assert R5.degrees()[2:]==(6,0) and R6.degrees()[2:]==(9,0)
    return R5,R6,F0,F1
