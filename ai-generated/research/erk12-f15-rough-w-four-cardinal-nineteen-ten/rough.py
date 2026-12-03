"""Original rough-w literal family: algebraically sufficient ordinary-eleven gates."""
def add(p,q):
    p=list(p)+[0]*max(0,len(q)-len(p))
    q=list(q)+[0]*max(0,len(p)-len(q))
    return [a+b for a,b in zip(p,q,strict=True)]
def scale(p,s):return [a*s for a in p]
def mul(p,q):
    r=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):r[i+j]+=a*b
    return r
def nodal(values):
    p=[1]
    for s in values:p=mul(p,[-s,1])
    return p
def val(p,t):
    r=0
    for v in reversed(p):r=r*t+v
    return r
def prim(p,one):
    return [0]+[u*one/(i+1)for i,u in enumerate(p)]
def I(p,t,one):
    return val(prim(p,one),t)
def det3(a):
    (x,y,z),(p,q,r),(u,v,w)=a
    return x*(q*w-r*v)-y*(p*w-r*u)+z*(p*v-q*u)
def solve(M,v):
    D=det3(M)
    return [det3([[v[i]if j==k else M[i][j]for j in range(3)]for i in range(3)])/D
            for k in range(3)],D

def jacs(one):
    J=[
        [one],
        [-one/2,one],
        [one/5,-one,one],
        [-one/14,9*one/14,-3*one/2,one],
        [one/42,-one/3,4*one/3,-2*one,one],
        [-one/132,5*one/33,-10*one/11,25*one/11,-5*one/2,one],
    ]
    J.append(add(mul([-one/2,one],J[5]),scale(J[4],-one*582120/9513504)))
    return J

def det2(a,b):return a[0]*b[1]-a[1]*b[0]
def sol2(a,b,r):
    d=det2(a,b)
    return [(r[0]*b[1]-r[1]*b[0])/d,(a[0]*r[1]-a[1]*r[0])/d],d
def dot(v,w):
    return sum(a*b for a,b in zip(v,w,strict=True))

def divlin(p,r):
    q=[p[-1]]*(len(p)-1)
    for j in range(len(q)-2,-1,-1):q[j]=p[j+1]+r*q[j+1]
    return q,p[0]+r*q[0]

def card(c,i):
    p=nodal(c[:i]+c[i+1:])
    return scale(p,1/val(p,c[i]))

def eq(t,one,extra=False,first10=False):
    rho,u,x0,y0,a,b,h,e,z,w,theta,dp=t
    s,x,y=u/rho,x0/rho,y0/rho
    zero=one*0
    old=[zero,rho,u,x0,y0,h,e,z,w]
    raw=[a,b,w,one]
    K5=nodal(old[:5]); K9=nodal(old)
    off=[a,b,one]
    W=mul(K9,nodal(off))
    e12=-I(W,one,one);e13=(sum(old)+sum(off))*e12-I([zero]+W,one,one)
    LA=I(mul(K9,nodal(off[1:])),one,one)/(val(K9,a)*(a-b)*(a-one))
    LB=I(mul(K9,nodal(off[:1]+off[2:])),one,one)/(val(K9,b)*(b-a)*(b-one))
    LW=one/7
    L1=I(mul(K9,nodal(off[:2])),one,one)/(val(K9,one)*(one-a)*(one-b))
    T=[one,-one]; A=one-a; B=one-b; S=one-w
    Mwa=A*A*(3*B-2*A)/(2*S*B)+dp
    Mwb=B*B/(2*S)
    Mba=(A*A/2-S*Mwa)/B
    beta=LA*Mba/LB
    nua,nub=Mwa*LA/LW,Mwb*LB/LW
    qa=LA*(B*B*Mba+S*S*Mwa-A**3/3)
    qb=LB*(S*S*Mwb-B**3/3)
    q3a=LA*(B**3*Mba+S**3*Mwa-A**4/4)
    q3b=LB*(S**3*Mwb-B**4/4)
    Ka,Kb=val(K9,a),val(K9,b)
    Q=qa*Ka+qb*Kb
    da=nua-nub*qa/qb
    va=Q/(qa*(a-b));vb=-Q/(qb*(a-b))
    ampw=da*va
    k7=a+b+K9[8]-(qa*a*Ka+qb*b*Kb)/Q
    ba=LA*A*va; bb=LB*B*vb
    J=jacs(one)
    J.append(add(mul([-one/2,one],J[6]),scale(J[5],-one*9513504/154594440)))
    H=lambda P:ba*val(P,a)+bb*val(P,b)
    c6=k7+7*one/2
    c3=35280*(H(J[3])+e12);c4=582120*(H(J[4])-(3-k7)*e12+e13)
    G=add(add(add(J[7],scale(J[6],c6)),scale(J[4],c4)),scale(J[3],c3))
    for j,k in enumerate((6,120,2100)):
        G=add(G,scale(J[j],H(J[j])*k))
    pLo=[[zero]+J[5],[zero]+G]

    K3=nodal([zero,one,s])
    LM=[[I([zero]*j+K3,v,one)for j in range(3)]for v in (one,s,x)]
    def pb(p):return solve(LM,[c*val(p,c)/rho for c in old[1:4]])[0]
    al=(12*theta**2-45*theta+40)/(15*(theta-2)**2);bt=2/theta
    q0=theta*al
    omega_rem=(q0-2)**2*(3*q0*q0+3*q0+2)/16
    def nlam(p):
        return sum(v*sum(al**j*bt**(i-1-j)for j in range(i))/theta
                   for i,v in enumerate(p)if i)-omega_rem*val(p,bt)
    LAM=[nlam([zero]*j+K3)for j in range(3)]
    pi,pv=pb(J[5]),pb(G)
    Psrc=[mul(K3,pi),mul(K3,pv)]
    def last(p,P):return rho*I(p,y,one)-y0*val(P,y0)
    ky=last(Psrc[0],J[5])/val(Psrc[0],x)
    base=[dot(LAM,pi),dot(LAM,pv),last(Psrc[1],G)-ky*val(Psrc[1],x)]

    U=[card(raw,i)for i in (0,1,2)]
    PE, PZ, PW=[card(old,i)for i in (6,7,8)]
    # The C functional uses the unnormalized w-cardinal.
    CF=mul(T,nodal([a,b]))
    BF=add(scale(U[0],qa/LA),scale(U[1],qb/LB))
    AF=scale(U[0],one/LA)
    FC=lambda p:I(mul(CF,p),one,one)
    FB=lambda p:I(mul(BF,p),one,one)
    FH=lambda p:I(mul(AF,p),one,one)-va*p[8]
    P=[prim([zero]*i+K5,one)for i in range(4)]
    P[3]=add(P[3],scale(K9,-one/9))[:-1]
    P=[p+[zero]*(9-len(p))for p in P]
    cc=[FC(p)for p in P]; dd=[FB(p)for p in P]; gg=[FH(p)for p in P]
    CC=[FC(p)for p in (PE,PZ,PW)]
    BB=[FB(p)for p in (PE,PZ,PW)]
    HH=[FH(p)for p in (PE,PZ,PW)]
    k0=k7-K5[4]
    C4target=LW*S*(w-a)*(w-b)*ampw
    Cstar=cc[3]-(h+e+z)*cc[2]+(h*e+h*z+e*z)*cc[1]-h*e*z*cc[0]
    C2=(C4target-Cstar)/(h+e+z+k0) if first10 else zero
    mC,V=solve([[one,one,one],[h,e,z],[h*h,e*e,z*z]],
               [cc[0],cc[1],cc[2]-C2])
    kz=mC[2]/CC[2]
    bZ=kz*BB[2]
    mB1=(dd[1]-z*bZ-h*(dd[0]-bZ))/(e-h)
    mB0=dd[0]-bZ-mB1
    (ze,ke),ED=sol2(
        [CC[1],BB[1]],[CC[2],BB[2]],[mC[1],mB1])
    mH0=gg[0]-HH[1]*ze-HH[2]*(ke+kz)
    (eta,chi,kh),HD=solve([CC,BB,HH],[mC[0],mB0,mH0])
    LL=[add(add(add(P[i],scale(PE,-eta*h**i)),scale(PZ,-chi*h**i-ze*e**i)),
            scale(PW,-kh*h**i-ke*e**i-kz*z**i))for i in range(4)]
    b2,b3=FB(LL[2]),FB(LL[3])
    H1,H2,H3=map(FH,LL[1:])
    R=[Ka/9,Kb/9-beta*va]
    E1=FC(LL[3])-C4target
    E2=b3+k0*b2+qa*R[0]+qb*R[1]
    E3=H1
    E4=H3+k0*H2+R[0]+va*(k7/8-K9[8]/9)
    E5=q3a*va+q3b*vb+13*e12/36
    F=base+[E1,E2,E3,E4,E5]
    if extra:
        return F,dict(old=old,raw=raw,lam=[LA,LB,LW,L1],K5=K5,K9=K9,pLo=pLo,pSrc=Psrc,
                      ky=ky,theta=theta,s=s,visible=(va,vb),k7=k7,eps=(e12,e13),
                      d2=(qa,qb),n=(nua,nub),d3=(q3a,q3b),detpair=da,Q=Q,wamp=ampw,
                      htaps=(eta,chi,ze,kh,ke,kz),LP=LL,B=(FB(p)for p in LL),
                      CA=[FC(p)for p in LL],HA=[FH(p)for p in LL],Nba=beta,C2=C2,
                      Cstar=Cstar,C4tar=C4target, k0=k0,loc10=FC(LL[3])+k0*FC(LL[2])-C4target,
                      Jw=val(J[5],w),
                      m=[Mwa,Mwb,Mba],guards=[det3(LM),val(Psrc[0],x),ky,
                         det2([val(Psrc[0],x),val(Psrc[0],y)],[val(Psrc[1],x),val(Psrc[1],y)]),
                         V,ED,HD,CC[2],qa,qb,da,Q,LA,LB,L1,e-h,one-w,Ka,Kb,q0-2,h+e+z+k0])
    return F

def c2quad(t,one,extra=False):
    rho,u,x,y,a,b,h,e,z,w,theta=t
    zero=one*0
    old=[zero,rho,u,x,y,h,e,z,w];K9=nodal(old);Pw=nodal(old[:-1])
    A=one-a;B=one-b;S=one-w
    Ka=val(K9,a);Kb=val(K9,b)
    LA=I(mul(K9,nodal([b,one])),one,one)/(Ka*(a-b)*(a-one))
    LB=I(mul(K9,nodal([a,one])),one,one)/(Kb*(b-a)*(b-one))
    ma=A*A*(3*B-2*A)/(2*S*B)
    qa0=LA*(S*S-2*S*B/3)*ma
    qat=LA*S*(S-B)
    qb=LB*B*B*(S/2-B/3)
    CF=mul([one,-one],nodal([a,b]))
    C=I(mul(CF,add(prim(Pw,one),scale(K9,-one/9))[:-1]),one,one)
    m=LA*B*S*(w-a)*(w-b)/((3*S-2*B)*(a-b))
    p=m*qat*Ka;q=m*(qa0*Ka+qb*Kb)-C*qat;r=-C*qa0
    if extra:return (p,q,r),[LA,LB,qa0,qat,qb,C,m]
    return p,q,r

def c2root(t,one,sgn):
    p,q,r=c2quad(t,one)
    disc=q*q-4*p*r
    root=(-q+sgn*disc.sqrt())/(2*p)
    return root,disc
