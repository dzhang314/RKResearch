"""Actual two-live-feeder F15 continuation, including a removable literal-contact boundary."""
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

def eq(t,one,tau,extra=False,replaced=False,raw_b=None):
    rho,s,x,y,a,theta,mu=t
    zz=one*0; LL=one/11 if raw_b is None else raw_b; lw=one/7
    w=one/2+((120+(ar0(one,3840)).sqrt())/1056).sqrt()
    S=one-w; A=one-a; B=(2*A+tau)/3; b=one-B
    h=b+mu*tau
    rr=[rho*c for c in (one,s,x,y)]
    K=nodal([zz,*rr])
    D=mul(K,[-h,one])
    W=mul(D,nodal([w,a,one]))
    row=[I([zz]*i+D,w,one)for i in range(3)]
    # lambda_b prescribed: numerator of the actual off-old cardinal.
    RR=[I([zz]*i+W,one,one)-LL*b**i*val(W,b)for i in range(3)]
    (pp,qq),dgeo=sol2([-row[1],-RR[1]],[row[0],RR[0]],[-row[2],-RR[2]])
    delta=pp*pp-4*qq
    e=(pp-delta.sqrt())/2
    z=(pp+delta.sqrt())/2
    old=[zz,*rr,h,e,z,w]
    K9=nodal(old)
    off=[a,b,one]
    # These cardinals remain regular when b tends to h (a,1 stay off old).
    LA=I(mul(K9,nodal([b,one])),one,one)/(val(K9,a)*(a-b)*(a-one))
    LE=I(mul(K9,nodal([a,b])),one,one)/(val(K9,one)*(one-a)*(one-b))
    Ka=val(K9,a)
    kbq=-mu*val(K,b)*(b-e)*(b-z)*(b-w)
    # R=nu_b K9(b)/(nu_a K9(a)), regular after cancelling tau.
    R=LL*B**3*kbq/(LA*A*A*Ka)
    VA=Ka*(one+R)/(a-b)
    VB=-LA*A*A*tau*VA/(LL*B**3)
    L7=b+sum(-v for v in old)+R*(a-b)/(one+R)
    BA=LA*A*VA; BB=LL*B*VB
    N=mul(K9,nodal(off))
    e12=-I(N,one,one)
    e13=(sum(old)+sum(off))*e12-I([zz]+N,one,one)

    J=jacs(one)
    J.append(add(mul([-one/2,one],J[6]),scale(J[5],-one*9513504/154594440)))
    r0=lambda p:BA*val(p,a)+BB*val(p,b)
    c6=L7+7*one/2
    c3=35280*(r0(J[3])+e12)
    c4=582120*(r0(J[4])-(3-L7)*e12+e13)
    vis=add(add(add(J[7],scale(J[6],c6)),scale(J[4],c4)),scale(J[3],c3))
    for i,h0 in enumerate((6,120,2100)):
        vis=add(vis,scale(J[i],r0(J[i])*h0))

    K3=nodal([zz,one,s])
    M=[[I([zz]*j+K3,u,one)for j in range(3)]for u in (one,s,x)]
    def pb(G):
        return solve(M,[c*val(G,c)/rho for c in rr[:3]])[0]
    Z=(12*theta**2-45*theta+40)/(15*(theta-2)**2)
    J0=2/theta
    v=theta*Z; q1=v**3*(3*v*v-15*v+20)/16
    Lam=[val(K3,Z)*Z**i-q1*val(K3,J0)*J0**i for i in range(3)]
    Pin,Pvi=pb(J[5]),pb(vis)
    def out(p,G):return rho*I(mul(K3,p),y,one)-rr[3]*val(G,rr[3])
    at=lambda p,u:val(K3,u)*val(p,u)
    ky=out(Pin,J[5])/at(Pin,x)

    Qw=nodal(old[:-1])
    denw=val(Qw,w)
    Cw=scale(Qw,one/denw)
    # Use S*g(X), the exact normalized signed B-read of the two feeds.
    G=add([A],scale([-one,one],(2*A-B)/(2*B)))
    T=[one,-one]
    BF=mul(T,G)
    CF=mul(T,nodal([a,b]))
    bs=[];cs=[];pHi=[]
    for j in range(4):
        f=prim([zz]*j+K,one)
        u=f if j<3 else add(f,scale(K9,-one/9))[:-1]
        p=add(u,scale(Cw,-val(f,w)))
        pHi.append(p)
        bs.append(I(mul(BF,p),one,one))
        cs.append(I(mul(CF,p),one,one))
    rec=lambda v,i:v[i+2]-(h+e)*v[i+1]+h*e*v[i]
    amp= -LA*A*A*Ka*(one+R)*(one+tau/(9*B))/2
    cz=nodal([u for i,u in enumerate(old) if i!=7]); cz=scale(cz,one/val(cz,z))
    ce=nodal([u for i,u in enumerate(old) if i!=6]); ce=scale(ce,one/val(ce,e))
    zb=I(mul(BF,cz),one,one); zc=I(mul(CF,cz),one,one)
    eb=I(mul(BF,ce),one,one); ec=I(mul(CF,ce),one,one)
    cross=cs[1]-h*cs[0]-(bs[1]-h*bs[0])*zc/zb
    rval=[val(vis,w),dot(Lam,Pin),dot(Lam,Pvi),out(Pvi,vis)-ky*at(Pvi,x),
          rec(bs,0),rec(cs,0),rec(bs,1)-amp]
    if replaced:
        rval.append(cross)
    if extra:
        (eta,chi0),tapdet=sol2([eb,ec],[zb,zc],[bs[0],cs[0]])
        zeta=(bs[1]-h*bs[0])/((e-h)*zb)
        chi=chi0-zeta
        LP=[add(add(f,scale(ce,-eta*h**i)),scale(cz,-chi*h**i-zeta*e**i))for i,f in enumerate(pHi)]
        MK=LA*A*A*tau*Ka*(one+R)/(2*B)
        H=[I(mul([zz]+BF,LP[i]),one,one)-MK*LP[i][8]for i in (0,1)]
        mwa=A*A*tau/(2*S*B); mwb=B*B/(2*S); mba=A*A*(A-B)/(B*B)
        da=LA*(B**3*mba+S**3*mwa-A**4/4)
        db=LL*(S**3*mwb-B**4/4)
        C4=rec(cs,1)+da*VA+db*VB+13*e12/36
        return rval,dict(rr=rr,old=old,a=a,b=b,h=h,e=e,z=z,w=w,theta=theta,mu=mu,s=s,
                        lam=[LA,LL,lw,LE],R=R,VA=VA,VB=VB,omega=BA,
                        eps12=e12,eps13=e13,L7=L7,A=A,B=B,S=S,amp=amp,
                        pLo=[[zz]+J[5],[zz]+vis],src=[mul(K3,Pin),mul(K3,Pvi)],
                        pHi=pHi,K5=K,K9=K9,BF=BF,CF=CF,bs=bs,cs=cs,
                        cross=cross,bes=[eb,ec,zb,zc],ky=ky,LP=LP,htaps=[eta,chi,zeta],
                        next=(C4,*H),raw_taps=[mwa*LA/lw,mwb*LL/lw,mba*LA/LL],
                        guards=[dgeo,delta,denw,det3(M),at(Pin,x),ky,
                                det2([at(Pin,x),at(Pin,y)],[at(Pvi,x),at(Pvi,y)]),
                                one+R,A,B,w,Ka,LA,LE,zb,eb*zc-ec*zb],
                        scalar=[I(mul(D,nodal([e,z])),w,one),
                                I(mul(K9,nodal([a,one])),one,one)-LL*val(K9,b)*(b-a)*(b-one)])
    return rval

def ar0(one,k):
    return k*one
