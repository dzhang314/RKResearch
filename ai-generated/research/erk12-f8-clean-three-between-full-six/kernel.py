"""Third actual interleaved sensor; all equations in true cofactor/tap units."""
from math import prod

def ndim6(X,Q,sqrt,detail=False,extra=False):
    p,sp,up,wp,tp,rp=X
    o,n=Q(1),Q(0)
    s,u,w,t,r=[a/p for a in X[1:]]
    tau=o/p
    vv=[o,s,u,w,t,r]
    def mul(a,b):
        c=[n]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):c[i+j]=c[i+j]+x*y
        return c
    def sub(a,b):
        return [(a[j]if j<len(a)else n)-(b[j]if j<len(b)else n)for j in range(max(len(a),len(b)))]
    def ev(P,x):
        y=n
        for a in reversed(P):y=y*x+a
        return y
    def nod(V):
        s=[o]
        for a in V:s=mul(s,[-a,o])
        return s
    def J(P,x=o):return x*ev([a/(j+1)for j,a in enumerate(P)],x)
    C=nod([n,o,*X])
    M=[J([n]*i+C)for i in range(4)]
    piv=M[0]*M[2]-M[1]**2
    ss=(M[1]*M[2]-M[0]*M[3])/piv
    qq=(M[1]*M[3]-M[2]**2)/piv
    rd=sqrt(ss**2-4*qq)
    a,b=(-ss-rd)/2,(-ss+rd)/2
    full=[*X,a,b]
    gy=[J(nod([n,o]+[x for j,x in enumerate(full)if j!=i]))for i in range(8)]
    D=lambda y:y*(y-1)
    G=lambda y:y**3-y
    I=lambda y:y**3/3-y*y/2
    P=lambda y:y*y/2-y**4/4
    dc=gy[1]*I(s)/(tau-s)
    d=[dc*(tau-y)/g for y,g in zip(vv,gy)]
    beta=(I(u)-d[2])/D(s)
    gPs=gy[1]*P(s)
    gPu=gy[2]*(P(u)+beta*G(s))
    mp=(gPu-gPs)/(u-s)
    Ps=[(gPs+mp*(y-s))/g for y,g in zip(vv,gy)]
    m=D(s)*G(u)-D(u)*G(s)
    def gauss(a,b):return ((a*G(u)-b*D(u))/m,(D(s)*b-G(s)*a)/m)
    g0,k0=gauss(I(o)-d[0],Ps[0]-P(o))
    zg,zk=gauss(-D(w),-G(w))
    Y=vv[:3]
    ww=[o/(d[i]*prod(y-x for j,x in enumerate(Y)if j!=i))for i,y in enumerate(Y)]
    mm=lambda m:sum(q*y**m for q,y in zip(ww,Y))
    d0=[ww[0]*g0+ww[2]*beta,ww[0]*k0,n]
    a0=mm(5)/5-mm(2)/2-sum(k*(v**4-v)for k,v in zip(d0,[s,u,w]))
    eps=a0/(ww[0]*D(w)*(w-s)*(w-u))
    g,k=g0+eps*zg,k0+eps*zk
    delt=[ww[0]*g+ww[2]*beta,ww[0]*k,ww[0]*eps]
    h=mm(2)/2-sum(l*y for l,y in zip(delt,[s,u,w]))
    e0=[l*Pv for l,Pv in zip(delt,Ps[1:4])]+[h/4]
    e1=[l*dv for l,dv in zip(delt,d[1:4])]+[-h/6]
    phi=[(d[0]+o/6)*Py-(Ps[0]-o/4)*dv for Py,dv in zip(Ps,d)]
    L=[]
    for i,y in enumerate(Y):
        rr=[x for j,x in enumerate(Y)if j!=i]
        L.append((nod(rr),prod(y-x for x in rr)))
    def lag(i,y):return ev(L[i][0],y)/L[i][1]
    Z=nod([n,*Y])
    H=[n]*4
    for i,(y,q) in enumerate(zip(Y,phi)):
        for j,c in enumerate(L[i][0]):H[j+1]=H[j+1]+q/(y*L[i][1])*c
    def exp(y,i,U):
        zc=gy[i]*J(U,y)
        oth=[gy[j]*lag(j,y)*J(U,x)for j,x in enumerate(Y)]
        return zc-sum(oth),[zc,*oth]
    FZ=ev(Z,w);FH=ev(H,w)-phi[3]
    WZ,Wzs=exp(w,3,Z); WH,Whs=exp(w,3,H)
    pay=gy[0]*lag(0,w)*eps
    e2=[WZ,pay*FZ];e3=[WH,pay*FH]
    TZ,Tzs=exp(t,4,Z);TH,Ths=exp(t,4,H)
    e4=[TH*FZ,-TZ*FH]
    out=list(map(sum,(e0,e1,e2,e3,e4)))
    def pair_int(A,i):
        Ap=[b*tau**j for j,b in enumerate(A)]
        B=nod([n,o]+[y for j,y in enumerate(full)if j not in (0,1,2,i)])
        return J(mul(Ap,B))
    JZ=[n]+[a/(j+1)for j,a in enumerate(Z)]
    JH=[n]+[a/(j+1)for j,a in enumerate(H)]
    srw=pair_int(H,3)/gy[3]  # (H(w)-Phi(w)) / E3_phys(w)
    bz=pair_int(JZ,3);bh=pair_int(JH,3)
    e2s=(bz,pay*w/p**3)
    e3s=(bh,pay*srw)
    e4s=(pair_int(JH,4),-pair_int(JZ,4)*srw*p**3/w)
    norms_out=[tuple(e0),tuple(e1),e2s,e3s,e4s]
    # Complementary actual pre-p2 read; primitive after replacing f by f-chi*(-2Y+3Y²).
    Hd=[n]*4
    for i,(y,dh) in enumerate(zip(Y,(-o/6,d[1],d[2]))):
        for j,c in enumerate(L[i][0]):Hd[j+1]=Hd[j+1]+dh/(y*L[i][1])*c
    JHD=[n]+[a/(j+1)for j,a in enumerate(Hd)]
    ew=prod(full[3]-x for x in full[:3])
    ch=d[0]+o/6
    Hdelay=pair_int(Hd,3)/gy[3]-gy[0]*ch*lag(0,w)/(ew*gy[3])
    e5s=(pair_int(JHD,3),pay*Hdelay)
    if extra:norms_out.append(e5s)
    stable=list(map(sum,norms_out))
    if detail==2:return out,stable,tuple(norms_out),FZ,n
    if not detail:return stable
    rhoT=(TZ/FZ+gy[0]*lag(0,t)*eps)/gy[4]
    Zt,Ht=ev(Z,t),ev(H,t)-phi[4]
    rank=FZ*Ht-FH*Zt
    RZ,_=exp(r,5,Z);RH,_=exp(r,5,H)
    RZ=RZ/gy[5];RH=RH/gy[5]
    alloc=(RZ*Ht-RH*Zt)/rank+gy[0]*lag(0,r)*eps/gy[5]
    tap=(FZ*RH-FH*RZ)/rank
    TW=gauss(I(w)-d[3],Ps[3]-P(w))
    TT=gauss(I(t)-d[4]-rhoT*D(w),Ps[4]-P(t)-rhoT*G(w))
    TR=gauss(I(r)-d[5]-alloc*D(w)-tap*D(t),Ps[5]-P(r)-alloc*G(w)-tap*G(t))
    dat=dict(full=full,gy=gy,d=d,Ps=Ps,Q2=[qq,ss,o],pure=mp,eps=eps,pay=piv,rank=rank,tW=TW,tT=[*TT,rhoT],tR=[*TR,alloc,tap],g=g,k=k,beta=beta,phi=phi,Z=Z,H=H,tau=tau,Y=vv,ww=ww,h=h,delt=delt,
             # Complement is scaled by physical early-node Vandermonde.
             norm=norms_out,raw=out,chiD=e5s,Hd=Hd)
    return stable,dat
