"""Actual three-rough F15 gate, generic over outward AD or high precision."""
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

def fixed(one):
    # Exact ratios of the first scout's rational control clocks.
    seed=[9223366,41014471,59184166,81595742]
    return [one*v/seed[0]for v in seed], 5*one/2

def eq(t,one,extra=False):
    rho,h,e,w,a=t
    rr0,theta=fixed(one)
    rr=[rho*u for u in rr0]
    s,x,y=rr0[1:]
    K3=nodal([0,one,s])
    M=[[I([0]*j+K3,v,one)for j in range(3)]for v in rr0[:3]]
    J=jacs(one)
    def pb(G):
        return solve(M,[r*val(G,r)/rho for r in rr[:3]])[0]
    A=(12*theta**2-45*theta+40)/(15*(theta-2)**2);B=2/theta
    v=theta*A
    O=v**3*(3*v*v-15*v+20)/16
    Lam=[val(K3,A)*A**j-O*val(K3,B)*B**j for j in range(3)]
    beta=-dot(Lam,pb(J[5]))/dot(Lam,pb(J[4]))
    Q=add(J[5],scale(J[4],beta))
    Pin=pb(Q)
    def At(p,u):return val(K3,u)*val(p,u)
    def Ip(p,u):return I(mul(K3,p),u,one)
    kt=(rho*Ip(Pin,y)-rr[3]*val(Q,rr[3]))/At(Pin,x)
    def proj(j):
        return add(J[j],scale(J[4],-val(J[j],w)/val(J[4],w)))
    base=proj(6);ker=[0]
    for p,nrm in enumerate((6,120,2100,35280)):
        ker=add(ker,scale(proj(p),nrm*val(J[p],a)))
    om=-dot(Lam,pb(base))/dot(Lam,pb(ker))
    VV=add(base,scale(ker,om))
    Pvis=pb(VV)
    ry=rho*Ip(Pvis,y)-rr[3]*val(VV,rr[3])-kt*At(Pvis,x)
    b=(one+2*a)/3

    K=nodal([0,*rr])
    P0=mul(K,nodal([h,e]))
    iw=I(P0,w,one)
    z=I([0]+P0,w,one)/iw
    def card(s,other):
        C=mul(K,nodal(other))
        den=val(C,s)
        return [u/den for u in C],den
    E,de=card(e,[h,z,w]);Z,dz=card(z,[h,e,w]);W,dw=card(w,[h,e,z])
    def rf(f):
        g=mul([one,-one],f)
        return [I([0]*j+g,one,one)for j in range(3)]
    P=[]
    for i in range(3):
        f=prim([0]*i+K,one)
        P.append(add(f,scale(W,-val(f,w))))
    M0,M1,M2=map(rf,P)
    EQ,ZQ=map(rf,(E,Z))
    da=lambda u:[u[j]-a**j*u[0]for j in (1,2)]
    Xe,Xz=da(EQ),da(ZQ)
    U=da([v-h*u for u,v in zip(M0,M1,strict=True)])
    zeta=U[0]/(Xz[0]*(e-h))
    (eta,tot),du=sol2(Xe,Xz,da(M0))
    xi=tot-zeta
    Hi=[add(add(P[i],scale(E,-eta*h**i)),scale(Z,-(xi*h**i+zeta*e**i)))for i in range(3)]
    L2=rf(Hi[2])
    mid=(one+a)/2
    Out=[
        val(Q,w),
        ry,
        U[1]-(e-h)*zeta*Xz[1],
        L2[2]-(a+mid)*L2[1]+a*mid*L2[0],
        L2[1]-a*L2[0]-(one-a)**2*om/6
    ]
    if extra:
        ht=[eta/val(K,h),xi/val(K,h),zeta/val(K,e)]
        guard=[det3(M),A-A*A,theta-2,v,v-2,dot(Lam,pb(J[4])),
               At(Pin,x),val(J[4],w),dot(Lam,pb(ker)),om,
               iw,de,dz,dw,Xz[0],e-h,du,val(K,h),val(K,e),
               eta,xi,zeta,kt,det2([At(Pin,x),At(Pin,y)],[At(Pvis,x),At(Pvis,y)])]
        return Out,dict(rr=rr,h=h,e=e,z=z,w=w,a=a,b=b,kt=kt,om=om,ht=ht,
                        beta=beta,guards=guard,sourceLo=[Pin,Pvis],polyLo=[[0]+Q,[0]+VV],
                        polyHi=Hi,K=K,theta=theta,Lambda=Lam,low_norm=rr0,
                        hw_truth=I(mul(K,nodal([h,e,z])),w,one))
    return Out
