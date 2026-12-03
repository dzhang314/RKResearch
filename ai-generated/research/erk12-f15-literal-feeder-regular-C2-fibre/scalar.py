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


def eq(t,one,extra=False):
    rho,s,x,y,a,theta,w=t
    T=one-a
    h=(one+2*a)/3
    rr=[rho*c for c in (one,s,x,y)]
    K=nodal([0,*rr])
    D=mul(K,[-h,one])
    P=mul(D,nodal([w,a,one]))
    row=[I([0]*i+D,w,one)for i in range(3)]
    rr2=[I([0]*i+P,one,one)for i in range(3)]
    (pp,qq),dgeo=sol2([-row[1],-rr2[1]],[row[0],rr2[0]],[-row[2],-rr2[2]])
    delta=pp*pp-4*qq
    e=(pp-delta.sqrt())/2
    z=(pp+delta.sqrt())/2
    old=[0,*rr,h,e,z,w]
    K9=nodal(old)
    N=mul(K9,nodal([a,one]))
    Qw=nodal(old[:-1])
    denw=val(Qw,w)
    Cw=scale(Qw,one/denw)
    ss=sum(old)
    e12=-I([0]+N,one,one)
    e13=(ss+a+one)*e12-I([0,0]+N,one,one)
    theta0=I(mul([one,-one],K9),one,one)
    BB=mul([one,-one],[-a,one])
    CC=mul(BB,[-h,one])
    B=[];C=[];poly=[]
    for i in range(4):
        f=prim([0]*i+K,one)
        f0=f
        if i==3:
            f0=add(f,scale(K9,-one/9))[:-1]
        p=add(f0,scale(Cw,-val(f,w)))
        poly.append(p)
        B.append(I(mul(BB,p),one,one))
        C.append(I(mul(CC,p),one,one))
    bg=B[2]-(h+e)*B[1]+h*e*B[0]
    R=B[3]-(h+e)*B[2]+h*e*B[1]
    omega=6*R/(T*T)
    L7=a-ss-theta0/omega

    J=jacs(one)
    J.append(add(mul([-one/2,one],J[6]),scale(J[5],-one*9513504/154594440)))
    c6=L7+7*one/2
    c3=35280*(omega*val(J[3],a)+e12)
    c4=582120*(omega*val(J[4],a)-(3-L7)*e12+e13)
    vis=add(add(add(J[7],scale(J[6],c6)),scale(J[4],c4)),scale(J[3],c3))
    for i,h0 in enumerate((6,120,2100)):
        vis=add(vis,scale(J[i],omega*h0*val(J[i],a)))

    K3=nodal([0,one,s])
    M=[[I([0]*j+K3,v,one)for j in range(3)]for v in (one,s,x)]
    def pb(G):
        return solve(M,[c*val(G,c)/rho for c in rr[:3]])[0]
    A=(12*theta**2-45*theta+40)/(15*(theta-2)**2)
    Bp=2/theta
    v=theta*A; q1=v**3*(3*v*v-15*v+20)/16
    Lam=[val(K3,A)*A**i-q1*val(K3,Bp)*Bp**i for i in range(3)]
    Pin,Pvi=pb(J[5]),pb(vis)
    def out(p,G):return rho*I(mul(K3,p),y,one)-rr[3]*val(G,rr[3])
    at=lambda p,u:val(K3,u)*val(p,u)
    ky=out(Pin,J[5])/at(Pin,x)
    cg=C[2]-(h+e)*C[1]+h*e*C[0]
    cross=C[1]-h*C[0]-(z-h)*(B[1]-h*B[0])
    rval=[bg,val(vis,w),dot(Lam,Pin),dot(Lam,Pvi),out(Pvi,vis)-ky*at(Pvi,x),cg,val(J[5],w)]
    if extra:
        return rval,dict(rr=rr,a=a,b=h,h=h,e=e,z=z,w=w,om=omega,eps12=e12,eps13=e13,lead7=L7,
                        pHi=poly,pLo=[[0]+J[5],[0]+vis],pSrc=[Pin,Pvi],ky=ky,K5=K,K9=K9,
                        guards=[dgeo,delta,denw,R,omega,J[5][-1],det3(M),at(Pin,x),ky,
                                det2([at(Pin,x),at(Pin,y)],[at(Pvi,x),at(Pvi,y)])],
                        first_next=cg,cross=cross,theta=theta,s=s,
                        truth=[I(mul(D,nodal([e,z])),w,one),I(N,one,one),val(J[5],w)])
    return rval
