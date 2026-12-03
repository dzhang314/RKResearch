"""Exact polynomial construction, shared by independent real-root backends."""
D=(1,-27,225,-825,1485,-1287,429)
def add(a,b):
    c=[0]*max(len(a),len(b))
    for j,v in enumerate(a):c[j]+=v
    for j,v in enumerate(b):c[j]+=v
    return c
def scale(a,b):return [v*b for v in a]
def sub(a,b):return add(a,scale(b,-1))
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):c[i+j]+=v*w
    return c
def at(a,z):
    v=0
    for c in a[::-1]:v=v*z+c
    return v
def divlin(a,z):
    q=[0]*(len(a)-1)
    r=0
    for i in range(len(a)-1,0,-1):
        r=a[i]+z*r
        q[i-1]=r
    return q
def whole_quotient(a,b,nonzero):
    # Ordinary long-division quotient; exactness is proved in the manuscript.
    assert nonzero(b[-1])
    a=a[:];n=len(a)-len(b)
    assert n>=0
    q=[0]*(n+1)
    for j in range(n,-1,-1):
        q[j]=a[j+len(b)-1]/b[-1]
        for k,c in enumerate(b):a[k+j]-=q[j]*c
    return q
def outer_divlin(a,z):
    q=[[0] for w in a[1:]]
    r=[0]
    for i in range(len(a)-1,0,-1):
        r=add(a[i],scale(r,z))
        q[i-1]=r
    return q
def I(p):return [0]+[v/(j+1) for j,v in enumerate(p)]
def interp(z,v):
    a=[0]
    for i,s in enumerate(z):
        f=[v[i]]
        for j,t in enumerate(z):
            if i!=j:f=mul(f,[-t/(s-t),1/(s-t)])
        a=add(a,f)
    return a

def constant_data(x,val,nonzero):
    y=(2*x*x-x+5)/5
    V=(-306*x*x+917*x-585)/625
    K=(431*x*x-669*x+745)/575
    W2=[(-2*x+10)/2,(-x*x+7*x-15)/2,(x*x-5*x+7)/2]
    N2=[-(6992*x*x-11868*x+15640)/1150,-(-6133*x*x+10989*x-14295)/1150,-(1441*x*x-2801*x+3255)/1150]
    assert all(nonzero(v) for v in (V,K,x,x-1,x-2,2*x-1,x-y,y,y-1))
    t0,t1=val(0),val(1)
    p3=mul(mul([t0,t1],[-t1,t1]),[-x,t1])
    p4=mul(p3,[-y,t1])
    J3,J4x=I(p3),I(mul([t0,t1],p4))
    E=at(J3,t1)
    k=6*(x-1)**2/(5*(x-2)*(2*x-1))
    C=[
      [t0,(20610*x*x-34093*x+44065)/8050,(-17676*x*x+29505*x-38875)/8050,(3976*x*x-7154*x+9170)/8050],
      [-(41220*x*x-68186*x+88130)/24150,-(7844*x*x-13125*x+12775)/24150,
       -(-20433*x*x+34152*x-41835)/24150,-(5145*x*x-9555*x+10395)/24150],
      [(36599*x*x-61040*x+77225)/24150,(-14823*x*x+26362*x-32885)/24150,(930*x*x-2910*x+2400)/24150],
      [(-1569*x*x+2536*x-3155)/4830,(580*x*x-880*x+1085)/4830]]
    return y,V,K,W2,N2,p4,J4x,E,k,C

def unmarked(F,x,dat,nonzero):
    y,V,K,W2,N2,*_=dat
    W=[0,0]+W2
    Fx=[v*x**j for j,v in enumerate(F)]
    H1=F
    Hy=[v*y**j/V for j,v in enumerate(F)]
    slope=scale(sub(Hy,H1),1/(y-1))
    intercept=sub(H1,slope)
    Hx=add(intercept,scale(slope,x))
    A=[sub(scale(Fx,n),scale(Hx,K*w)) for n,w in zip(N2,W2)]
    B=[[0]*j+[F[j]] for j in range(6)]
    for j,v in enumerate(W):
        B[j]=sub(B[j],scale(intercept,v))
        B[j+1]=sub(B[j+1],scale(slope,v))
    # Forced X=1,y roots, not candidate fourth clocks.
    B=outer_divlin(outer_divlin(B,1),y)
    a0,a1,a2=A
    b0,b1,b2,b3=B
    a2sq=mul(a2,a2)
    n0=add(sub(mul(a2sq,b0),mul(mul(a2,a0),b2)),mul(mul(a0,a1),b3))
    n1=add(sub(mul(a2sq,b1),mul(mul(a2,a1),b2)),mul(sub(mul(a1,a1),mul(a0,a2)),b3))
    pad=add(sub(mul(a2,mul(n0,n0)),mul(a1,mul(n0,n1))),mul(a0,mul(n1,n1)))
    R=whole_quotient(whole_quotient(pad,a2sq,nonzero),Fx,nonzero)
    return A,B,R

def marked(F,a,x,dat,which,val):
    y,V,K,W2,N2,*_=dat
    zs=[val(1),y]
    ratios=[val(1),V]
    if which<2:
        s=zs[which];s0=zs[1-which]
        t=a/s
        g0=at(F,t*s0)/ratios[1-which]
        A=scale([v*t**j for j,v in enumerate(F)],x-s0)
        B=scale([0,0]+mul(W2,[x,-1]),g0)
        C=scale([0,0]+mul(N2,[-s0,1]),at(F,t*x)/K)
        # The earlier exterior s0 and the carrier x are both exact old roots.
        return divlin(divlin(sub(sub(A,B),C),s0),x)
    # Fourth exterior marked, t=a/u and clear u^5.
    Fx=[v*x**j for j,v in enumerate(F)]
    Fy=[v*y**j/V for j,v in enumerate(F)]
    Hx=add(F,scale(sub(Fy,F),(x-1)/(y-1)))
    body=mul(N2,[v*a**j for j,v in enumerate(Fx)][::-1])
    rest=scale(mul(W2,[v*a**j for j,v in enumerate(Hx)][::-1]),K)
    return sub(body,rest)

def fifth(x,u,dat,val,nonzero):
    y,V,K,W2,N2,p4,J4x,E,k,C=dat
    assert all(nonzero(v) for v in (u,u-1,u-x,u-y,at(W2,u),at(N2,u),E))
    VU=u*u*at(W2,u)
    psi=interp([val(1),x,y],[at(J4x,1)/E,at(N2,u)/at(W2,u),at(J4x,y)/(E*V)])
    chi2=add(psi,[u*k*x,-u*k])
    J5=I(mul(p4,[-u,val(1)]))
    return VU,chi2,J5,[at(g,u) for g in C]

def strict_read(F,t,a,x,u,w,VU,chi2,J5,dat,which):
    y,V,K,W2,N2,p4,J4x,E,k,C=dat
    zz=[1,y,u]
    ratios=[1,V,VU]
    i,j=[l for l in range(3) if l!=which][:2]
    zi,zj=zz[i],zz[j]
    Hi,Hj=at(F,t*zi)/ratios[i],at(F,t*zj)/ratios[j]
    return at(J5,w)*(Hi*(zj-w)+Hj*(w-zi))-E*at(chi2,w)*at(F,t*w)*(zj-zi)
