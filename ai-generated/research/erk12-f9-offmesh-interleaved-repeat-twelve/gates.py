"""Six genuine equations, in root coordinates, for the completed cubic-mesh chart."""
from fractions import Fraction as F
from math import prod
from model import nd,ev,solve,mul,I,cardinal
J=(
    (1,), (-2,4), (3,-15,15), (-4,36,-84,56), (5,-70,280,-420,210),
    (-6,120,-720,1800,-1980,792),
)
def integ(p):return ev(I(p),1)
def scale(p,z):return [z*x for x in p]
def dd(p,a,b):
    v=w=0
    for z in reversed(p):
        v=v*a+w
        w=w*b+z
    return v
def fit(x,y,C):
    def z(i):
        e=nd(x[:i]+x[i+1:])
        return scale(e,y[i]/ev(e,x[i]))
    return list(map(sum,zip(*(z(i)for i in range(len(x))),strict=True)))
def core(U,o,a,C,guard=lambda x:None):
    tau,s,t,r,x=U[:5]
    k=(1+a)/2;rho=1-a
    Z,O=C(0),C(1)
    bb=4*s*t-6*s-3*t*t+4*t
    M=lambda z:s*t+(s*t-2*s-t*t+t)*z
    for z in (tau,s,s-1,t,t-1,t-s,t-2,t-2*s,r,r-1,r-s,r-t,x,x-1,x-s,x-t,x-r,bb,M(r),M(x),a-1,k-1):
        guard(z)
    dn=lambda y:y*y*(2*s-t)*(y-t)/(2*M(y))
    ds=s*(2*s-t)/(2*(t-2));do=t*t*(2*s-t)/(2*bb)
    dr,dx=dn(r),dn(x)
    p=[Z]+list(U[5:])
    T=[tau,s*tau,t*tau,r*tau,x*tau]+[p[j]for j in o]+[k,O]
    for i,v in enumerate(T):
        for w in T[:i]:guard(v-w)
        guard(v-a)
    g,lam=cardinal(T)
    G=[s*(w-a)for s,w in zip(g,T,strict=True)]
    for p in G:guard(p)
    G0=G[0]
    GG=G[:]
    G=[z/G0 for z in G]
    Y=[w/tau for w in T[:9]]
    slope=(G[1]*ds+O/2)/(s-1)
    guard(slope)
    D=lambda y:-O/2+(y-1)*slope
    Ymu=1+O/(2*slope);mu=tau*Ymu
    for z in (D(t),D(r),D(x)):guard(z)
    mr=D(r)-G[3]*dr;mx=D(x)-G[4]*dx
    d=[D(y)/z for y,z in zip(Y,G[:9],strict=True)]
    mismatch=1-do/d[2];guard(mismatch)
    b=T[2]
    N=lambda y,d:(y-t)*d-y*(y-t)*(2*y-t)/(2*(t-2))
    F4=lambda y:y*(y-1)*(y-s)*(y-t)
    g=lambda y:2*(t-2)*M(y)/(t*t)
    def img(y,w):
        n=N(y,w)
        return [F4(y)-g(r)*n,(y-r)*n]
    g1,g2=img(x,d[4]),img(Y[5],d[5])
    rank=g1[0]*g2[1]-g1[1]*g2[0]
    guard(rank)
    # Uniformly scaled actual fifth primitive C*= integral of Y^2(Y-t)^2.
    Co=[Z,Z,Z,t*t/(3*tau**3),-t/(2*tau**4),1/(5*tau**5)]
    Ct=ev(Co,b);guard(Ct)
    nod=nd(T)
    gate=integ(mul(mul(nd(T[6:]),[-a,O]),Co))
    C5=fit(T[:5],[G[j]*ev(Co,T[j])for j in range(5)],C)
    Pmu=ev(C5,mu);guard(Pmu)
    dk=dd(C5,mu,b)*tau
    Jac=lambda j,v:ev(J[j],v)
    def d_q(j):
        e=fit(T[:9],[G[i]*T[i]*Jac(j,T[i])for i in range(9)],C)
        return dd(e,mu,b)*tau
    Rsrc=[-(Ct*d_q(j)-b*Jac(j,b)*dk)*C(F((2*j+3)*(j+2),j+1))for j in range(5)]
    S0=lambda v:sum(z*Jac(i,v)for i,z in enumerate(Rsrc))
    sigma=(Ymu-t+do*G[2]/slope)/Pmu
    guard(sigma)
    S=lambda z:sigma*S0(z)
    J0=lambda z:(1-z)**2*(z-a)**2/2
    PP=lambda z:2*(1-z)*(a-z)*(k-z)
    Jx=lambda z:PP(z)**2/(3*rho*rho)
    guard(Jac(5,k))
    U0=lambda z:J0(z)-J0(k)*(z-1)*Jac(5,z)/((k-1)*Jac(5,k))
    def R(z,i):
        f=prod(mu-c for j,c in enumerate(T[:9])if j not in (i,2))
        return (z-1)*(S(z)-S(k)*Jac(5,z)/Jac(5,k))-Ct*sigma*tau*(z-a)*(z-k)*(z-1)*f/G0
    v,w=T[7:9]
    rv,rw=R(v,7),R(w,8);guard(rw)
    ratio=lambda z:(2*(1-z)/rho-1)**2
    guard(ratio(v)-ratio(w))
    ar=lambda z:Jx(z)-(ratio(w)-O/3)*U0(z)
    return [integ(nod),mr,mx,gate,S0(a),ar(v)*rw-ar(w)*rv],dict(T=T,rank=rank,mass=lam,GG=GG,gamma=G,d=d,mu=mu,
                 Pmu=Pmu,nu=mismatch*Ct/Pmu,rw=rw,sigma=sigma,rho=rho,dc=do,dr=dr,dx=dx,v=v,w=w,
                 rc=[rv,rw],s_a=S(a),ratio_difference=ratio(v)-ratio(w))
