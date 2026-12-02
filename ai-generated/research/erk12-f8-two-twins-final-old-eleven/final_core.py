"""Exact scalar equations for the final-matched old a and rank-one quartic head."""
from deficient_core import G,ev,mul,lag
from math import prod

def nd(c):
    q=[1]
    for x in c:q=mul(q,[-x,1])
    return q
def ip(P,one):
    return [0*one]+[one*v/(i+1)for i,v in enumerate(P)]
def dv(P,x):
    R=[P[-1]]
    for j in range(len(P)-2,0,-1):
        R.append(P[j]+x*R[-1])
    return R[::-1]
def polsub(P,Q):
    return [(P[j] if j<len(P)else 0)-(Q[j]if j<len(Q)else 0)for j in range(max(len(P),len(Q)))]

def data(F,u,r,p,sqrt,args=None):
    s,alpha,beta,chi=(F(33,50),F(-4,11),F(-24,25),F(1,30))if args is None else args
    z,o=F(0),F(1)
    N=lag([o,s],[o,alpha*chi])
    y0=[o,s,u];m0=[o,alpha,beta]
    U=ip([z]+nd(y0),o)
    V=ip([z]+lag(y0,[ev(N,y)/(v*y)for y,v in zip(y0,m0)]),o)
    U2,V2=[lag(y0,[v*ev(P,y)for y,v in zip(y0,m0)])for P in (U,V)]
    P=polsub(mul(U,V2),mul(V,U2))
    zeroes=[]
    for a in (z,z,*y0):
        zeroes.append(ev(P,a))
        P=dv(P,a)
    t=(-P[1]+sqrt(P[1]*P[1]-4*P[0]*P[2]))/(2*P[2])
    g=ev(U2,t)/ev(U,t)
    t2=g*ev(V,t)-ev(V2,t)
    y1=[*y0,t];m1=[*m0,g]
    PR=[z]+lag(y1,[ev(N,y)/(v*y)for y,v in zip(y1,m1)])
    IR=ip(PR,o)
    C2=lag(y0,[v*ev(IR,x)for x,v in zip(y0,m0)])
    d=ev(C2,r)/ev(IR,r)
    y2=[*y1,r];m2=[*m1,d]
    coeff=[v/prod(x-y for j,y in enumerate(y2)if j!=i)for i,(x,v)in enumerate(zip(y2,m2))]
    A=[sum(v*ev(q,p*y)for v,y in zip(coeff,y2))for q in G]
    W=[z]*4
    for j in range(4):
        for i,v in enumerate(G[j]):
            W[i]-=(2*j+3)*(j+1)*(j+2)*A[j]*v
    W=[v/W[-1]for v in W]
    ali=ev(PR,r)-ev(N,r)/d
    return A[4:],dict(s=s,chi=chi,t=t,labels=y2,ratios=m2,W=W,alias=ali,zeroes=[*zeroes,t2],
                      oldt=g*ev(IR,t)-ev(C2,t),P=P)
