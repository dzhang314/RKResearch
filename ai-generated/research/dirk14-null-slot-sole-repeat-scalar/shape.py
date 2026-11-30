"""Exact algebraic singleton template before the sole opposing repeat."""
import sys
from pathlib import Path
from types import SimpleNamespace

RESEARCH=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(RESEARCH/"dirk14-null-slot-sole-repeat"))
from head import lift,forced
from circuit import B,D,I,Z,X,P,dp,fit,guard,hull,rat,solve
from chart import qb
from sympy import Poly as SPoly
from sympy import symbols,jacobi,Rational as Q


def pick(a,b,c,i):
    lo,hi=qb(a,b,c,-1),qb(a,b,c,1)
    guard(lo-hi)
    if lo.v>hi.v:
        lo,hi=hi,lo
    return (lo,hi)[i]


def shape(k,L,w,bs=(0,0,0)):
    dn=1-4*k+k*k
    z=-k*(1+k)/dn
    Y=[I,k,z]
    H=[I,-k**3*(2-k)/(1-2*k),
       -k**3*(1+k)**2*(2-k)*(5-14*k+5*k*k)/dn**4]
    for i,t in enumerate([Z,*Y,L,w]):
        for p in [Z,*Y,L,w][:i]:
            guard(t-p)
    M4=X*hull(Y)
    p0=X*fit(Y,[h/u for h,u in zip(H,Y)])
    pJ,MJ=p0.J(),M4.J()
    V0=fit(Y[:2],[pJ(u)/h for u,h in zip(Y[:2],H[:2])])
    V1=fit(Y[:2],[MJ(u)/h for u,h in zip(Y[:2],H[:2])])
    e=pick(-M4(L)*V1(L),MJ(L)-p0(L)*V1(L)-M4(L)*V0(L),pJ(L)-p0(L)*V0(L),bs[0])
    p=p0+e*M4
    Y.append(L);H.append(p(L))
    K=(X-L)*M4
    U=V0+e*V1
    W=fit(Y,[(X*p).J()(z)/h for z,h in zip(Y,H)])
    a0=(p.J()-p*U).quo(K,True).cut(0)[0]
    guard(a0)
    A=X*U-W
    D0=((X*p).J()-p*W).quo(K,True)-X*a0
    ff=(a0*A+D0*U).cut(3).quo(X,True).cut(2)
    v=pick(ff[2],ff[1],ff[0],bs[1])
    guard(v*K(v)*A(v)*(v-w))
    e5=-D0(v)/A(v)
    h5=p(v)+e5*K(v)
    guard(h5)
    Y.append(v);H.append(h5)
    p0=p+e5*K
    p1=X*p+(e5*v)*K
    hQ=fit(Y[:4],[p0.J()(q)/h for q,h in zip(Y[:4],H[:4])])
    hR=fit(Y[:4],[p1.J()(q)/h for q,h in zip(Y[:4],H[:4])])
    assert 0 in (hQ(v)*h5-p0.J()(v)).v
    assert 0 in (hR(v)*h5-p1.J()(v)).v
    A0,A1=hQ(w),hR(w)
    e0,e1=p0(w),p1(w)
    j0,j1=p0.J()(w),p1.J()(w)
    hw=pick(w*A0-A1,-A0*e1-w*j0+A1*e0+j1,j0*e1-j1*e0,bs[2])
    guard(hw*(hw-e0))
    Y.append(w);H.append(hw)
    return SimpleNamespace(Y=Y,H=H,p0=p0,p1=p1,hQ=hQ,hR=hR)


def literal(S):
    Y=[Z,*S.Y];H=[Z,*S.H]
    rows=[[Z],[I/2,I/2]]
    ylo=lambda j:([t**j for t in Y])
    for i in (2,3,4,5):
        y,h=Y[i],H[i]
        vals=[y,y*y/2,y**3/3+h/6,y**4/4+h/4,
              y**5/5+(h*P0(y) if i>=4 else Z),y**6/6+(h*C(y) if i>=5 else Z)]
        rows.append(solve([ylo(j)[:i+1]for j in range(i+1)],vals[:i+1]))
        if i==3:
            P0=fit(Y[1:3],[(dp(rows[j],ylo(4))-Y[j]**5/5)/H[j]for j in (1,2)])
        if i==4:
            C=fit(Y[1:5],[(dp(rows[j],ylo(5))-Y[j]**6/6)/H[j]for j in range(1,5)])
            R=fit(Y[1:5],[dp(rows[j],[t*h for t,h in zip(Y,H)])/H[j]for j in range(1,5)])
            Q0=fit(Y[1:3],[dp(rows[j],H)/H[j]for j in (1,2)])
    w,h=Y[-1],H[-1]
    d=(h*S.hQ(w)-S.p0.J()(w))/(h-S.p0(w))
    vals=[w,w*w/2,w**3/3+h/6,w**4/4+h/4,w**5/5+h*P0(w),w**6/6+h*C(w)]
    rows.append(solve([ylo(j)[:-1]for j in range(6)],[v-d*w**j for j,v in enumerate(vals)])+[d])
    for row,y,h in zip(rows,Y,H):
        vals=[y,y*y/2,y**3/3+h/6,y**4/4+h/4,y**5/5+h*P0(y),y**6/6+h*C(y),h*Q0(y),h*R(y)]
        feat=[ylo(j)for j in range(6)]+[H,[v*h for v,h in zip(Y,H)]]
        assert all(0 in (dp(row,f)-t).v for f,t in zip(feat,vals))
    return SimpleNamespace(y=Y,q=[h/6 for h in H],A=rows)


u=symbols("X")
def rational(q):
    x=Q(q)
    return rat(x.p,x.q)
J=[P([rational(v)for v in reversed(SPoly(jacobi(i,1,1,2*u-1),u).all_coeffs())])for i in range(8)]
Jnorm=lambda i:rat(i+1,(2*i+3)*(i+2))

def positive_density(S,xi,nb=6):
    # The first nb actual contacts, in relative singleton height units.
    Y,H=S.Y[:nb],S.H[:nb]
    E=[t/(h*__prod(t-u for j,u in enumerate(Y) if j!=i))
       for i,(t,h) in enumerate(zip(Y,H))]
    mm=[dp(E,[P(xi*t)for t in Y]) for P in J[:nb+1]]
    R=sum((J[i]*(mm[i]/Jnorm(i))for i in range(12-nb)),P([Z]))
    gamma=-1/R[11-nb]
    return -R*gamma,gamma,mm[12-nb:]


def __prod(xs):
    rr=I
    for x in xs:
        rr=rr*x
    return rr
