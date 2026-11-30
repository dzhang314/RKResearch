"""Rational grade-7..10 moment systems. Arithmetic works over exact boxes."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-beta-onset-six-two-endpoint'))
from arith import *
from math import comb


J=tuple(map(Q,['-1/132','5/33','-10/11','25/11','-5/2','1']))
x0=Q(1,4);e0=Q(1,2)

def trim(p,z):
    """Quotient by X-z. The analytically guaranteed low remainder is not used."""
    w=list(reversed(p));m=len(w)-1
    for i in range(m):w[i+1]+=z*w[i]
    return list(reversed(w[:m]))

def rho(z):return abs(z)
def linear(A,b,rho0=rho):
    A=[list(v)+[w]for v,w in zip(A,b,strict=True)];n=len(A)
    pv=[]
    for j in range(n):
        k=max(range(j,n),key=lambda i:rho0(A[i][j]))
        A[k],A[j]=A[j],A[k]
        v=A[j][j];pv.append(v)
        A[j]=[w/v for w in A[j]]
        for k in range(j+1,n):
            u=A[k][j]
            A[k]=[a-u*b for a,b in zip(A[k],A[j],strict=True)]
    ret=[0]*n
    for j in reversed(range(n)):ret[j]=A[j][-1]-sum(A[j][k]*ret[k]for k in range(j+1,n))
    return ret,pv

def fixed_pole(y,d,C):
    x,e=C(x0),C(e0)
    k0=[C(0),*map(C,J)]
    R0=nod([C(0),C(0),e,e]);R1=mul(R0,[C(0),-e,1])
    P=add(xy(R0,ev(deriv(R1),y)),xy(R1,-ev(deriv(R0),y)))
    L=lambda z:ev(P,z)/ev(k0,z)
    u,v,w=L(d),(y-d)*L(x)/(y-x),(d-x)*L(y)/(y-x)
    div=u-v-w
    return (d*u-x*v-y*w)/div,[div,ev(deriv(P),d)]

def weights(p,C):
    k=[C(0),*map(C,J)];h=mul(k,[C(-1),C(1)])
    hq=trim(h,p)
    inv=-sum(v/(j+1)for j,v in enumerate(hq))/ev(h,p)
    # All eta(X^j) with j<=11 are continuous; that at 12 is not.
    a=[inv]
    eta12=C(Q(1,13))-sum(v/(j+6)for j,v in enumerate(h))
    for j in range(13):a.append((C(Q(1,j+1))if j<12 else eta12)+p*a[-1])
    w=[a-b for a,b in zip(a[:-1],a[1:],strict=True)]
    return a,w,h,eta12

def setup(y,z,C,rho0=rho,extended=False):
    d,s,r,t,u=z;one=C(1);zero=C(0);x=C(x0);e=C(e0)
    pole,ph=fixed_pole(y,d,C);am,wm,h,eta12=weights(pole,C)
    def psi(a):
        assert len(a)<=len(wm)
        return sum(v*w for v,w in zip(a,wm))
    def Td(j):return mul([one,-one],[C(Q(l+1,(j+1)*(j+2)))for l in range(j+1)])
    T=[Td(j)for j in range(4)]
    Z=nod([zero,e,x,y,d]);J4=trim(list(map(C,J)),e)
    def calc(V,r,k):
        M=[[psi([zero]*(i+j)+V)for j in range(r)]for i in range(r)]
        z=[linear(M,[psi([zero]*i+mul(t,V))for t in T[:r]],rho0)for i in range(k)]
        return [v for v,p in z],z[0][1]
    Q7,pv7=calc(Z,4,3)
    Q7=[add(p,xy(J4,-ev(p,s)/ev(J4,s)))for p in Q7]
    U=trim(add(Q7[1],xy(Q7[0],-s)),s)
    V=trim(add(Q7[2],xy(Q7[1],-s)),s)
    W=trim(trim(add(Q7[2],add(xy(Q7[1],-s-r),xy(Q7[0],s*r))),s),r)
    Z8=mul(Z,nod([s,r,t]))
    Q8,pv8=calc(Z8,3,2)
    res=[ev(U,r),ev(V,r),ev(W,t),ev(Q8[0],u),ev(Q8[1],u)]
    if not extended:return res
    q7_0=Q7[0];q7_1=add(Q7[1],xy(Q7[0],-s));q7_2=add(Q7[2],add(xy(Q7[1],-s-r),xy(Q7[0],s*r)))
    assert len(q7_2)==5
    P=add(Q8[1],xy(Q8[0],-u))
    hh=trim(P,u);v=-hh[0]/hh[1]
    common=[
        (7,[s,r,t],[Z,mul(Z,[-s,one]),mul(Z,nod([s,r]))],
         [mul(Z,p)for p in [q7_0,q7_1,q7_2]]),
        (8,[u,v],[Z8,mul(Z8,[-u,one])],[mul(Z8,Q8[0]),mul(Z8,P)])
    ]
    mm=[*ph,*pv7,*pv8,ev(J4,s),hh[1]]
    return dict(res=res,pole=pole,mom=am,eta12=eta12,guards=mm,layout=[s,r,t,u,v],
                classes=common,y=y,d=d,hh=hh)
