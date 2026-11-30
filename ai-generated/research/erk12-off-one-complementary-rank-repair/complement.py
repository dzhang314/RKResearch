"""Complementary true low-row architecture, without numerical root search."""
from pathlib import Path
from math import comb,prod
import sys
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/'erk12-beta-off-reference-virtual-b6'))
from early import I,AD,QF,ev,add,mul,xy,nod,dot,deriv,mp,int0,pdiv
from scalar import bracket
from physical import solve_rect,contains0,mid
from hole import shape,catalog,size,rows,weights,T5,T6

def integral(p):
    return sum(v/(i+1)for i,v in enumerate(p))

D=[-6,105,-560,1260,-1260,462]
DEN=[132,33,11,11,2]
NUM=[
    [21,-280,1260,-2520,2310,-792],
    [-70,1050,-5040,10500,-9900,3465],
    [105,-1680,8400,-18000,17325,-6160],
    [-210,3500,-18000,39375,-38500,13860],
    [35,-600,3150,-7000,6930,-2520],
]

def jq(e):
    d=ev(D,e)
    j=[ev(p,e)/(u*d)for p,u in zip(NUM,DEN,strict=True)]+[e*0+1]
    return j

def what(h):
    return [sum(h[i+k+1]/(k+1)for k in range(len(h)-1-i))for i in range(len(h)-1)]

def rem(h,j):
    return pdiv(h,j)[1]

EE=QF(2,5)

def gate(d,k,C,full=False):
    e=C(EE);x=e/2
    j=jq(e);R=[C(0),-e,C(1)];h=mul(R,j);w=what(h)
    v=[sum(comb(m,i)*j[m]*d**(m-i)for m in range(i,6))/(i-k)for i in range(6)]
    E=ev(v,1-d)
    P=[C(0)]*6
    for i,a in enumerate(v):
        P=add(P,xy(nod([d]*i),a))
    Y=mul(mul(R,P),[-x,1])
    a,b,c,g=[integral([0]*j0+Y)for j0 in range(4)]
    D=b*b-a*c;S0=-b*c+a*g+e*D
    if not full:return E,S0
    v0=(c*c-b*g)/D
    # Under exact S0=0 the quadratic has the indicated complementary pair.
    dd=e*e-4*v0
    s=dd.sqrt()if isinstance(dd,I)else mp.sqrt(dd)
    y,z=(e-s)/2,(e+s)/2
    T2=[v0,-e,C(1)]
    T3=mul(T2,[-x,1])
    F=rem(mul(mul(P,w),T3),j)
    f=xy(F[:3],1/F[2])
    return dict(x=x,y=y,z=z,e=e,d=d,k=k,D=D,P=P,J=j,H=h,W=w,rawF=F,F=f,T2=T2,
                E=E,S0=S0,disc=dd)

