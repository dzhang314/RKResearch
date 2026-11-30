"""The new earlier true defect H=h6/F, with H² intended to be physically paid."""
from pathlib import Path
from math import prod
import sys
here=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(here/'erk12-beta-off-reference-virtual-b6'))
from early import *
from scalar import bracket,ibro
RAD=list(map(QF,['-1/77','5/22','-40/33','30/11','-30/11','1']))
refs0=[bracket(RAD,QF(a,1000),QF(b,1000),300)
       for a,b in [(98,99),(304,305),(562,563),(801,803),(960,961)]]
def int0(a):
    return [0]+[QF(v,i+1)if isinstance(v,int)else v/(i+1)for i,v in enumerate(a)]

def approx(x):
    return fq_m((x.lo+x.hi)/2)
def gate(vals,C,eb,F0,deep=False):
    x,y,b=vals;e=C(eb)
    h=[0]+list(map(C,RAD));F=[C(k)for k in F0]
    H=lambda u:ev(h,u)/ev(F,u)
    Zv=nod([0,e,x,y])
    L=[C(0)]*4
    for a,other in [(x,y),(y,x)]:
        u=nod([0,e,other]);L=add(L,xy(u,H(a)/ev(u,a)))
    # These triples give f+eta H with all first ten effective values zero.
    f=[Zv,[0]+Zv,xy(L,-1)]
    et=[0,0,1]
    E=[ev(int0(g),e)for g in f]
    def gauge(g):
        p=int0(g)
        a0,a1=-ev(p,x)/H(x),-ev(p,y)/H(y)
        r=(a1-a0)/(y-x)
        return add(mul(F,p),mul(h,[a0-r*x,r]))
    P=list(map(gauge,f));T=[ev(v,b)for v in P]
    U=mul(nod([0,0,e]),[21*e*e/180,-59*e/180,C(QF(36,180))])
    V=mul(nod([0,0,e]),[0,-2*e/90,C(QF(3,90))])
    J=add(xy(U,ev(deriv(V),x)),xy(V,-ev(deriv(U),x)))
    ingress=H(x)*ev(J,y)-H(y)*ev(J,x)
    S=[ingress,E[1]*T[0]-E[0]*T[1],E[1]*T[2]-E[2]*T[1]]
    if not deep:return S
    gg=[ev(t,b)+s*H(b)for t,s in zip(f,et,strict=True)]
    cv=cross(E,gg)
    prim=add(add(xy(P[0],cv[0]),xy(P[1],cv[1])),xy(P[2],cv[2]))
    Q,rest=pdiv(prim,mul(Zv,[-b,1]))
    return dict(x=x,y=y,b=b,e=e,H=H,F=F,h=h,f=f,et=et,E=E,G=gauge,P=P,Q=Q,
                J=J,record=rest,cv=cv,defect0=ev(J,x))
