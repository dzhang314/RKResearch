"""Actual mixed late pullback. Independent of the canonical head parameter."""
from math import prod
from itertools import permutations
from lift3 import mesh,ar

def read(p,u,t,r,roots,Q,pivot=(1,2),triple=None):
    _,d=mesh(p,u,t,r,Q,pivot,True)
    mul,pi,nd,ev,ip,J,_=ar(Q)
    o,z=Q(1),Q(0)
    c=[*d['Y'][:6],*roots]
    N=[*c,z,o]
    g=[J(nd(y for k,y in enumerate(N) if k!=i))for i in range(9)]
    v0,v1=-g[0]/(24*(1-p)),g[1]/(96*(1-p/2))
    xi=p*(v0/2-v1)/(v0-v1)
    zr=xi/p;tau=o/p
    E3=lambda q:prod(q-v for v in (o,o/2,u))
    beta=d['eta']/E3(t)
    sratio = E3(zr)*(zr-t)*beta / (E3(tau)*((zr-t)*beta-(tau-zr)))
    Qd=[prod(y-w for j,w in enumerate(c)if i!=j)for i,y in enumerate(c)]
    U=[[sum(y**(i+j)/(y*qd*co)for y,qd,co in zip(c,Qd,g))for j in range(4)]+[sratio-xi**i]for i in range(4)]
    for j in range(4):
        div=U[j][j]
        U[j]=[v/div for v in U[j]]
        for i in range(4):
            if i!=j:
                v=U[i][j]
                U[i]=[a-v*b for a,b in zip(U[i],U[j])]
    W3=[r[-1]for r in U]
    ss=[ev(W3,y)*(y-1)/b for y,b in zip(c,g)]
    X=[1-y for y in c]
    G=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
    QH=lambda x:[x**(k+3)/(k+3)-x**(k+2)/(k+2)+x*G(x)/((k+2)*(k+3))for k in range(4)]
    allH=[QH(x)for x in X]
    opts=[triple]if triple is not None else list(permutations(range(5,9),3))
    out=[]
    for i,j,l in opts:
        a,b=X[j],X[l]
        cv=lambda ix:[allH[ix][k+2]-(a+b)*allH[ix][k+1]+a*b*allH[ix][k]for k in range(2)]
        i0,j0,l0=cv(i),cv(j),cv(l)
        dt=lambda u,v:u[0]*v[1]-u[1]*v[0]
        c0,c1,c2=ss[l]*dt(j0,i0),-ss[i]*dt(j0,l0),-ss[j]*dt(l0,i0)
        out.append((sum((c0,c1,c2)),(c0,c1,c2)))
    return out,dict(q3=d['q3'],co=g,mix=ss,root=xi,mesh=c,forward=allH,ratio=sratio)
