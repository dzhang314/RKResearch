"""True original fifth compatibility after s,t,w,0: rational scalar/cubic reduction."""
from fractions import Fraction as Fr
from math import prod
from itertools import combinations
from after3_util import *

FRONT=(Fr(1,6),Fr(1,5),Fr(1,4),Fr(-1,6),Fr(604,765))
FC=(Fr(1,2),Fr(3,4),Fr(1),Fr(27,8),Fr(-28))

def quotient(p,x,Q):
    Z=Q(0)
    a=[Z]*(len(p)-1)
    a[-1]=p[-1]
    for k in range(len(a)-2,-1,-1):a[k]=p[k+1]+x*a[k+1]
    return a

def low_front(P,Q,G,check=lambda _:None):
    s,t,w,d,gw=P
    O,Z=Q(1),Q(0)
    ds=s*s/2+d
    E=lambda x:2*d/3+(ds-s**3/3-2*d/3)*(x-1)/(s-1)
    F=lambda x:-ds*(x-1)/(2*(s-1))
    B=(d/s+O/2)/(s-1);A=-O/2-B
    H=A*t*t/2+B*t**3/3
    G(H)
    gt=(F(t)-A*d-B*E(t))/H
    G(gt);G(gw)
    q=[O,gt,gw];Y=[s,t,w];C=[O]+Y
    D=[-O/2]+[d/r for r in q]
    fr=[[x**j for x in C]for j in range(1,4)]+[D,[x*v for x,v in zip(C,D)]]
    v=[[ds]]
    targets=lambda y,g:[y*y/2+d/g,y**3/3+E(y)/g,F(y)/g]
    for i in (1,2):
        n=i+1
        y=Y[i];u=targets(y,q[i])
        rows=[fr[k][:n]for k in (0,1,3)]
        rr=solve(rows[:n],u[:n],Q,G)
        for a,b in zip(rows[n:],u[n:]):check(dot(a,rr,Z)-b)
        v.append(rr)
    ph=linterp(Y,[q[i]*(dot(fr[2],r,Z)-y**4/4)for i,(r,y) in enumerate(zip(v,Y))],Q,G)
    pr=linterp(Y,[q[i]*dot(fr[4],r,Z)for i,r in enumerate(v)],Q,G)
    zread=-O/4+ev(ph,O,Z)/(2*d);G(zread)
    return Y,d,q,E,F,ph,pr,v,zread

def core(xx,Q,G,front=None,contact=None,complete=False,check=lambda _:None,info=False):
    a,x1,x2,x3=xx
    O,Z=Q(1),Q(0)
    early,d,gg,E,F,GP,HP,L,zread=low_front(tuple(map(Q,FRONT))if front is None else front,Q,G,check)
    G(a);G(O-a)
    s,t,w=early
    knots=[a*y for y in early]
    base=[Z,O]+knots+[a,x1,x2]
    K=nodal(base,Q)
    # Solve the exact remaining monic cubic in T from physical bare integrals.
    K0,K1,K2=[quotient(K,r,Q) for r in knots]
    cols=[[integ([Z]*j+p,Q)for j in range(4)]for p in (K,K0,K1,K2)]
    M=[cols[0]]+[[c-gg[i]*v for c,v in zip(cols[i+1],cols[1])]for i in (1,2)]
    pp=solve([v[:3]for v in M],[-v[3]for v in M],Q,G)+[O]
    res=[ev(pp,x3,Z)]
    other=quotient(pp,x3,Q)
    # Need the full residual-tested cubic to define the exact remaining-site
    # cardinal integrals off the certified root. Off-shell at x3 use synthetic
    # quotient; its remainder is the separate first equation.
    Nod=mul(K,pp,Z)
    nod=quotient(Nod,O,Q)
    T=knots+[Z,x1,x2,x3]
    g=[integ(quotient(Nod,t0,Q),Q)for t0 in T]
    for r in g:G(r)
    G(g[0])
    q=[r/g[0]for r in g]
    for r,v in zip(q,gg):check(r-v)
    Y=[t0/a for t0 in T]
    C=[O]+Y
    D=[-O/2]+[d/r for r in q]
    pre=[[u**k for u in C]for k in (1,2,3)]+[D,[u*v for u,v in zip(C,D)]]+[[u**4 for u in C],[u*u*v for u,v in zip(C,D)],[O]+[Z]*len(T)]
    targets=lambda y,r:[y*y/2+d/r,y**3/3+E(y)/r,y**4/4+ev(GP,y,Z)/r,F(y)/r,ev(HP,y,Z)/r]
    v=solve([p[:4]for p in pre[:4]],targets(Z,q[3])[:4],Q,G)
    # This actual origin compatibility is identically zero at the fixed
    # rational front, but is separately required when the front varies.
    u0=dot(pre[4],v,Z)-targets(Z,q[3])[4]
    L.append(v)
    if front is None:check(u0)
    v=solve([p[:5]for p in pre[:5]],targets(Y[4],q[4]),Q,G)
    L.append(v)
    c1,c2,c3,m2,m3=tuple(map(Q,FC))if contact is None else contact
    c=[c1,c2,c3];m=[O,m2,m3]
    weights=[u/(v*prod((u-t0 for j,t0 in enumerate(c)if i!=j),start=O))for i,(u,v) in enumerate(zip(c,m))]
    chi=lambda tt:10**7*sum((r*ev(quotient(nod,tt,Q),O-u,Z)for r,u in zip(weights,c)),Z)
    YQ=lambda tt:[(tt/a)**j for j in range(4)]+[chi(tt)]
    aQ=[YQ(t0)for t0 in T]
    newpre=pre[5:]
    cofs=[]
    for P,n in zip(newpre,(5,0,0)):
        rhs=[r*(dot(P,v,Z)-(y**n/n if n else Z))for v,r,y in zip(L,q,Y)]
        cofs.append(solve(aQ[:5],rhs,Q,G))
    nrows=[6,7]
    def target(i):
        y=Y[i];r=q[i]
        return targets(y,r)+[y**5/5+dot(aQ[i],cofs[0],Z)/r,dot(aQ[i],cofs[1],Z)/r,dot(aQ[i],cofs[2],Z)/r]
    assert len(L)==5
    for i,n in zip((5,6),nrows):
        b=target(i)
        v=solve([row[:n]for row in pre[:n]],b[:n],Q,G)
        res += [q[i]*(dot(row,v,Z)-vv)for row,vv in zip(pre[n:],b[n:])]
        L.append(v)
    data=dict(K=K,Nod=Nod,pp=pp,other=other,Zread=zread,first=T,L=L,cofs=cofs,d=d,u0=u0,aQ=aQ,
              delay=pre,g=g,YY=Y,q=q,X=(c,m),a=a)
    if complete:
        # Either order of the two untouched remaining cubic roots. A separate
        # caller supplies their certified enclosures and chooses chronology.
        assert len(complete)==2
        for t0 in complete:
            check(ev(pp,t0,Z))
        TT=T+list(complete)+[a,O]
        for p,r in combinations(TT,2):G(p-r)
        g=[integ(quotient(Nod,p,Q),Q)for p in TT]
        mass=[r/ev(quotient(Nod,p,Q),p,Z)for p,r in zip(TT,g)]
        for r in g:G(r)
        for r in mass:G(r)
        for j in range(12):check(dot(mass,[t0**j for t0 in TT],Z)-O/(j+1))
        q.extend([r/g[0]for r in g[7:10]])
        for t0 in TT[7:10]:
            y=t0/a
            aQ.append(YQ(t0))
            i=len(Y);Y.append(y)
            b=target(i)
            v=solve([row[:8]for row in pre],b,Q,G)
            L.append(v)
        data.update(mass=mass,TT=TT,bare=g)
    return (res,data)if info or complete else res
