"""Projective six-node quartic gate, with no division by the prospective supported r cofactor."""
from math import prod
from general import mesh
from lift3 import ar

def first(p,a,s,u,t,r,roots,Q,k=5):
    mul,pi,nd,ev,ip,J,_=ar(Q)
    o,z=Q(1),Q(0)
    F,d=mesh(p,a,s,u,t,r,Q,full=True)
    S=d["d"]; L=S["L"]; dp,ds,du=S["frames"]
    c=[*d["Y"][:6],*roots];N=c+[z,o]
    # Just the true first 5 cofactors, no divisions by r or any late masses.
    g=[J(nd(y for j,y in enumerate(N)if j!=i))for i in range(5)]
    vp=g[0]*dp/(1-p)
    vs=g[1]*ds/(1-p*s)
    B=lambda y:vp*(y-s)/(1-s)+vs*(y-1)/(s-1)
    q=S["q"]
    mt=[ev(q[0],t),ev(q[1],t)+4*L(t)/d["v_t"],ev(q[2],t)-(1-p*t)/d["v_t"]]
    y=r/p
    mr=[g[4]*ev(q[0],y),g[4]*ev(q[1],y)+4*L(y)*B(y),g[4]*ev(q[2],y)-(1-r)*B(y)]
    piv=[mt[1]*mr[2]-mt[2]*mr[1],mt[2]*mr[0]-mt[0]*mr[2],mt[0]*mr[1]-mt[1]*mr[0]]
    qs=[sum(a*b for a,b in zip(piv,w))for w in zip(q[0],q[1],q[2]+[z])]
    tails=nd([z,o]+[x for i,x in enumerate(c)if i>=5 and i!=k])
    P=mul([v/p**i for i,v in enumerate(ip(qs))],tails)
    val=J(P)
    return [*F,*(ev(d["q3"],a)for a in roots),val], dict(g=g,piv=piv,Bp=vp,Bs=vs,c=c,shape=P,qd=d["q3"])
