"""Actual common profile zero at the live early u receiver; no division by B(u)."""
from polys import ar,sum_poly

def std(p,s,u,Q):
    mul,lp,nd,ev,ip,J,dv=ar(Q)
    o,z=Q(1),Q(0)
    tau=o/p
    dp=(o/6-(1-s)**2/s)/8
    ds=(s*s/2-s**3/3)/8
    J0=[z,z,-s/2,(1+s)/3,-o/4]
    ellp=(1-p)*ev(J0,o)/dp
    ells=(1-p*s)*ev(J0,s)/ds
    lin=lambda a,b,y:a*(y-s)/(1-s)+b*(y-1)/(s-1)
    L=lambda y:lin(ellp,ells,y)
    Z=nd([z,o,s,u])
    C=[-4*v for v in J0]
    HD=[z]*4
    for y,v in ((o,dp),(s,ds)):
        g=nd(x for x in (o,s,u)if x!=y)
        for i,c in enumerate(g):HD[i+1]=HD[i+1]+v*c/(y*ev(g,y))
    q=[Z,C,HD]; jq=list(map(ip,q))
    vp=(1-p)/dp;vs=(1-p*s)/ds
    E=[ev(f,u)for f in jq]
    C3=nd([o,s])
    RS=[]
    for f,h in zip(jq,q):
        h0=vp*ev(f,o)/(tau-1);h1=vs*ev(f,s)/(tau-s)
        affine=[lin(h0,h1,z),lin(h0,h1,o)-lin(h0,h1,z)]
        RS.append(lp(mul([tau,-o],affine),[h[3]*L(tau)*v/ev(C3,tau)for v in C3],-o))
    cross=[lp([x*v for v in f],[y*v for v in g],-o)
         for x,f,y,g in [(E[2],RS[1],E[1],RS[2]),(E[0],RS[2],E[2],RS[0]),(E[1],RS[0],E[0],RS[1])]]
    d=sum_poly([mul(a,b)for a,b in zip(jq,cross)],lp)
    for k in (z,z,o,s,u):d=dv(d,k)
    return dict(q=q,jq=jq,d=d,E=E,RS=RS,L=L,lin=lin,df=[dp,ds,z],jzero=ev(J0,u))
