"""Actual rank-two common quartic root, exact u quadratic and t affine gate."""
from fifth_mesh import *
def fr(h,x):
 F=lambda y:[y**3/3-y**4/4,y*y/2-y**3/3,y*y/2]
 ls=lambda y:(y-1)*(y-h)/((x-1)*(x-h))
 lp=lambda y:(y-x)*(y-h)/((1-x)*(1-h))
 return F,ls,lp
def symbol(p,s,u,t,r,x):
 s0,u0,t0=s/p,u/p,t/p
 F,ls,lp=fr(x,s0)
 J=lambda y:F(y)[0]-s0*F(y)[1]
 bb=(lp(u0)*J(Q(1))+ls(u0)*J(s0)*X)/J(u0)
 DD=s0*(s0-1)
 md=(bb*F(u0)[1]-lp(u0)*F(Q(1))[1]-ls(u0)*F(s0)[1]*X)/DD
 hh=lambda y:(y-x)/(1-x)
 A=X*(bb*F(u0)[2]-lp(u0)*F(Q(1))[2]-ls(u0)*F(s0)[2]*X)-md*(hh(s0)-s0*X)
 assert A.degree()<=2
 return A,bb

def calc(p,s,u,t,r,x,a,b,F):
 mul,lp,nd,e,ip,J,dv=ar(F)
 z,o=F(0),F(1);s0,u0,t0=s/p,u/p,t/p
 f,lS,lP=fr(x,s0);D=lambda y:y*(y-1)
 hh=lambda y:(y-x)/(1-x)
 V=lambda y,b:[y*D(y),D(y),hh(y)/b-y]
 vs,vu=V(s0,a),V(u0,b)
 ff=[lP(t0)*wp+lS(t0)*a*ws for wp,ws in zip(f(o),f(s0))]
 gm=det([vs,vu,ff])/det([vs,vu,f(t0)])
 vg=V(t0,gm)
 K=nd([z,o]);C=[p,s,u,t,r,z,o]
 rows=[mul(nd(y for j,y in enumerate(C)if j!=i),[o])for i in range(4)]
 M=[[J(nd(C),j)for j in range(5)]]
 for v,r in zip([a,b,gm],rows[1:]):
    M.append([J(r,j)-v*J(rows[0],j)for j in range(5)])
 W=[(-1)**j*det([a[:j]+a[j+1:]for a in M])for j in range(5)]
 W=[v/W[-1]for v in W]
 return gm,W,det([vs,vu,vg])
