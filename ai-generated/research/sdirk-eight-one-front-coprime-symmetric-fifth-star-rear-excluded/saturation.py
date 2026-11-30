from curve import *
from math import gcd,lcm
def prim(z):
 den=lcm(int(z.a.denom()),int(z.b.denom()));A,B=(z.a*den).numer(),(z.b*den).numer();ct=gcd(int(A.content()),int(B.content()));return K(QP(A)/ct,QP(B)/ct) if ct else K(0)
def divq(f,u):
 v=f*K(u.a,-u.b);w=u.norm();a,ra=divmod(v.a,w);b,rb=divmod(v.b,w);j=K(a,b);r=f-j*u;assert r.deg()<u.deg();return j,r
def egcd(f,u):
 f,u=prim(f),prim(u)
 while u.deg()>=0:
  _,r=divq(f,u);f,u=u,prim(r)
 return f
def divexact(f,u):
 z,r=divq(f,u);assert r==0;return z
def original():
 f,gs,pp=geom();r=prim(f);col=[]
 m=prim(gs['diag']**3*gs['pole']**2*gs['qx']);r=divexact(r,m);assert r.deg()==141;h=egcd(r,gs['pole']);print('genuine final common pole divisor degree',h.deg(),flush=True);r=divexact(r,h);q=divexact(gs['pole'],h)
 assert r.deg()==97 and h.deg()==44 and q.deg()==24 and prim(f)==m*h*r
 print('original necessary scalar factored by certified nonunits only at forbidden diagonal, affine pole, or terminal q; regular degree',r.deg(),flush=True)
 return r,h,q
if __name__=='__main__':original()
