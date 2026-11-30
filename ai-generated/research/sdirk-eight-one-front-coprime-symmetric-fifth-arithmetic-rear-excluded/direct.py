"""Independent rational arithmetic-rear replay: literal front and 4 Gaussian evaluations, then Cramer plus the actual 5x5 sixth determinant."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-one-front-coprime-symmetric-fifth-star-rear-excluded'))
from literal import Fr,Quadratic,Pair,gauss,leg,actualhead,field,det,combinations,iszero,prod,pv
from flint import nmod_poly,nmod_mpoly_ctx
def ring(g):
 class UP:
  def __init__(self,c):
   self.c=c.c.copy() if isinstance(c,UP) else [g*0+x for x in c] if isinstance(c,list) else [g*0+c]
   while self.c and iszero(self.c[-1]):self.c.pop()
  def __add__(self,z):
   z=UP(z);o=g*0;return UP([(self.c[i] if i<len(self.c) else o)+(z.c[i] if i<len(z.c) else o) for i in range(max(len(self.c),len(z.c)))])
  __radd__=__add__
  def __neg__(self):return UP([-a for a in self.c])
  def __sub__(self,z):return self+-UP(z)
  def __rsub__(self,z):return UP(z)+-self
  def __mul__(self,z):
   z=UP(z);v=[g*0]*(len(self.c)+len(z.c)-1)
   for i,a in enumerate(self.c):
    for j,b in enumerate(z.c):v[i+j]+=a*b
   return UP(v)
  __rmul__=__mul__
  def __pow__(self,n):
   if n==0:return UP(1)
   t=self**(n//2);v=t*t;return v*self if n%2 else v
 return UP
def primitive(cs):
 den=cs[0].d
 for c in cs:den=den//den.gcd(c.d)*c.d
 ls=[z.n*(den//z.d) for z in cs];ct=ls[0]
 for z in ls[1:]:ct=ct.gcd(z)
 return [a//ct for a in ls]
def sources(p,v):
 g=Fr(nmod_poly([0,1],p));a=g*0+2+2*v;b=g*0+2-2*v;S,P,q0,q1,T0,T1,A0,A1,h0,h1=actualhead(g,a,b)
 UR=ring(g);u=UR([0,1]);x=1-g;c=UR(x)-u*g;d=UR(x)-2*u*g;qc=c*q1+q0;qd=d*q1+q0;qx=x*q1+q0;L,W,ga=gauss(p);k=1+2*u-u*u;H=-2+u+4*u*u-u**3;J=4*u**3-12*u*u+3*u+2
 T=H*leg(d)*qc*qx+2*J*leg(c)*qd*qx-k*J*leg(x)*qc*qd
 assert len(T.c)>=3 and all(z.is_zero() for z in T.c[:2]);ts=primitive(T.c[2:]);N=UR(0);rows=[]
 for j in ga:
  z=g*0+j;dd=(UR(z)-c)*(UR(z)-d)*((z-g*a)*(z-x)*(z*z-g*S*z+g*g*P));rho=(UR(z)-c)*k*(leg(x))*qc+leg(c)*(x-z)*qx
  w=rho*((q0+q1*z)**2)*pow(int(W(j))*int(L.derivative()(j))%p,-1,p);rows.append((dd,w))
 for i,(dd,w) in enumerate(rows):N+=w*prod([a for j,(a,b) in enumerate(rows) if j!=i],start=UR(1))
 assert N.c[0].is_zero();ns=primitive(N.c[1:]);C=nmod_mpoly_ctx.get(('g','u'),p)
 def bipol(ls):return C.from_dict({(i,j):int(z) for j,r in enumerate(ls) for i,z in enumerate(r.coeffs()) if z})
 t,f=map(bipol,(ts,ns));rr=t.resultant(f,1);pr=rr.to_dict();full=nmod_poly([int(pr.get((j,0),0)) for j in range(rr.degrees()[0]+1)],p);good=full
 for z in (g,leg(-q0/q1),qx):
  h=z.n*z.d
  while (b:=good.gcd(h)).degree()>0:good=good//b
 good=good/good.leading_coefficient();assert good.gcd(good.derivative())==1 and good.degree()==335
 return ts,ns,good,[S,P,q0,q1,T0,T1,A0,A1,h0,h1],ga,full.degree()
def replay(p,v):
 tt,ff,GG,params,els,deg=sources(p,v);num=0
 for ft,e in GG.factor()[1]:
  F,Q,g=field(p,ft);Z=Q.gen();zz=F(0);one=F(1)
  def rec(xs):return Q([pv([F(int(x)) for x in z.coeffs()],g) for z in xs])
  T,E=rec(tt),rec(ff);j=T.gcd(E);assert j.degree()==1;u=-j[0]/j[1];x=1-g;c=x-g*u;d=x-2*g*u;k=1+2*u-u*u;S,P,q0,q1,T0,T1,A0,A1,h0,h1=[r.at(g) for r in params];a,b=F(2+2*v),F(2-2*v);q=lambda z:q0+q1*z
  H=Quadratic(S,P);s=H.gen();y=s.conj();ha=(a-1)/2;hb=(b-1)/2;hs=s*h1+h0;hy=y*h1+h0;hh=lambda z:leg(z)/q(z)
  rear=(-2+u+4*u*u-u**3)*hh(d)+2*(4*u**3-12*u*u+3*u+2)*hh(c)-k*(4*u**3-12*u*u+3*u+2)*hh(x);assert rear.is_zero()
  D=lambda z:(z-g*a)*(z-x)*(z*z-z*g*S+g*g*P)*(z-c)*(z-d)
  rho=lambda z:(z-c)*k*hh(x)+(x-z)*hh(c)
  L,W,esc=gauss(p);vals=[]
  for k0 in esc:
   z=F(k0);ww=D(z);vals.append([ww,z*ww,-rho(z)*q(z)**2/F(int(W(k0))),-z*z*ww])
  U=None
  for ix in combinations(range(4),3):
   rs=[vals[i] for i in ix];m0=[r[:3] for r in rs];dd=det(m0)
   if dd.is_zero():continue
   sol=[det([[r[-1] if j==k else r[j] for j in range(3)] for r in rs])/dd for k in range(3)];assert all(sum((a*b for a,b in zip(r[:3],sol)),zz)==r[3] for r in vals);U=sol[0]+sol[1]*g*Z+g*g*Z**2;break
  assert U is not None;xx=[H(a),H(b),s,y];yy=[H(ha),H(hb),hs,hy]
  def kernel(z):
   b0=q(g*z);c0=leg(g*z);tau=(T0+T1*z)*c0;av=(A0+A1*z)*c0
   M=[b0*(z-1)-2*c0,b0*(z*z/2-z)-2*c0,b0*(z**3/3-z*z)-4*c0/3,b0*(z**4/4-z**3)+tau-2*c0,av-c0]
   d=det([[k**i for k in xx]+[H(M[i])] for i in range(4)]+[yy+[H(M[4])]])/(s-y);assert iszero(d.y);return d.x
  zs=list(map(F,range(11,17)));out=Q([])
  for i,z in enumerate(zs):out+=kernel(z)*prod([(Z-u)/(z-u) for j,u in enumerate(zs) if i!=j],start=Q([1]))
  assert all(out(F(w))==kernel(F(w)) for w in (41,83));h=(Z-a)*(Z**2-S*Z+P);rr,r=divmod(out,h);assert r.is_zero() and out.degree()==5 and rr.gcd(U)==1 and out.gcd(U)==1;num+=ft.degree()
 assert num==335;print('independent direct calibrated arithmetic rear, Gauss trace, Cramer missing clock and true 5x5 sixth determinant',p,v,deg,num,flush=True)
if __name__=='__main__':
 for p,vs in ((20297,(1992,18305)),(20887,(8241,12646))):
  for v in vs:replay(p,v)
