"""Independent rational-function replay: actual paired reads, four separate Legendre nodes, Cramer closure, five-by-five tap determinant."""
from flint import nmod_poly,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from itertools import combinations
from math import prod
def iszero(z):
 return z.is_zero() if hasattr(z,'is_zero') else not z
class Fr:
 """Reduced fractions in F_p(g), with degree losses permitted."""
 def __init__(self,n,d=None,p=None):
  if isinstance(n,Fr):self.n,self.d,self.p=n.n,n.d,n.p;return
  p=p if p else n.modulus()
  if not isinstance(n,nmod_poly):n=nmod_poly([n],p)
  if d is None:d=nmod_poly([1],p)
  assert d
  u=n.gcd(d)*d.leading_coefficient();self.n=n//u;self.d=d//u;self.p=p
 def cv(self,o):return o if isinstance(o,Fr) else Fr(o,p=self.p)
 def __add__(self,o):o=self.cv(o);return Fr(self.n*o.d+o.n*self.d,self.d*o.d)
 __radd__=__add__
 def __neg__(self):return Fr(-self.n,self.d)
 def __sub__(self,o):return self+-self.cv(o)
 def __rsub__(self,o):return self.cv(o)+-self
 def __mul__(self,o):o=self.cv(o);return Fr(self.n*o.n,self.d*o.d)
 __rmul__=__mul__
 def __truediv__(self,o):o=self.cv(o);return Fr(self.n*o.d,self.d*o.n)
 def __rtruediv__(self,o):return self.cv(o)/self
 def __pow__(self,n):return Fr(self.n**n,self.d**n)
 def __eq__(self,o):o=self.cv(o);return self.n==o.n and self.d==o.d
 def is_zero(self):return not self.n
 def at(self,g):
  def ev(f):return pv([g*0+int(z) for z in f.coeffs()],g)
  return ev(self.n)/ev(self.d)
class Quadratic:
 def __init__(self,S,P):
  self.S=S;self.P=P
 def __call__(self,n,w=None):
  if isinstance(n,Pair):assert n.R is self;return n
  return Pair(self,self.S*0+n,self.S*0+(w if w is not None else 0))
 def gen(self):return self(0,1)
class Pair:
 def __init__(self,R,x,y):self.R,self.x,self.y=R,x,y
 def __add__(self,b):b=self.R(b);return self.R(self.x+b.x,self.y+b.y)
 __radd__=__add__
 def __neg__(self):return self.R(-self.x,-self.y)
 def __sub__(self,b):return self+-self.R(b)
 def __rsub__(self,b):return self.R(b)+-self
 def __mul__(self,b):
  b=self.R(b);return self.R(self.x*b.x-self.y*b.y*self.R.P,self.x*b.y+self.y*b.x+self.y*b.y*self.R.S)
 __rmul__=__mul__
 def conj(self):return self.R(self.x+self.R.S*self.y,-self.y)
 def __truediv__(self,b):
  b=self.R(b);c=b.conj();norm=b*c;assert iszero(norm.y);n=self*c;return self.R(n.x/norm.x,n.y/norm.x)
 def __rtruediv__(self,b):return self.R(b)/self
 def __eq__(self,b):b=self.R(b);return self.x==b.x and self.y==b.y
 def __pow__(self,n):
  if n==0:return self.R(1)
  h=self**(n//2);z=h*h;return z*self if n%2 else z
def pv(C,z):
 r=z*0
 for c in list(C)[::-1]:r=r*z+c
 return r
def det(M):
 if not M:return 1
 if len(M)==1:return M[0][0]
 return sum((det([r[:i]+r[i+1:] for r in M[1:]])*x*(-1)**i for i,x in enumerate(M[0])),M[0][0]*0)
def field(p,j):
 F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,j.coeffs()))));g=F.gen() if j.degree()>1 else F(-int(j[0]));return F,fq_default_poly_ctx(F),g
LAMB=[1,-20,90,-140,70]
def leg(z):return pv(LAMB,z)
def actualhead(g,a,b):
 # Direct predecessor equations, solved simultaneously in the quadratic algebra.
 B=6720*g**4-4200*g**3+1080*g**2-140*g+8;A=1680*g**4-840*g**3+180*g*g-20*g+1;S=B/A;P=(b*(S-3)*(S-6)-6)/(S-a-5)
 Hh=Quadratic(S,P);z=Hh.gen();M=lambda i,h:((z-1-2*h),(z*z/2-z-2*h),(z**3/3-z*z-4*h/3))[i]
 # For the two unknown clock readings we independently solve the 3x3 tap system on the first and two literal stages by the two affine trials h=0,1.
 def shape(j):j=z*0+j;return M(2,j)-(z*0+a+b)*M(1,j)+(z*0+a*b)*M(0,j)
 h=-shape(0)/(shape(1)-shape(0));ha=(a-1)/2;hb=(b-1)/2
 q=leg(z*g)/h;u=(M(0,h)*b-M(1,h))/(b-a);v=M(0,h)-u
 T=(z**3-z**4/4+2*h+u*a**3+v*b**3)/h;Ah=(h+u*ha+v*hb)/h
 assert q.x+q.y*a==leg(g*a)/ha and Ah.x+Ah.y*a==1 and T.x+T.y*a==(a**3-a**4/4+2*ha)/ha
 return S,P,q.x,q.y/g,T.x,T.y,Ah.x,Ah.y,h.x,h.y
def gauss(p):
 L=nmod_poly(LAMB,p);L=L/L.leading_coefficient();W=nmod_poly([sum(int(L[j])*pow(j-i,-1,p) for j in range(i+1,5)) for i in range(4)],p);roots=sorted(int(j) for j,e in L.roots());assert len(roots)==4;return L,W,roots
def raw(p,v):
 g=Fr(nmod_poly([0,1],p));a=g*0+2+2*v;b=g*0+2-2*v;S,P,q0,q1,T0,T1,A0,A1,h0,h1=actualhead(g,a,b)
 x=1-g;t=1-2*g;q=lambda z:q0+q1*z;h=lambda z:leg(z)/q(z)
 def onset(u):
  c=x-g*u;d=x-g*(2-u);return ((2-u)*h(c)-u*h(d)+2*(u-1)*(1+2*u-u*u)*h(x))*q(c)*q(d)*q(x)/(u*(u-1)*(u-2))
 p3,p4=onset(3),onset(4);ss=(p4-p3)/5;omega=g*g*(4*ss-p3)/ss
 # Evaluate the two true rear readings directly in their quadratic algebra rather than using derivatives.
 E=Quadratic(2*t,t*t-omega);r=E.gen();y=leg(r)/(r*q1+q0);m=(y+y.conj())/2;assert iszero(m.y);k=2-omega/g**2
 rho=lambda z:(z-t)*k*h(x)+(x-z)*m.x
 D=lambda z:(z-g*a)*(z-x)*(z*z-z*g*S+g*g*P)*((z-t)**2-omega)
 L,W,roots=gauss(p);ys=[g*0+j for j in roots];ds=list(map(D,ys));f=g*0
 for i,(u,j) in enumerate(zip(ys,roots)):
  f+=rho(u)*q(u)**2*prod([r for z,r in enumerate(ds) if z!=i],start=g*0+1)/(int(W(j))*int(L.derivative()(j))%p)
 f0=f.n;gd=f0
 for z in (g,leg(-q0/q1),q(x),f.d):
  if isinstance(z,Fr):z=z.n*z.d
  while (hr:=gd.gcd(z)).degree()>0:gd=gd//hr
 gd=gd/gd.leading_coefficient();assert gd.gcd(gd.derivative())==1
 print('independent reduced Gauss sum degrees',p,v,f.n.degree(),f.d.degree(),gd.degree(),flush=True)
 return gd,[S,P,q0,q1,T0,T1,A0,A1,h0,h1,omega],roots
def replay(p,v):
 GG,params,ls=raw(p,v);num=0
 for ft,e in GG.factor()[1]:
  F,Q,g=field(p,ft);Z=Q.gen();zz=F(0);one=F(1);S,P,q0,q1,T0,T1,A0,A1,h0,h1,om=[r.at(g) for r in params];a,b=F(2+2*v),F(2-2*v);x=1-g;t=1-2*g
  H=Quadratic(S,P);s=H.gen();y=s.conj();ha=(a-1)/2;hb=(b-1)/2;hs=s*h1+h0;hy=y*h1+h0;E=Quadratic(2*t,t*t-om);r=E.gen();m=leg(r)/(r*q1+q0);m=(m+m.conj())/2;assert iszero(m.y)
  q=lambda z:q0+q1*z;k=2-om/g**2;D=lambda z:(z-g*a)*(z-x)*(z*z-z*g*S+g*g*P)*((z-t)**2-om)
  rho=lambda z:(z-t)*k*leg(x)/q(x)+(x-z)*m.x
  L,W,els=gauss(p);vals=[]
  for k0 in els:
   u=F(k0);w=D(u);vals.append([w,w*u,-rho(u)*q(u)**2/F(int(W(k0))),-u*u*w])
  U=None
  for ix in combinations(range(4),3):
   rs=[vals[i] for i in ix];m0=[r[:3] for r in rs];d=det(m0)
   if d.is_zero():continue
   so=[det([[r[-1] if j==k else r[j] for j in range(3)] for r in rs])/d for k in range(3)];assert all(sum((a*b for a,b in zip(r[:3],so)),zz)==r[3] for r in vals);U=so[0]+so[1]*g*Z+g*g*Z**2;break
  assert U is not None;xx=[H(a),H(b),s,y];yy=[H(ha),H(hb),hs,hy]
  def kernel(z):
   # Clear the candidate sixth profile denominator before taking augmented determinant; do not exclude held-out test pegs.
   b0=q(g*z);c0=leg(g*z);tau=(T0+T1*z)*c0;av=(A0+A1*z)*c0
   M=[b0*(z-1)-2*c0,b0*(z*z/2-z)-2*c0,b0*(z**3/3-z*z)-4*c0/3,b0*(z**4/4-z**3)+tau-2*c0,av-c0]
   d=det([[k**i for k in xx]+[H(M[i])] for i in range(4)]+[yy+[H(M[4])]])/(s-y)
   assert iszero(d.y);return d.x
  zs=list(map(F,range(11,17)));out=Q([])
  for i,z in enumerate(zs):out+=kernel(z)*prod([(Z-u)/(z-u) for j,u in enumerate(zs) if i!=j],start=Q([1]))
  assert all(out(F(w))==kernel(F(w)) for w in (41,83));h=(Z-a)*(Z**2-S*Z+P);rr,r=divmod(out,h);assert r.is_zero() and out.degree()==5 and rr.gcd(U)==1 and out.gcd(U)==1
  num+=ft.degree()
 assert num==97;print('independent four Cramer equations, true two-pair quadratic-algebra stage solves and true 5x5 tap determinant',p,v,num,flush=True)
if __name__=='__main__':
 for p,vs in ((20297,(1992,18305)),(20887,(8241,12646))):
  for v in vs:replay(p,v)
