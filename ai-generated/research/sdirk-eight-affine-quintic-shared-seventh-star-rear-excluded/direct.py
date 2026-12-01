from flint import nmod_mpoly_ctx,nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from math import prod
from itertools import permutations
def hor(cs,z):
 a=z*0
 for c in list(cs)[::-1]:a=a*z+c
 return a
def run(p,v,u,st):
 R=nmod_mpoly_ctx.get(('X','g','s'),p);X,g,s=R.gens();o=R.constant(1);zero=o-1;I=lambda a:pow(a,-1,p)
 def div(a,b):z,r=divmod(a,b);assert not r;return z
 def cf(f,n):return R.from_dict({(0,i,j):z for (k,i,j),z in f.to_dict().items() if k==n})
 def subX(f,t):return sum((cf(f,j)*t**j for j in range(f.degrees()[0]+1)),zero)
 class RF:
  def __init__(self,n,d=o):
   if isinstance(n,RF):self.n,self.d=n.n,n.d;return
   if isinstance(n,int):n=R.constant(n%p)
   if isinstance(d,int):d=R.constant(d%p)
   assert d;z=n.gcd(d);self.n,self.d=div(n,z),div(d,z)
  def __add__(self,t):t=RF(t);return RF(self.n*t.d+t.n*self.d,self.d*t.d)
  __radd__=__add__
  def __neg__(self):return RF(-self.n,self.d)
  def __sub__(self,t):return self+-RF(t)
  def __rsub__(self,t):return RF(t)+-self
  def __mul__(self,t):t=RF(t);return RF(self.n*t.n,self.d*t.d)
  __rmul__=__mul__
  def __truediv__(self,t):t=RF(t);return RF(self.n*t.d,self.d*t.n)
  def __rtruediv__(self,t):return RF(t)/self
  def __pow__(self,n):return RF(self.n**n,self.d**n)
 A=(2+2*v)%p;B=(2-2*v if st else 3+4*v)%p;m=(0 if st else (1+6*v)*I(2))%p;a=(A-1)*I(2)%p;b=(B-1-m)*I(2)%p
 x=1-g;be=1-g*u;sigma=2*(x-g);L=lambda z:hor([1,-20,90,-140,70],z)*I(70);l1=lambda z:z-I(2);l2=lambda z:z*z-z+I(6);l3=lambda z:z**3-3*z*z*I(2)+3*I(5)*z-I(20);K=lambda z:1+12*l1(z)*l1(be)+180*l2(z)*l2(be)+2800*l3(z)*l3(be);la,lb,ka,kb=L(g*A),L(g*B),K(g*A),K(g*B);D=la*kb-lb*ka;CL=a*kb-b*ka;CK=b*la-a*lb;C=lambda z:CL*L(z)+CK*K(z);q=lambda z:(z-be)*L(z);H4=-(s**3*I(3)-s*s-(A+B)*(s*s*I(2)-s)+A*B*(s-1))*I(-4*I(3)+2*(A+B)-2*A*B);E=div(C(g*s)-D*H4,g*(s-A)*(s-B));cx=C(X)
 G,S0,xx=map(RF,(g,sigma,x));pi=xx*xx+xx*S0+S0*S0+(RF(cf(cx,3))*(xx+S0)+cf(cx,2)+RF(C(x))/(G*G))/CL
 tail=lambda z:RF(z)**2-S0*z+pi;ko=1+tail(x)/(G*G)
 def evalf(t,z):return RF(subX(t.n,z),subX(t.d,z))
 def rdB(f):
  # Nonmonic coefficients are handled in the rational function field, not as invertible specialized nodal differences.
  aa,bb=RF(0),RF(0)
  for i in reversed(range(f.degrees()[0]+1)):aa,bb=RF(cf(f,i))-bb*pi,aa+bb*S0
  return aa+bb*X
 rho=rdB(cx)/ko;V0=rdB(q(X))/ko
 sites=[g*A,g*B,x];V=V0
 for j,t in enumerate(sites):
  val=RF(q(t)) if j==2 else RF(q(t))*evalf(rho,t)/C(t);phi=(val-evalf(V0,t))/tail(t)
  for i,c in enumerate(sites):
   if i!=j:phi=phi*(X-c)/(t-c)
  V=V+tail(X)*phi
 nodal=(RF(cx)*V-rho*q(X))/(tail(X)*prod((X-z for z in sites),start=o));assert nodal.d.degrees()[0]==0 and nodal.n.degrees()[0]==3
 bb=nodal.n;cont=cf(bb,0).gcd(cf(bb,1)).gcd(cf(bb,2)).gcd(cf(bb,3));safe=g*D*CL*CK*ko.n*ko.d*prod((tail(z).n for z in sites),start=o)*(x-g*A)*(x-g*B)
 rr=cont
 while (cc:=rr.gcd(safe)).total_degree()>0:rr=div(rr,cc)
 assert rr.total_degree()==0;bb=div(bb,cont);BX=subX(bb,g*s);raw=E.resultant(BX,2);un=lambda f:nmod_poly([int(f.to_dict().get((0,i,0),0)) for i in range(f.degrees()[1]+1)],p);rem=un(raw)
 for t in [g,D,CL,L(be)]:
  while (f:=rem.gcd(un(t))).degree()>0:rem=rem//f
 assert rem.degree()==(34 if st else 38);n=0
 for fg,e in rem.factor()[1]:
  assert e==1;dg=fg.degree();F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,fg.coeffs()))));P=fq_default_poly_ctx(F);h=F.gen() if dg>1 else F(-int(fg[0]));Y=P.gen()
  def ev(f):return sum((int(c)*Y**(j+k)*h**i for (j,i,k),c in f.to_dict().items()),P.zero())
  early,miss=ev(E),ev(BX);ss=early.gcd(miss);assert ss.degree()==1;S=-ss[0]/ss[1];rem5,r0=divmod(miss,Y-S);assert r0.is_zero() and rem5.degree()==2
  H=ev(H4)(S);bet=h*0+1-h*u;leg=ev(L(X));cp=ev(cx);delta=ev(D)(0);cy=hor(cp.coeffs(),h*Y);f0=delta*(Y-1)-2*cy;f1=delta*(Y*Y/2-Y)-2*cy;f2=delta*(Y**3/3-Y*Y)-4*cy/3
  tags=[F(A),F(B),S];wt=[]
  for j,t in enumerate(tags):
   f,b0=[z for i,z in enumerate(tags) if i!=j];wt.append((f2-(f+b0)*f1+f*b0*f0)/((t-f)*(t-b0)))
  tq=(F(B)*(S-1-2*H)-(S*S/2-S-2*H))/(B-A);t4=S**3-S**4/4+2*H+A**3*tq+B**3*(S-1-2*H-tq);a4=H+a*tq+b*(S-1-2*H-tq);t5=delta*(Y**3-Y**4/4)+2*cy+sum((z*t**3 for z,t in zip(wt,tags)),P.zero());a5=cy+sum((z*t for z,t in zip(wt,[F(a),F(b),H])),P.zero())
  base=[[P([a]),P([A*a]),P([leg(h*A)])],[P([b]),P([B*b]),P([leg(h*B)])],[P([H]),P([S*H]),P([leg(h*S)])],[cy,Y*cy,delta*hor(leg.coeffs(),h*Y)]];cols=[[P([F(A)**3-F(A)**4/4+2*a]),P([F(B)**3-F(B)**4/4+2*b+m*A**3]),P([t4]),t5],[P([a]),P([b+m*a]),P([a4]),a5]]
  cd=rem5
  for col in cols:
   rows=[z+[c] for z,c in zip(base,col)];d=sum(((-1)**sum(t[i]>t[j] for i in range(4) for j in range(i+1,4))*prod(rows[i][t[i]] for i in range(4)) for t in permutations(range(4))),P.zero());cd=cd.gcd(d)
  assert cd==1;n+=2*dg
 print('independent symmetric tail CRT and literal two fifth minors',p,v,u,st,rem.degree(),n,flush=True)
if __name__=='__main__':
 import sys
 for p in list(map(int,sys.argv[1:])) or (3121,4919):
  for v,m in nmod_poly([-1,0,2],p).roots():
   for u,k in nmod_poly([-6,18,-9,1],p).roots():
    for st in (True,False):run(p,int(v),int(u),st)
