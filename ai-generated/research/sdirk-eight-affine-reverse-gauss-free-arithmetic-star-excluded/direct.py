from flint import nmod_mpoly_ctx,nmod_poly
from math import prod
def arrange(p,v):
 R=nmod_mpoly_ctx.get(('x','g','s','w','y'),p);x,g,s,w,y=R.gens();O=R.constant(1);zz=O-1;I=lambda a:pow(a,-1,p);x10=1-g;sum2=2*(x10-g);L=lambda q:1+q*(-20+q*(90+q*(-140+70*q)));F=1+g*(-20+g*(180+g*(-840+1680*g)));E=8+g*(-140+g*(1080+g*(-4200+6720*g)));j=lambda x:x**3-9*x**2+18*x-6
 def coeff(z,idx,n):return R.from_dict({tuple(0 if i==idx else h for i,h in enumerate(e)):c for e,c in z.to_dict().items() if e[idx]==n})
 def sub(z,i,t):return sum((coeff(z,i,k)*t**k for k in range(z.degrees()[i]+1)),zz)
 def hom(z,i,N,D,deg=None):
  if deg is None:deg=z.degrees()[i]
  return sum((coeff(z,i,k)*N**k*D**(deg-k) for k in range(deg+1)),zz)
 def div(a,b):q,r=divmod(a,b);assert not r;return q
 def nogcd(a,b):h=a.gcd(b);return div(a,h),div(b,h)
 A=(2+2*v)%p;B0=(3+4*v)%p;m=(1+6*v)*I(2)%p;a=(A-1)*I(2)%p;b=(B0-1-m)*I(2)%p;Qm=((B0-x)*L(g*A)*I(a)+(x-A)*L(g*B0)*I(b))*I(B0-A);Q=lambda t:g*coeff(Qm,0,0)+coeff(Qm,0,1)*t
 H=-(s**3*I(3)-s*s-(A+B0)*(s*s*I(2)-s)+A*B0*(s-1))*I(-4*I(3)+2*(A+B0)-2*A*B0);D4=div(L(g*s)-sub(Qm,0,s)*H,(s-A)*(s-B0));q0=Q(zz);q1=Q(O)-q0
 # Rebuild the two ends from the polynomial plus its pole in the rational-function field.
 class RF:
  def __init__(self,n,d=O):
   if isinstance(n,RF):self.n,self.d=n.n,n.d;return
   if isinstance(n,int):n=R.constant(n%p)
   if isinstance(d,int):d=R.constant(d%p)
   h=n.gcd(d);assert d;self.n,self.d=div(n,h),div(d,h)
  def __add__(self,o):o=RF(o);return RF(self.n*o.d+self.d*o.n,self.d*o.d)
  __radd__=__add__
  def __neg__(self):return RF(-self.n,self.d)
  def __sub__(self,o):return self+(-RF(o))
  def __rsub__(self,o):return RF(o)+(-self)
  def __mul__(self,o):o=RF(o);return RF(self.n*o.n,self.d*o.d)
  __rmul__=__mul__
  def __truediv__(self,o):o=RF(o);return RF(self.n*o.d,self.d*o.n)
  def __rtruediv__(self,o):return RF(o)/self
  def __pow__(self,e):
   return RF(self.n**e,self.d**e)
 G,XX,SM,lead=map(RF,(g,x10,sum2,q1));be=-RF(q0)/lead;la=1+be*(-20+be*(90+be*(-140+70*be)));c0=-20+be*(90+be*(-140+70*be));c1=90+be*(-140+70*be);c2=-140+70*be;c3=70;CX=c0+XX*(c1+XX*(c2+70*XX));A0=-2*CX-G**2*(2*c2+420*XX)+280*G**3-2*la/(XX-be);Pb=2*G**2*la/((XX-be)*A0);pi=Pb+be*SM-be**2;N,D=pi.n,pi.d;B=D*(x*x-sum2*x)+N
 z1=(70*(SM**2-pi)+c2*SM+c1-la/Pb)/lead;z0=(c0-c2*pi-70*SM*pi+la*(SM-be)/Pb)/lead
 rN=z0.n*z1.d+z1.n*z0.d*x;rD=z0.d*z1.d;rN,rD=nogcd(rN,rD)
 kN,kD=nogcd(g*g*D+sub(B,0,x10),g*g*D)
 Hmask=(g*(5*kN+4*kD)-(kN+4*kD)*(1-x))*g*g*rD*L(x)-kD*((1-x)**3-9*g*(1-x)**2+18*g*g*(1-x)-6*g**3)*Q(x)*rN
 mask=div(Hmask*D**3,(x-x10)*B);assert mask.degrees()[0]==2
 f=[coeff(mask,0,i) for i in range(3)]
 # Retain the extracted content separately: it is not assumed physically nonzero here.
 mcontent=f[0].gcd(f[1]).gcd(f[2]);f=[div(a,mcontent) for a in f]
 Ny,Dy=y,O
 Lp=nmod_poly([1,-20,90,-140,70],p);Wp=nmod_poly([sum(int(Lp[j])*I(j-i) for j in range(i+1,5))%p for i in range(4)],p);ga=sorted(int(q) for q,_ in Lp.roots());assert len(ga)==4;Z=nmod_poly([0,1],p);sites={};ww={};nn={}
 for q in ga:
  sites[q]=(q-g*A)*(q-g*B0)*(q-x10)*sub(B,0,R.constant(q))*(q-g*s)*(q*Dy-g*Ny)*int(Wp(q));ww[q]=sub(rN,0,R.constant(q))*Q(q)**2;nn[q]=(Lp//(Z-q))*I(int(Lp.derivative()(q)))
 cs=[sum((int(nn[q][i])*ww[q]*prod((sites[qt] for qt in ga if qt!=q),start=O) for q in ga),zz) for i in range(4)]
 # Constant and s-dependent common content; retain exactly for inspection.
 fc=cs[0].gcd(cs[1]).gcd(cs[2]).gcd(cs[3]);cs=[div(a,fc) for a in cs]
 lead=cs[3];res=(cs[2]*f[0]-cs[0]*f[2])**2-(cs[2]*f[1]-cs[1]*f[2])*(cs[1]*f[0]-cs[0]*f[1]);from pathlib import Path
 import json
 P=zz
 for i,jj,k,z0,n,d in json.loads((Path(__file__).resolve().parent.parent/'sdirk-eight-clean-front-universal-fifth-clock/polynomials.json').read_text())['Arith']:P+=R.constant((n*I(d)*(v if z0 else 1))%p)*y**i*g**jj*s**k
 p1=lead.resultant(P,4);p2=res.resultant(P,4);pa=p1.resultant(D4,2);pb=p2.resultant(D4,2)
 uni=lambda a:nmod_poly([int(a.to_dict().get((0,i,0,0,0),0)) for i in range(a.degrees()[1]+1)],p)
 pa,pb=map(uni,(pa,pb));G=pa.gcd(pb);assert (pa.degree(),pb.degree(),G.degree())==(120,288,36);guards=[('affine pole Gauss',prod((Q(t) for t in ga),start=O))]
 print('independent simple-pole and distinct Gauss-row reconstruction',p,v,pa.degree(),pb.degree(),G.degree(),flush=True)
 cuts={}
 for nm,gd in guards:
  h=uni(gd)
  while (cc:=G.gcd(h)).degree()>0:G=G//cc;cuts[nm]=cuts.get(nm,0)+cc.degree()
 assert G.degree()==0;print('independent quotient coprimality',p,v,cuts,'remaining',G.degree(),flush=True)
if __name__=='__main__':
 for q in (15233,15289):
  for v in [a for a in range(q) if 2*a*a%q==1]:arrange(q,v)
