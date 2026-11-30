from flint import nmod_mpoly_ctx,nmod_poly
from math import prod
def arrange(p,branch):
 R=nmod_mpoly_ctx.get(('x','g','s','w'),p);x,g,s,w=R.gens();O=R.constant(1);zz=O-1;I=lambda a:pow(a,-1,p);x10=1-g;sum2=2*(x10-g);L=lambda q:1+q*(-20+q*(90+q*(-140+70*q)));F=1+g*(-20+g*(180+g*(-840+1680*g)));E=8+g*(-140+g*(1080+g*(-4200+6720*g)));j=lambda x:x**3-9*x**2+18*x-6
 def coeff(z,idx,n):return R.from_dict({tuple(0 if i==idx else h for i,h in enumerate(e)):c for e,c in z.to_dict().items() if e[idx]==n})
 def sub(z,i,t):return sum((coeff(z,i,k)*t**k for k in range(z.degrees()[i]+1)),zz)
 def hom(z,i,N,D,deg=None):
  if deg is None:deg=z.degrees()[i]
  return sum((coeff(z,i,k)*N**k*D**(deg-k) for k in range(deg+1)),zz)
 def div(a,b):q,r=divmod(a,b);assert not r;return q
 def nogcd(a,b):h=a.gcd(b);return div(a,h),div(b,h)
 Qm=(2*(x-3)*L(g*x))%(x*x-4*x+2);Q=lambda t:g*coeff(Qm,0,0)+coeff(Qm,0,1)*t
 D4=div(8*L(g*s)+sub(Qm,0,s)*j(s),s*s-4*s+2);q0=Q(zz);q1=Q(O)-q0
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
 if branch==0:Ny,Dy=3*s-1,2*O
 else:Ny,Dy=E-F*s,F
 Lp=nmod_poly([1,-20,90,-140,70],p);Wp=nmod_poly([sum(int(Lp[j])*I(j-i) for j in range(i+1,5))%p for i in range(4)],p);ga=sorted(int(q) for q,_ in Lp.roots());assert len(ga)==4;Z=nmod_poly([0,1],p);sites={};ww={};nn={}
 for q in ga:
  sites[q]=(q*q-4*g*q+2*g*g)*(q-x10)*sub(B,0,R.constant(q))*(q-g*s)*(q*Dy-g*Ny)*int(Wp(q));ww[q]=sub(rN,0,R.constant(q))*Q(q)**2;nn[q]=(Lp//(Z-q))*I(int(Lp.derivative()(q)))
 cs=[sum((int(nn[q][i])*ww[q]*prod((sites[qt] for qt in ga if qt!=q),start=O) for q in ga),zz) for i in range(4)]
 # Constant and s-dependent common content; retain exactly for inspection.
 fc=cs[0].gcd(cs[1]).gcd(cs[2]).gcd(cs[3]);cs=[div(a,fc) for a in cs]
 lead=cs[3];res=(cs[2]*f[0]-cs[0]*f[2])**2-(cs[2]*f[1]-cs[1]*f[2])*(cs[1]*f[0]-cs[0]*f[1]);pa=lead.resultant(D4,2);pb=res.resultant(D4,2)
 uni=lambda a:nmod_poly([int(a.to_dict().get((0,i,0,0),0)) for i in range(a.degrees()[1]+1)],p)
 pa,pb=map(uni,(pa,pb));G=pa.gcd(pb);mc=uni(mcontent)
 guards=[('g',g),('d4lc',coeff(D4,2,2)),('slope',coeff(Qm,0,1)),('terminal',L(x10)),('qX',Q(x10)),('GaussQ',prod((Q(t) for t in ga),start=O)),('tail denom',D),('rho denom',rD),('kN',kN),('kD',kD),('k1',kN-kD),('k2',kN-2*kD),('F',F),('mask content',mcontent)]
 def facs(h):return [(v.degree(),n) for v,n in h.factor()[1]]
 print('independent separated-pole and four individual Gauss rows',p,branch,'tail denom etc',D.degrees()[1],rN.degrees()[:2],rD.degrees()[1],'mask content',mc.degree(),facs(mc),'Cramer common',fc.degrees()[1:3], 'dual',(lead.degrees()[1:3],res.degrees()[1:3]),'projections',pa.degree(),pb.degree(),'gcd',G.degree(),facs(G),flush=True)
 cuts={}
 for nm,gd in guards:
  h=uni(gd)
  while (cc:=G.gcd(h)).degree()>0:G=G//cc;cuts[nm]=cuts.get(nm,0)+cc.degree()
 assert G.degree()==0;print('independent quotient coprimality',p,branch,cuts,'remaining',G.degree(),flush=True)
if __name__=='__main__':
 for q in (15233,15289):
  for b in (0,1):arrange(q,b)
