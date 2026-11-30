from flint import fmpq_mpoly_ctx,fmpq_poly,fmpq as Rat
from functools import lru_cache
from itertools import permutations,combinations
from math import prod
@lru_cache(None)
def arrange(branch):
 R=fmpq_mpoly_ctx.get(('x','g','s','w'));x,g,s,w=R.gens();O=R.constant(1);zz=O-1;I=lambda a:Rat(1,a);x10=1-g;sum2=2*(x10-g);L=lambda q:1+q*(-20+q*(90+q*(-140+70*q)));F=1+g*(-20+g*(180+g*(-840+1680*g)));E=8+g*(-140+g*(1080+g*(-4200+6720*g)));j=lambda x:x**3-9*x**2+18*x-6
 def coeff(z,idx,n):return R.from_dict({tuple(0 if i==idx else h for i,h in enumerate(e)):c for e,c in z.to_dict().items() if e[idx]==n})
 def sub(z,i,t):return sum((coeff(z,i,k)*t**k for k in range(z.degrees()[i]+1)),zz)
 def hom(z,i,N,D,deg=None):
  if deg is None:deg=z.degrees()[i]
  return sum((coeff(z,i,k)*N**k*D**(deg-k) for k in range(deg+1)),zz)
 def div(a,b):q,r=divmod(a,b);assert not r;return q
 def nogcd(a,b):h=a.gcd(b);return div(a,h),div(b,h)
 Qm=(2*(x-3)*L(g*x))%(x*x-4*x+2);Q=lambda t:g*coeff(Qm,0,0)+coeff(Qm,0,1)*t
 D4=div(8*L(g*s)+sub(Qm,0,s)*j(s),s*s-4*s+2);ba=x*x-sum2*x+w;bx=x10*x10-sum2*x10+w;U=(L(x)*Q(sum2-x))%ba;qd=div((Q(x)*Q(sum2-x))%ba,O);dd=div(g*g*Q(x10)*sub(U,0,x10)-(g*g+bx)*L(x10)*qd,bx);assert dd.degrees()[3]==1
 N,D=nogcd(-coeff(dd,3,0),coeff(dd,3,1));B=D*(x*x-sum2*x)+N
 rD=hom(qd,3,N,D,max(U.degrees()[3],qd.degrees()[3]));rN=hom(U,3,N,D,max(U.degrees()[3],qd.degrees()[3]));rN,rD=nogcd(rN,rD)
 kN,kD=nogcd(g*g*D+sub(B,0,x10),g*g*D)
 Hmask=(g*(5*kN+4*kD)-(kN+4*kD)*(1-x))*g*g*rD*L(x)-kD*((1-x)**3-9*g*(1-x)**2+18*g*g*(1-x)-6*g**3)*Q(x)*rN
 mask=div(Hmask*D**3,(x-x10)*B);assert mask.degrees()[0]==2
 f=[coeff(mask,0,i) for i in range(3)]
 # Retain the extracted content separately: it is not assumed physically nonzero here.
 mcontent=f[0].gcd(f[1]).gcd(f[2]);f=[div(a,mcontent) for a in f]
 if branch==0:Ny,Dy=3*s-1,2*O
 else:Ny,Dy=E-F*s,F
 Lx=L(x);W=sum((a*I(j-i)*x**i for j,a in enumerate((1,-20,90,-140,70)) for i in range(j)),zz);D7=(x*x-4*g*x+2*g*g)*(x-x10)*B*(x-g*s)*(x*Dy-g*Ny);G0=(D7*W)%Lx;rhs=(rN*Q(x)**2)%Lx
 cols=[];v0=G0
 for j in range(4):cols.append([coeff(v0,0,i) for i in range(4)]);v0=(v0*x)%Lx
 rhs=[coeff(rhs,0,i) for i in range(4)]
 def determinant(cols):
  return sum(((-1)**sum(q[i]>q[j] for i,j in combinations(range(4),2))*prod((cols[k][q[k]] for k in range(4)),start=O) for q in permutations(range(4))),zz)
 cs=[determinant(cols[:i]+[rhs]+cols[i+1:]) for i in range(4)]
 # Constant and s-dependent common content; retain exactly for inspection.
 fc=cs[0].gcd(cs[1]).gcd(cs[2]).gcd(cs[3]);cs=[div(a,fc) for a in cs]
 lead=cs[3];res=(cs[2]*f[0]-cs[0]*f[2])**2-(cs[2]*f[1]-cs[1]*f[2])*(cs[1]*f[0]-cs[0]*f[1]);pa=lead.resultant(D4,2);pb=res.resultant(D4,2)
 uni=lambda a:fmpq_poly([a.to_dict().get((0,i,0,0),0) for i in range(a.degrees()[1]+1)])
 pa,pb=map(uni,(pa,pb));G=pa.gcd(pb);mc=uni(mcontent);den=uni(D);QG=Q(x)
 def norm_gauss(QG):
  # resultant in X; nonzero at every coprime physical diagonal
  return uni(Lx.resultant(QG,0))
 pole=norm_gauss(QG);fac=lambda h:[(q.degree(),n) for q,n in h.factor()[1]]
 assert (mc//(fmpq_poly([0,1])**2*den**4)).degree()==0 and mc%(fmpq_poly([0,1])**2*den**4)==0
 FF=uni(F);P1=G;cuts=[]
 for nm,gd in [('affine pole Gauss',pole),('second fifth denominator', FF if branch else fmpq_poly([1]))]:
  while (h:=P1.gcd(gd)).degree()>0:cuts.append((nm,h.degree()));P1=P1//h
 print('original exact star/star',branch,'tail product degree',den.degree(),'true mask content = const*g²D^4',mc.degree(),'Cramer contents',fc.degrees()[1:3],'real projections',pa.degree(),pb.degree(),'gcd',G.degree(),cuts,'retained',P1.degree(),flush=True);assert P1.degree()==0
 return pa,pb,G,FF,pole
if __name__=='__main__':
 for b in (0,1):arrange(b)
