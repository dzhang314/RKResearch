from flint import fmpq_mpoly_ctx,fmpq_poly,fmpq as Rat
from itertools import permutations,combinations
from functools import lru_cache
from math import prod
@lru_cache(None)
def go(branch):
 R=fmpq_mpoly_ctx.get(('X','g','s','u'));X,g,s,u=R.gens();O=R.constant(1);zz=O-1;I=lambda a:Rat(1,a);L=lambda z:1+z*(-20+z*(90+z*(-140+70*z)));F=1+g*(-20+g*(180+g*(-840+1680*g)));E=8+g*(-140+g*(1080+g*(-4200+6720*g)));J4=lambda y:y**3-9*y*y+18*y-6
 def coef(P,i,j):return R.from_dict({tuple(0 if t==i else r for t,r in enumerate(e)):a for e,a in P.to_dict().items() if e[i]==j})
 def sub(P,i,a):return sum((coef(P,i,j)*a**j for j in range(P.degrees()[i]+1)),zz)
 def div(a,b):
  q,r=divmod(a,b);assert not r;return q
 def uni(P):return fmpq_poly([P.to_dict().get((0,i,0,0),0) for i in range(P.degrees()[1]+1)])
 def nodiv(P,Q):z=P.gcd(Q);return div(P,z),div(Q,z)
 m=(2*(X-3)*L(g*X))%(X*X-4*X+2);Q=lambda z:g*coef(m,0,0)+coef(m,0,1)*z;D4=div(8*L(g*s)+sub(m,0,s)*J4(s),s*s-4*s+2)
 x=1-g;c=x-g*u;d=x-2*g*u;k=1+2*u-u*u;H=-2+u+4*u*u-u**3;J=2+3*u-12*u*u+4*u**3
 U=div(H*L(d)*Q(c)*Q(x)+2*J*L(c)*Q(d)*Q(x)-k*J*L(x)*Q(d)*Q(c),u*u)
 uc=coef(U,3,0)
 for i in range(1,U.degrees()[3]+1):uc=uc.gcd(coef(U,3,i))
 U=div(U,uc)
 rn,rd=nodiv(k*(X-c)*L(x)*Q(c)+(x-X)*L(c)*Q(x),k*(x-c)*Q(x)*Q(c));A0=2*u*u*(u-1);A1=-2*u*(u-2)*(2*u-1);A2=(u-2)*(u-1)**2;Z=1-X;cw=(3*H-A2*(1+k))*(Z-g)-k*g*(3*I(2)*A1+2*A2);bv=3*A0*(Z-g)*g*g+A1*(3*I(2)*Z**2*g-3*Z*g*g)+A2*(Z**3-3*Z*Z*g)
 Ms=div(cw*g*g*L(X)*rd-k*bv*Q(X)*rn,(X-x)*(X-c));M2=div(Ms-sub(Ms,0,d),X-d);ms=[coef(M2,0,i) for i in range(3)];mc=ms[0].gcd(ms[1]).gcd(ms[2]);ms=[div(a,mc) for a in ms];Ny,Dy=(3*s-1,2*O) if branch==0 else (E-F*s,F)
 Lx=L(X);W=sum((v*I(j-i)*X**i for j,v in enumerate((1,-20,90,-140,70)) for i in range(j)),zz);G7=(X*X-4*g*X+2*g*g)*(X-x)*(X-c)*(X-d)*(X-g*s)*(X*Dy-g*Ny);GG=(G7*W)%Lx;rhs=(rn*Q(X)**2)%Lx
 cols=[];v0=GG
 for j in range(4):cols.append([coef(v0,0,i) for i in range(4)]);v0=(v0*X)%Lx
 rhs=[coef(rhs,0,i) for i in range(4)]
 def determinant(cols):return sum(((-1)**sum(q[i]>q[j] for i,j in combinations(range(4),2))*prod((cols[k][q[k]] for k in range(4)),start=O) for q in permutations(range(4))),zz)
 cs=[determinant(cols[:i]+[rhs]+cols[i+1:]) for i in range(4)];fc=cs[0].gcd(cs[1]).gcd(cs[2]).gcd(cs[3]);cs=[div(a,fc) for a in cs];z0,z1,z2,z3=cs;m0,m1,m2=ms;S2=(z2*m0-z0*m2)**2-(z2*m1-z1*m2)*(z1*m0-z0*m1);a=z3.resultant(D4,2);b=S2.resultant(D4,2)
 assert uc.total_degree()==0 and fc.degrees()==(0,16,0,4)
 assert (ms[0]*mc==coef(M2,0,0)) and (mc//k).total_degree()==0 and not (mc%k)
 print('original exact star/arithmetic preliminary',branch,U.degrees(),a.degrees(),b.degrees(),flush=True)
 return U,a,b,Q,coef,L,jglob(J,H,k,x,c,d,mc,uc,D4,F,E),uni,div
def jglob(*a):return a
@lru_cache(None)
def projected(br):
 U,a,b,Q,coef,L,objects,uni,div=go(br);J,H,k,x,c,d,mc,uc,D4,F,E=objects;R=U.context();X,g,s,u=R.gens();O=R.constant(1)
 pa=uni(a.resultant(U,3));print('TRUE first arithmetic diagonal',br,pa.degree(),flush=True);assert pa.degree()==(510,630)[br]
 def mon(f):return f/f.leading_coefficient()
 Xg=fmpq_poly([0,1]);P=mon(pa);guard=[('zero',g),('second F',F if br else O),('qSlope',coef(Q(X),0,1)),('Qterminal',Q(x)),('Gauss-terminal',L(x)),('Gauss pole',L(X).resultant(Q(X),0))]
 for nm,z0 in guard:
  z=uni(z0);nn=[]
  while (h:=P.gcd(z)).degree()>0:P=P//h;nn.append(h.degree())
  print('true inadmissible diagonal factors',br,nm,nn,flush=True)
 rem=P;sectors=[]
 for nm,z in [('r8=0',J),('tail Gauss',L(d))]:
  bd=uni(z.resultant(U,3));gg=[]
  while (h:=rem.gcd(bd)).degree()>0:
   rem=rem//h;gg.append(h)
  f0=gg[0] if gg else fmpq_poly([1]);f0=f0//f0.gcd(f0.derivative());print('exact retained singular g sector',br,nm,[(p.degree(),n) for p,n in f0.factor()[1]],'multiplicities',[h.degree() for h in gg],flush=True);sectors.append((nm,f0))
 print('generically admissible diagonal cap excluding special g',br,rem.degree(),flush=True);return pa,rem,sectors
if __name__=='__main__':
 for b in (0,1):projected(b)
