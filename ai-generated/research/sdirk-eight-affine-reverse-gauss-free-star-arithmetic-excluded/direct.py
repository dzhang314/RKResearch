from flint import nmod_mpoly_ctx,nmod_poly
from math import prod
def go(p,branch):
 R=nmod_mpoly_ctx.get(('X','g','s','u'),p);X,g,s,u=R.gens();O=R.constant(1);zz=O-1;I=lambda a:pow(a,-1,p);L=lambda z:1+z*(-20+z*(90+z*(-140+70*z)));F=1+g*(-20+g*(180+g*(-840+1680*g)));E=8+g*(-140+g*(1080+g*(-4200+6720*g)));J4=lambda y:y**3-9*y*y+18*y-6
 def coef(P,i,j):return R.from_dict({tuple(0 if t==i else r for t,r in enumerate(e)):a for e,a in P.to_dict().items() if e[i]==j})
 def sub(P,i,a):return sum((coef(P,i,j)*a**j for j in range(P.degrees()[i]+1)),zz)
 def div(a,b):
  q,r=divmod(a,b);assert not r;return q
 def uni(P):return nmod_poly([int(P.to_dict().get((0,i,0,0),0)) for i in range(P.degrees()[1]+1)],p)
 def nodiv(P,Q):z=P.gcd(Q);return div(P,z),div(Q,z)
 m=(2*(X-3)*L(g*X))%(X*X-4*X+2);Q=lambda z:g*coef(m,0,0)+coef(m,0,1)*z;D4=div(8*L(g*s)+sub(m,0,s)*J4(s),s*s-4*s+2)
 x=1-g;c=x-g*u;d=x-2*g*u;k=1+2*u-u*u;H=-2+u+4*u*u-u**3;J=2+3*u-12*u*u+4*u**3
 U=div(H*L(d)*Q(c)*Q(x)+2*J*L(c)*Q(d)*Q(x)-k*J*L(x)*Q(d)*Q(c),u*u)
 uc=coef(U,3,0)
 for i in range(1,U.degrees()[3]+1):uc=uc.gcd(coef(U,3,i))
 U=div(U,uc)
 rn,rd=nodiv(k*(X-c)*L(x)*Q(c)+(x-X)*L(c)*Q(x),k*(x-c)*Q(x)*Q(c));nodal=H*(X-1-u)*(X-1-2*u)-2*k*H*(X-1)*(X-1-2*u)-k*J*(X-1)*(X-1-u);A0,A1,A2=[div(coef(nodal,0,j),2*u*u) for j in range(3)];Z=1-X;cw=(3*H-A2*(1+k))*(Z-g)-k*g*(3*I(2)*A1+2*A2);bv=3*A0*(Z-g)*g*g+A1*(3*I(2)*Z**2*g-3*Z*g*g)+A2*(Z**3-3*Z*Z*g)
 Ms=div(cw*g*g*L(X)*rd-k*bv*Q(X)*rn,(X-x)*(X-c));M2=div(Ms-sub(Ms,0,d),X-d);ms=[coef(M2,0,i) for i in range(3)];mc=ms[0].gcd(ms[1]).gcd(ms[2]);ms=[div(a,mc) for a in ms];Ny,Dy=(3*s-1,2*O) if branch==0 else (E-F*s,F)
 lp=nmod_poly([1,-20,90,-140,70],p);W=nmod_poly([sum(int(lp[j])*I(j-i) for j in range(i+1,5)) for i in range(4)],p);ga=sorted(int(z) for z,n in lp.roots());Z=nmod_poly([0,1],p);site={};line={};lag={}
 for t in ga:
  site[t]=(t*t-4*g*t+2*g*g)*(t-x)*(t-c)*(t-d)*(t-g*s)*(t*Dy-g*Ny)*int(W(t));line[t]=sub(rn,0,R.constant(t))*Q(t)**2;lag[t]=(lp//(Z-t))*I(int(lp.derivative()(t)))
 cs=[sum((int(lag[t][i])*line[t]*prod((site[q] for q in ga if q!=t),start=O) for t in ga),zz) for i in range(4)];fc=cs[0].gcd(cs[1]).gcd(cs[2]).gcd(cs[3]);cs=[div(a,fc) for a in cs];z0,z1,z2,z3=cs;m0,m1,m2=ms;S2=(z2*m0-z0*m2)**2-(z2*m1-z1*m2)*(z1*m0-z0*m1);a=z3.resultant(D4,2);b=S2.resultant(D4,2);print('star front arithmetic rear original raw grades',p,branch,U.degrees(),uc.degrees(),rn.degrees(),fc.degrees(),mc.degrees(),'two sections',a.degrees(),b.degrees(),flush=True)
 pg=uni(a.resultant(U,3));hg=uni(b.resultant(U,3));G=pg.gcd(hg);mc0=uni(mc.resultant(U,3));fac=lambda P:[(h.degree(),n) for h,n in P.factor()[1]] if P else []
 print('complete star/arith simultaneous projected degrees',p,branch,pg.degree(),hg.degree(),G.degree(),flush=True)
 arrays=[('g',g),('F',F if branch else O),('qSlope',coef(m,0,1)),('terminal',L(x)),('qX',Q(x)),('poleGauss',prod((Q(t) for t in ga),start=O)),('Ulc',coef(U,3,U.degrees()[3])),('mask content common U',mc.resultant(U,3))]
 for name,z in [('k',k),('u',u),('H',H),('J',J),('qC',Q(c)),('qD',Q(d)),('tailGaussC',L(c)),('tailGaussD',L(d)),('head&tail',prod((t*t-4*g*t+2*g*g for t in (x,c,d)),start=O))]:
  arrays.append((name,z.resultant(U,3)))
 cuts={}
 for key,a in arrays:
  z=uni(a)
  if not z:continue
  while (h:=G.gcd(z)).degree()>0:G=G//h;cuts[key]=cuts.get(key,0)+h.degree()
 assert G.degree()==0;print('independent full direct residual after exported boundary candidates',p,branch,cuts,G.degree(),fac(G),'mask content factors',[(a.degrees(),n) for a,n in mc.factor()[1]],flush=True)
if __name__=='__main__':
 for p in (15233,15289):
  for j in (0,1):go(p,j)
