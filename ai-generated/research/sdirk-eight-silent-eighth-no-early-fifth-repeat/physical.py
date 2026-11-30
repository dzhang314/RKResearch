"""Source fifth slopes, counted fourth/diagonal fields, seven-site scalar square moment."""
import sys,itertools
from pathlib import Path
from functools import lru_cache
R=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(R/'sdirk-eight-undetected-five-active-silent-fourth-eighth'))
from finite import *
def I(f):return sum((f[k]/(k+1) for k in range(f.degree()+1)),f[0]*0)
def cp(f,j,W):return W([j(a) for a in f.coeffs()])
def H4(z,A,B):return (A*B-(A+B+A*B)*z+(1+(A+B)/2)*z*z-z**3/3)/(-4*(1+0*z)/3+2*(A+B)-2*A*B)
@lru_cache(None)
def original(fr,tag):
 (ea,et,pa,pt,Q,j,rs),(A,B,m,ha,hb,H,d,ra,rt,ell,a1,b1)=geometry(fr)
 assert rd(rt*ea-ra*et)==rd(d*j) and gcds(ra,rt)==1
 y={'Second':A,'Third':B,'Fourth':ss}[tag];J,E,T=[rd(Az(q,5,y)) for q in (j,ea,et)]
 assert (J.degrees()[4],E.degrees()[2],T.degrees()[2])==((1 if fr=='star' else (2 if tag=='Fourth' else 3)),4,4)
 return J,E,T
def standard(fr,tag,p,v,u,K,W,s):
 J,E,T=[mod(f,p,v,u) for f in original(fr,tag)];g=W.gen();return val(E,W,g,s,W.zero()),val(T,W,g,s,W.zero())
def mass(fr,tag,p,v,u,U,V,g,s):
 X=V.gen();A=U(2+2*v);B=U(2-2*v if fr=='star' else 3+4*v);m=U(0) if fr=='star' else U(1+6*v)/2;pe=[g*A,g*B,g*s,1-g*(1+u),1-g];ind={'Second':0,'Third':1,'Fourth':2}[tag];d=pe[ind];k=U(1+2*u-u*u);hs=[(A-1)/2,(B-1-m)/2,H4(s,A,B)];guard=g
 for a,b in itertools.combinations(pe,2):guard*=a-b
 assert not guard.is_zero();N=V.one()
 for z in pe:N*=X-z
 m0,m1,m2=[I(N*X**j) for j in range(3)];d6=m0*m2-m1*m1;assert not d6.is_zero();guard*=d6
 if not m0.is_zero():f1=[U(0),U(1)];f0=[-m2/m0,-m1/m0];guard*=m0
 else:
  # Decide the parameter in the original field only where it has a residue unit: the alternative
  # affine equation uses m1; unlike putting m0=0 into an original system, it retains the m0 term!
  assert not m1.is_zero();f0=[U(0),U(1)];f1=[-m2/m1,-m0/m1];guard*=m1
 O=[N*(X**2+f1[0]*X+f0[0]),N*(f1[1]*X+f0[1])];lam=V.gen();w=[V([I(z//(X-e)) for z in O]) for e in pe];i,j=[t for t in range(3) if t!=ind]
 def line(e):return ((pe[j]-e)*hs[i]*w[i]+(e-pe[i])*hs[j]*w[j])/(pe[j]-pe[i])
 gap=2*line(pe[3])*w[4]-k*line(pe[4])*w[3];assert gap.degree()==2 and gap.gcd(gap.derivative()).degree()==0;guard*=gap[2]
 wt=int(guard.norm())%p;nn=0
 for f,ex in factors(gap):
  assert ex==1;F,Z,sp,t=extend(U,V,f);Y=Z.gen();D=cp(O[0],sp,Z)+t*cp(O[1],sp,Z);P,rr=divmod(D,Y-sp(d));assert rr.is_zero() and D.degree()==7 and P.degree()==6 and D.gcd(D.derivative()).degree()==0
  W=Z([sum((D[k]/(k-i) for k in range(i+1,8)),F(0)) for i in range(7)]);lw=[cp(z,sp,Z)(t) for z in w];ps=list(map(sp,pe));G=sp(hs[i])*lw[i]+(Y-ps[i])*(sp(hs[j])*lw[j]-sp(hs[i])*lw[i])/(ps[j]-ps[i])
  ge,inv,_=W.xgcd(P);assert ge==1;J=(G**2*inv)%P;h=J[5];assert not h.is_zero()
  # Record norm of all single-site distinctness and denominator leading/unit checks, not just h.
  def norm_mod(f,modulus):
   K=f[0]*0;z=K+1
   for ff,e0 in factors(modulus):
    F0,V0,qp,x=extend(F,Z,ff);y=cp(f,qp,V0)(x)
    assert not y.is_zero();z1=int(y.norm());z*=z1**e0
   return z
  wd=norm_mod(W,P);dd=norm_mod(D.derivative(),D);z=h*wd*dd;wt=wt*int(z.norm())%p;nn+=f.degree()
 assert wt and nn==2;return wt
def run(fr,tag,p,v,u,raw=None,sites=None,jj=None):
 assert (2*v*v-1)%p==0 and (4*v)%p and (u**3-4*u*u-u+2)%p==0 and (3*u*u-8*u-1)%p
 if jj is None:jj=un(mod(original(fr,tag)[0],p,v,u),1)
 J=jj/jj.leading_coefficient();sd=1 if fr=='star' else (2 if tag=='Fourth' else 3);assert J.degree()==sd and J.gcd(J.derivative())==1
 K0=fq_default_ctx(p,1);W0=fq_default_poly_ctx(K0);rec=[];n=0
 for fi,e in factors(J):
  assert e==1;K,W,ip,s=extend(K0,W0,W0(list(map(int,fi.coeffs()))));es=(raw or standard)(fr,tag,p,v,u,K,W,s);g=es[0].gcd(es[1]);assert es[0].degree()==es[1].degree()==g.degree()==4 and g.gcd(g.derivative()).degree()==0
  z=int((es[0][4]*es[1][4]).norm())%p
  for fg,eg in factors(g):
   assert eg==1;U,V,jp,G=extend(K,W,fg);w=(sites or mass)(fr,tag,p,v,u,U,V,G,jp(s));assert w%p;z=z*w%p;n+=fi.degree()*fg.degree()
  assert z;rec.append((fi,z))
 assert n==4*sd;print('entire two-slope fourth and diagonal fields; six-label rank one and seven-label square annihilator',fr,tag,p,v,u,sd,n,2*n,flush=True);return J,rec
