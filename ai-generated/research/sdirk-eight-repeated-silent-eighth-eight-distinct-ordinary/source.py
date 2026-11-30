"""Original degree-thirteen and degree-nine terminal polynomials in the full coefficient algebra."""
from pathlib import Path
import itertools,sys,importlib.util
from functools import lru_cache
from flint import fmpq_mpoly_ctx,fmpq,nmod_poly,fq_default_ctx,fq_default_poly_ctx
HERE=Path(__file__).resolve().parent
# Only generic finite extension/monic factor, Lagrange and literal moment helpers.
spec=importlib.util.spec_from_file_location('five_literal',HERE.parent/'sdirk-eight-undetected-five-active-silent-fifth-eighth/direct.py')
lit=importlib.util.module_from_spec(spec);spec.loader.exec_module(lit)
extend,factors,ips,prod,cast=lit.extend,lit.factors,lit.ips,lit.prod,lit.cast
Q=fmpq
C=fmpq_mpoly_ctx.get(('v','u','g','Z'),ordering='lex');v,u,g,Z=C.gens();one=C.constant(1)
def rd(f):return (f%(v**2-Q(1,2)))%(u**3-4*u**2-u+2)
def mon(a):
 j=a-(1+0*a)/2;q=j*j-(1+0*a)/12;c=j*(q-(1+0*a)/15);l=j*c-9*q/140
 return j,q,c,l
def ker(a,b):
 a1,a2,a3,_=mon(a);b1,b2,b3,_=mon(b);return 1+12*a1*b1+180*a2*b2+2800*a3*b3
def l4(X):return mon(X)[3]
def head(v,fr):
 A=2+2*v;B=2-2*v if fr=='star' else 3+4*v;m=0*v if fr=='star' else (1+6*v)/2;return A,B,m,(A-1)/2,(B-1-m)/2
def H(z,A,B):
 return A*B-(A+B+A*B)*z+(1+(A+B)/2)*z*z-z**3/3
def Hden(A,B):return -4*(1+0*A)/3+2*(A+B)-2*A*B
def gp(A,B,g,u):return g*A,g*B,1-g*(1+u),1-g,1-g*(1+2*u)
@lru_cache(None)
def source(fr):
 A,B,m,ha,hb=head(v,fr);ia,ib=4*v-2,(-4*v-2 if fr=='star' else 4*(3-2*v)/7)
 assert rd(ha*ia)==rd(hb*ib)==1 and rd(Hden(A,B))!=0
 a,b,c,x,r=gp(A,B,g,u);k=1+2*u-u*u
 def gap(fun):
  fa=rd(fun(a));fb=rd(fun(b));t=lambda z:rd((b-z)*fa*ia+(z-a)*fb*ib)
  return rd(2*rd(fun(c))*t(x)-k*rd(fun(x))*t(c))
 G=gap(lambda x:rd(ker(x,r)));G0=gap(l4);HR=rd(A*B*g**3-(A+B+A*B)*r*g*g+(1+(A+B)/2)*r*r*g-r**3/3);R=rd(l4(r))
 assert [q.degrees()[2] for q in (G,G0,HR,R)]==[13,9,3,4]
 # The reproducing coordinate comes from the inverse rational moment matrix, not a normalizing physical weight.
 hi=[[16,-120,240,-140],[-120,1200,-2700,1680],[240,-2700,6480,-4200],[-140,1680,-4200,2800]]
 assert all(sum(Q(hi[i][k],j+k+1) for k in range(4))==int(i==j) for i in range(4) for j in range(4))
 assert (ker(Z,g)-sum(hi[i][j]*Z**i*g**j for i in range(4) for j in range(4))).is_zero()
 return G,G0,HR,R
def mod(f,p,v,u):
 vv=[0]*(f.degrees()[2]+1)
 for (i,j,k,l),a in f.to_dict().items():
  assert l==0;vv[k]=(vv[k]+int(a.p)*pow(int(a.q),-1,p)*pow(v,i,p)*pow(u,j,p))%p
 return nmod_poly(vv,p)
def nmod(f,p):return nmod_poly([int(c) for c in f.coeffs()],p)
def basecheck(p,v,u):
 assert (2*v*v-1)%p==0 and (4*v)%p and (u**3-4*u*u-u+2)%p==0 and (3*u*u-8*u-1)%p
def syl23(F,R):
 assert F.degree()==2 and R.degree()<=3;B=R%F;t=F[2];return t**3*(B[0]**2-B[0]*B[1]*F[1]/t+B[1]**2*F[0]/t)
def recurrence(fr,p,v0,u0):
 basecheck(p,v0,u0);G,G0,HR,R=map(lambda z:mod(z,p,v0,u0),source(fr));K=fq_default_ctx(p,1);P=fq_default_poly_ctx(K);X=P.gen()
 assert [z.degree() for z in (G,G0,HR,R)]==[13,9,3,4] and G.gcd(G.derivative()).degree()==0
 assert G.gcd(HR)==1 and G0.gcd(R)==1 and G.gcd(R)==1
 cs=[];n=0;H0=G/G.leading_coefficient()
 for fi,e in factors(H0):
  assert e==1;U,W,ip,g=extend(K,P,P(list(map(int,fi.coeffs()))));Z=W.gen();A,B,m,ha,hb=head(U(v0),fr);u=U(u0);a,b,c,x,r=gp(A,B,g,u);k=1+2*u-u*u;L=lambda z:l4(z);V=lambda z:ker(z,r);T=lambda z:(b-z)*V(a)/ha+(z-a)*V(b)/hb
  pe=[a,b,c,x];tau=T(Z)[1];gu=prod(U(1),[V(i) for i in pe]+[pe[i]-pe[j] for i in range(4) for j in range(i)]+[g,tau,Hden(A,B)]+[e-r for e in pe])
  assert not gu.is_zero() and (2*V(c)*T(x)-k*V(x)*T(c)).is_zero()
  J=ips(Z,pe,[-(e-r)*T(e)**2*L(e)/V(e) for e in pe]);D,rem=divmod((Z-r)*T(Z)**2*L(Z)+V(Z)*J,prod(W.one(),[Z-j for j in pe]));assert rem.is_zero() and D.degree()==3
  F,rem=divmod((b-a)*V(g*Z)-H(Z,A,B)*T(g*Z)/Hden(A,B),(Z-A)*(Z-B));assert rem.is_zero() and F.degree()==2
  third=D.compose(g*Z);res=syl23(F,third);assert third.degree()==3 and F.gcd(third).degree()==0 and not res.is_zero()
  wt=gu*F[2]*third[3]*res;nf=int(wt.norm());assert nf%p;cs.append((fi,nf));n+=fi.degree()
 assert n==13
 print(fr,p,v0,u0,'exact reduced degree-13 kernel gate, degree-9 pure gate, all fourth resultants',n,[(a.degree(),b) for a,b in cs],flush=True)
 return H0,cs,G0,R,HR
