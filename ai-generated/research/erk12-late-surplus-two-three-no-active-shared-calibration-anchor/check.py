#!/usr/bin/env python3
"""Deterministic characteristic-zero factorization and original-operator certificates for both calibration anchors."""
from pathlib import Path
from math import factorial
import importlib.util
import flint
def sibling(name):
 pa=Path(__file__).resolve().parent.parent/name/'check.py'
 spec=importlib.util.spec_from_file_location('source_'+name.replace('-','_'),pa)
 m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
def D5(X):return 132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
def D4(X):return 66*X**4-132*X**3+84*X**2-18*X+1
def calc(typ,md,field,p,h,data,dn):
 C=flint.fq_default_ctx(modulus=flint.fmpz_mod_poly_ctx(p)([int(v) for v in h.coeffs()]),fq_type='FQ_NMOD');R=flint.fq_default_poly_ctx(C);X=R.gen();z=C.gen();one=C.one();zero=C.zero()
 def spec(A,i,vs):
  ma=[max(k[j] for k in A) for j in range(4)];dv={j:[one] for j in vs}
  for j in vs:
   for l in range(ma[j]):dv[j].append(dv[j][-1]*vs[j])
  dd=[zero]*(ma[i]+1)
  for k,v in A.items():
   s=C(int(v)%p)
   for j in vs:
    if k[j]:s*=dv[j][k[j]]
   dd[k[i]]+=s
  return R(dd)
 Pz=3*z*z-15*z+20
 if z*(z-1)*(z-2)*Pz==0:return None,'z'
 e=C(2) if md=='2' else z
 Eqp=(2*e*X-1 if typ=='mid' else D4(e*X));n=spec(dn,2,{0:z}).gcd(Eqp)
 if n.degree()==0:return 'no t',''
 if n.degree()!=1:return None,'multiple t'
 t=-n[0]/n[1];xi=t*e
 fr=spec(data['fr'],1,{0:z,2:t});R3=spec(data['R3'],1,{0:z,2:t});M135=spec(data['M'],1,{0:z})
 if max(fr.degree()-4,R3.degree()-18,M135.degree()-85)<0:return None,'r leaders'
 if (g:=fr.gcd(R3).gcd(M135)).degree()==0:return 'no r',(n.degree(),fr.degree(),R3.degree(),M135.degree())
 if g.degree()!=1:return None,'multiple r'
 r=-g[0]/g[1]
 if r*(r-1)*(r-2)*(r-z)==0:return None,'r collision'
 A=spec(data['A'],3,{0:z,1:r,2:t});Zq=spec(data['Zq'],3,{0:z,1:r,2:t})
 if A.degree()<2 and Zq.degree()<3:return None,'x leaders'
 gx=A.gcd(Zq)
 if gx.degree()==0:return 'no x',''
 if gx.degree()!=1:return None,'multiple x'
 x=-gx[0]/gx[1]
 if x*(x-1)*(x-2)*(x-z)*(x-r)==0:return None,'x collision'
 lam=(8*D5(z*t)/(z*z*Pz)-D5(2*t))/(z-2)
 if lam==0:return None,'lam'
 if D5(2*t)+(e-2)*lam!=0:return 'no marker',''
 W,rem=divmod(-2*X*D5(t*X),(X-e)*(3*lam))
 if rem:raise ValueError('pole')
 K=X*(X-2)*(X-z);Er=(X-1)*K;E=(X-r)*Er
 J=lambda q:R([zero]+[v*pow(i+1,-1,p) for i,v in enumerate(q.coeffs())])
 Br=J(Er);S5=-(X*(z-2)**2+z*z-7*z+12)*Pz.inverse();D=S5+(3+z+r)*C(5).inverse();Bs=J(X*Er)+(5*S5+3+z)*Br
 M=W-5*Br;mr,mx=M(r),M(x)
 if mr*E(x)*D(r)*D(x)==0:return None,'fit'
 Cs=K(r)**2/(2*mr);V=r+r*(r-1)*(2*z+1-3*r-5*Cs);tau=V*(r-2)*(r-z)/mr;Ps=-K*K.derivative()-5*Cs*Er
 delta=(Ps(x)-tau*(mx-5*E(x)))/E(x);psi=Cs-(X-r)*tau-delta*D
 C0=psi*M-K*K*C(2).inverse()-delta*Bs
 other=z if md=='2' else C(2);prior=X*(X-other)*(X-r)*(X-x)
 yy,rem=divmod(C0,prior)
 if rem:return 'advance mismatch',''
 if yy.degree()!=2:return None,'y leader'
 F=X*D5(X);pb,rem=divmod(F,X-xi);assert not rem
 we=-C(4)/C(3) if md=='2' else -z**3*Pz/C(12)
 kap=-3*lam*we/2-F.derivative()(xi)
 B=X*(X-other*t)*(X-r*t)*(X-x*t);mb=lambda f,j:sum((v*(factorial(j)*factorial(i)*pow(factorial(i+j+1),-1,p)%p) for i,v in enumerate(f.coeffs())),zero)
 om_deriv=mb(pb,2)/(1-xi)**2
 ss=[R([kap*mb(X*B,j)+om_deriv*B(xi)*xi*(1-xi)**j,-t*(kap*mb(B,j)+om_deriv*B(xi)*(1-xi)**j)]) for j in range(2,7)]
 aa=[u*C(i).inverse() for u,i in zip(ss,[1,3,8,20])];bb=[u*C(i).inverse() for u,i in zip(ss[1:],[1,3,8,20])]
 P=lambda i,j:aa[i]*bb[j]-aa[j]*bb[i]
 a,b,c=P(2,3),-P(1,3),P(1,2);f,l,m=P(1,2)+P(0,3),-P(0,2),P(0,1)
 dd=a*(f*m-l*l)-b*(b*m-l*c)+c*(b*l-f*c)
 if yy.gcd(dd).degree()==0:return 'chow',[(str(v) if h.degree()<=2 else '*') for v in [z,t,r,x,lam,kap]],yy.degree(),dd.degree()
 return None,'chow overlap'

CASES={
 ('mid','2'):{26:[49,28,33,39,63,90,1],81:[1,1],3:[84,1]},
 ('mid','z'):{30:[10,1],120:[46,74,88,1],6:[28,1]},
 ('quart','2'):{104:[85,1],324:[8,1],12:[60,1]},
 ('quart','z'):{120:[23,1],480:[45,1],24:[24,1]}}
def main():
 data=sibling('erk12-late-surplus-two-three-z3-row-rank').original_polynomials()
 sibling('erk12-late-surplus-two-three-unmarked-shared-complete').symbolic()
 C=flint.fmpz_mpoly_ctx.get(('z','r','t','x'),'lex');z,_,e,_=C.gens()
 raw=C.from_dict(data['fr']).resultant(C.from_dict(data['R3']),'r');raw=raw//raw.content()
 n=raw//(z**29*(z-2)**17);assert raw==n*z**29*(z-2)**17
 facts=n.factor()[1];zz=flint.fmpz_poly([0,1]);p=109
 for (typ,md),sites in CASES.items():
  H=2*e-1 if typ=='mid' else D4(e);ds=[]
  for q,mul in sorted(facts,key=lambda v:v[0].degrees()[0]):
   dz,_,nt,_=q.degrees()
   if not nt:
    assert q in [z-3,3*z-5,9*z*z-46*z+60];continue
   d={}
   for (i,_,j,_),v in q.to_dict().items():
    k=(i+(nt-j if md=='z' else 0),0,j,0)
    d[k]=d.get(k,0)+int(v)*(1 if md=='z' else 2**(nt-j))
   nq=C.from_dict(d).resultant(H,'t');dd=nq.to_dict()
   pol=flint.fmpz_poly([dd.get((i,0,0,0),0) for i in range(nq.degrees()[0]+1)])
   ff=pol.factor()[1];gates=[(g,n) for g,n in ff if g!=zz];assert len(gates)==1
   f,num=gates[0];assert num==1 and f.degree() in sites;df=f.degree();ds.append(df)
   red=flint.nmod_poly([int(s)%p for s in f.coeffs()],p);h=flint.nmod_poly(sites[df],p)
   assert red.degree()==df and not red%h and h.factor()[1]==[(h,1)] and red.derivative().gcd(h).degree()==0
   out=calc(typ,md,f,p,h,data,n.to_dict())
   if dz in (3,26):
    assert out==('no r',(1,3,16,85) if dz==3 else (1,4,18,85))
   else:assert dz==81 and out[0]=='chow' and out[2:]==(2,6)
   print(typ,'anchor',md,'number-field degree',df,'place degree',h.degree(),':',out[0])
  assert set(ds)==set(sites)
 print('both original calibration anchors excluded for all five nonzero shared roots on the specified (2,3) chart')
if __name__=='__main__':main()
