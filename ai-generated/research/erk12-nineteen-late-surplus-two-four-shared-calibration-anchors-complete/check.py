#!/usr/bin/env python3
"""Exact q4 moment-law tests at the four inherited surviving calibration-anchor fields."""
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
def calc(typ,md,p,h,data,dn):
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
 def chow(aa,bb):
  P=lambda i,j:aa[i]*bb[j]-aa[j]*bb[i]
  a,b,c=P(2,3),-P(1,3),P(1,2);f,l,m=P(1,2)+P(0,3),-P(0,2),P(0,1)
  return a*(f*m-l*l)-b*(b*m-l*c)+c*(b*l-f*c)
 B5=B*(X-xi)
 aa=[mb(B5,j)/C(j) for j in range(2,6)]
 bb=[mb(B5,j+1)/C(j) for j in range(2,6)]
 minors=[aa[0]*aa[2]-aa[1]**2,aa[0]*aa[3]-aa[1]*aa[2],aa[1]*aa[3]-aa[2]**2]
 H6=chow(aa,bb)
 assert all(minors) and H6
 om_deriv=mb(pb,2)/(1-xi)**2
 ss=[R([kap*mb(X*B,j)+om_deriv*B(xi)*xi*(1-xi)**j,-t*(kap*mb(B,j)+om_deriv*B(xi)*(1-xi)**j)]) for j in range(2,7)]
 aa=[u*C(i).inverse() for u,i in zip(ss,[2,3,4,5])]
 bb=[u*C(i).inverse() for u,i in zip(ss[1:],[2,3,4,5])]
 dd=chow(aa,bb)
 assert yy.gcd(dd).degree()==0 and yy.degree()==2
 print(typ,'anchor',md,'place degree',h.degree(),'inlet',[str(v) for v in [z,t,r,x,lam,kap]],'B5 minors',[str(v) for v in minors],'B6 det',str(H6),'B7 degrees',yy.degree(),dd.degree(),'gcd',yy.gcd(dd).degree())
 return True

CASES={
 ('mid','2'):[1,1],
 ('mid','z'):[46,74,88,1],
 ('quart','2'):[8,1],
 ('quart','z'):[45,1]}
def main():
 data=sibling('erk12-late-surplus-two-three-z3-row-rank').original_polynomials()
 C=flint.fmpz_mpoly_ctx.get(('z','r','t','x'),'lex');z,_,e,_=C.gens()
 raw=C.from_dict(data['fr']).resultant(C.from_dict(data['R3']),'r');raw=raw//raw.content()
 n=raw//(z**29*(z-2)**17);assert raw==n*z**29*(z-2)**17
 for (typ,md),site in CASES.items():
  h=flint.nmod_poly(site,109)
  assert h.factor()[1]==[(h,1)]
  assert calc(typ,md,109,h,data,n.to_dict()) is True
 print('all four inherited surviving calibration-anchor fields excluded for every first12 distinct clean count')
if __name__=='__main__':main()
