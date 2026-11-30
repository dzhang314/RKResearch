"""Uniform étale lift and actual chronological test on the complete resultant support."""
from physical import *
from itertools import product
from hashlib import sha256
PPL=((20353,(2922,17431)),(28921,(6095,22826)))
def fres(A,B):
 K=A.context().base_field();m=A.degree();n=B.degree()
 if m<0 or n<0:return K(0)
 if n==0:return B[0]**m
 if m<n:return (-1)**(m*n)*fres(B,A)
 r=A%B
 if r.is_zero():return K(0)
 return (-1)**(m*n)*B[n]**(m-r.degree())*fres(B,r)
def residues(p,v,sh,E,f,F,good,guards,red,nn,params,crt):
 q0,q1,n,d,ds=params;smooth=[];boundary=[];choices=Counter();used={nm:red(Z) for nm,Z in guards if nm in ('diag','qx','pole')};FG=good;B=F
 for pol in [FG]:assert pol.degree()==293 and pol.gcd(pol.derivative())==1
 FB=F.gcd(nn(used['diag'])*nn(used['qx'])*nn(used['pole']));FB=FB//FB.gcd(FB.derivative());FB=FB/FB.leading_coefficient();assert FB.degree()==190 and FB.gcd(FG)==1;W0=F
 for z0 in (FB,FG):
  while (g:=W0.gcd(z0)).degree()>0:W0=W0//g
 assert W0.degree()==0
 for is_regular,prod0 in [(True,FG),(False,FB)]:
  PP=prod0/prod0.leading_coefficient()
  for ft,mu in PP.factor()[1]:
   assert mu==1;K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,ft.coeffs()))));Q=fq_default_poly_ctx(K);Z=Q.gen();t=K.gen() if ft.degree()>1 else K(-int(ft[0]));e=evM(E,t,Z);gP=evM(f,t,Z);hh=e.gcd(gP);assert hh.degree()==1;g=-hh[0]/hh[1];s=t-sh*g;y=(3*s-1)/2
   if is_regular:
    assert all(not evM(red(z),t,g).is_zero() for nm,z in guards);uu,raw,cut,rem,pegs=physical(True,v,p,Q,g,s,y,*[evM(z,t,g) for z in (n,d,q0,q1)],ds)
    assert uu.degree()==2 and raw.degree()==5 and rem.is_zero() and cut.degree()==2;assert all(not uu(z).is_zero() for z in (K(2+2*v),s,y)) and raw.gcd(uu)==1;zval=fres(uu,cut);assert not zval.is_zero();smooth.append((ft,int((uu[2]*zval).norm())))
   else:
    h=Z-g
    for nm in ('diag','pole','qx'):
     vv=evM(used[nm],t,Z)
     if e.gcd(vv)!=h:continue
     dz=e.derivative()(g);assert not dz.is_zero();ww=fres(e//h,vv//h);assert not ww.is_zero();boundary.append((ft,int((ww*dz).norm())));choices[nm]+=ft.degree();break
    else:assert False
 assert sum(h.degree() for h,z in smooth)==293 and sum(h.degree() for h,z in boundary)==190 and sorted(choices.values())==[5,37,148]
 g0=FG/FG.leading_coefficient();print('complete original scalar lift, forbidden etale placements and genuine sixth remainders',p,v,sh,'regular',293,'three disjoint forbidden degrees',sorted(choices.items()),flush=True)
 return [(g0,crt(g0,smooth)),(FB,crt(FB,boundary))]
