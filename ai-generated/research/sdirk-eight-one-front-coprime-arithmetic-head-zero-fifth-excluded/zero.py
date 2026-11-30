"""Original zero-amplitude fourth/fifth clocks; both arithmetic literal placements reconstructed independently."""
from pathlib import Path
import sys
RR=Path(__file__).resolve().parent.parent;sys.path.insert(0,str(RR/'sdirk-eight-one-front-coprime-full-clock-finite'))
import heads as H
import sympy as sy
from flint import nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from functools import lru_cache
from collections import Counter
@lru_cache(None)
def shape():
 out=[]
 for slot in (0,1):
  _,K,T0,T1,A0,A1,ds=H.directfield(False,slot);a=H.expr(ds[5]);hs=H.term(ds[-1],H.s);t=H.divide(T0,H.can(hs*(H.s-a)));v=H.divide(A0,H.can(hs*(H.s-a)));assert t.degrees()[:2]==(4,1) and v.degrees()[:2]==(3,1);ratio=H.expr(ds[-1][-1]);q=H.can(v-ratio*t);assert q.degrees()[1]<1;out.append((H.cf(t,1,0),H.cf(t,1,1),q,ds))
 assert out[0][:3]==out[1][:3]
 u,j,f,ds=out[0];y=sy.Symbol('y');c=sy.Poly(H.seval(f),y,extension=sy.sqrt(2)).monic();m=sy.Poly(H.seval(j),y,extension=sy.sqrt(2));assert c.gcd(m).degree()==0 and c.nth(0)!=0
 rho=sy.sqrt(2);E4=y**4+(-18-6*rho)*y**3+(132+78*rho)*y*y-(300+204*rho)*y+120+84*rho;assert c==sy.Poly(E4,y,extension=rho)
 print('original arithmetic zero-fifth unique fourth equation, both actual literal orientations',c.degree(),m.degree(),'gcd',0,flush=True);return out[0]
def pol(z,p,v):
 d=z.to_dict();a=[0]*(1+max(i for i,j,k,n,l in d))
 for (i,j,k,n,l),q in d.items():assert j==k==n==0;a[i]=(a[i]+int(q.p)*pow(int(q.q),-1,p)*v**l)%p
 return nmod_poly(a,p)
def ev(c,z):return sum((z**i*int(a) for i,a in enumerate(c.coeffs())),0*z)
def fres(A,B):
 K=A.context().base_field();m=A.degree();n=B.degree()
 if m<0 or n<0:return K(0)
 if n==0:return B[0]**m
 if m<n:return (-1)**(m*n)*fres(B,A)
 r=A%B
 if r.is_zero():return K(0)
 return (-1)**(m*n)*B[n]**(m-r.degree())*fres(B,r)
def run(p,v):
 u,b0,e,ds=shape();a0,sl,f=[pol(z,p,v) for z in (u,b0,e)];ff=f/f.leading_coefficient();assert ff.degree()==4 and ff.gcd(ff.derivative())==ff.gcd(sl)==1
 L=nmod_poly([1,-20,90,-140,70],p);gs=sorted(int(w) for w,e in L.roots());assert len(gs)==4
 def sc0(z):return sum((int(a.p)*pow(int(a.q),-1,p)*v**k for (i,j,l,n,k),a in H.expr(z).to_dict().items()),0)%p
 aa,bb,m,ha,hb=map(sc0,ds[:5]);hc=list(map(sc0,ds[-1]));out={(slot,re):[] for slot in (0,1) for re in ('Star','Arithmetic')}
 for ft,j in ff.factor()[1]:
  K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,ft.coeffs()))));Q=fq_default_poly_ctx(K);U=Q.gen();y=K.gen() if ft.degree()>1 else K(-int(ft[0]));s=-ev(a0,y)/ev(sl,y);hs=sum((z*s**i for i,z in enumerate(hc)),y*0);a,b,hA,hB=map(K,(aa,bb,ha,hb));payload={k:K(1) for k in out}
  for rv in gs:
   r=K(rv);g=r/y;LQ=Q(list(map(int,L.coeffs())));leg=lambda z:LQ(z);x=1-g;c=x-g*U
   for slot,(A,hact) in enumerate(((a,hA),(b,hB))):
    q0=g*(s*hs*leg(g*A)-A*hact*leg(g*s));q1=hact*leg(g*s)-hs*leg(g*A);q=lambda z:q0+q1*z;k=1+2*U-U**2;guards=[y,ev(sl,y),g,s-a,s-b,y-A,y-s,hs,leg(x),q1,q(x),q(r),q(g*A),q(g*s),leg(-q0/q1),x-r];gu=K(1)
    for u0 in guards:gu*=u0
    assert not gu.is_zero();v0=(r-c)*k*leg(x)*q(c)+(x-r)*leg(c)*q(x);P,rd=divmod(v0,U*(r-c));assert rd.is_zero() and P.degree()==2
    for rear in ('Star','Arithmetic'):
     d=x-g*(2-U if rear=='Star' else 2*U)
     if rear=='Star':z=(2-U)*leg(c)*q(d)*q(x)-U*leg(d)*q(c)*q(x)+2*(U-1)*k*leg(x)*q(c)*q(d);den=U*(U-1)*(U-2);dg=2
     else:h=-2+U+4*U*U-U**3;j0=4*U**3-12*U*U+3*U+2;z=h*leg(d)*q(c)*q(x)+2*j0*leg(c)*q(d)*q(x)-k*j0*leg(x)*q(c)*q(d);den=U*U;dg=5
     t,rd=divmod(z,den);assert rd.is_zero() and t.degree()==dg and t.gcd(P)==1;det=fres(t,P);assert not det.is_zero();payload[slot,rear]*=gu*t[dg]*P[2]*det
  for k,data in payload.items():out[k].append((ft,int(data.norm())))
 print('four Gaussian nodes and all four fifth-cover branches per embedding, two actual front slots and two rears',p,v,16,'star resultant grade 2/2; arithmetic 5/2',flush=True);return ff,out
