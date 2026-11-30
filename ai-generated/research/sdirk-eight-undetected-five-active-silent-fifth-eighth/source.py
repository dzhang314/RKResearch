"""Physical five-site Hankel, two genuine fifth lines, and actual zero-amplitude sixth. No coprime or nine-distinct hypothesis."""
from pathlib import Path
import sys
from flint import *
from collections import Counter
sys.path.append(str(Path(__file__).resolve().parent.parent/'sdirk-eight-silent-one-eight-reverse-live-quadratic-T-zero-l3-silent8-closed'))
from zero_local import extend,factors
def leg(x):return x**4-2*x**3+9*x*x/7-2*x/7+(1+0*x)/70
def mul(f,vs):
 for v in vs:f*=v
 return f
def lag(X,pegs,vs):
 f=0*X;N=f+1
 for i,h in zip(pegs,vs):f+=N*(h-f(i))/N(i);N*=X-i
 return f
def mom(g,a,b,c):
 e1=a+b+c;e2=a*b+b*c+c*a;e3=a*b*c;o=0*g+1
 ms=[o/(j+4)-e1/(j+3)+e2/(j+2)-e3/(j+1) for j in range(5)];m0,m1,m2,m3,m4=ms;p=m0*m2-m1*m1;z=m1*m3-m2*m2;k=m1*m2-m0*m3
 return p*m4+k*m3+z*m2,p,k,z
def cast(P,f,i):return P([i(x) for x in f.coeffs()])
def phase(p,v,u,fr):
 K0=fq_default_ctx(p,1);V=fq_default_poly_ctx(K0);x=V.gen();A0=K0(2+2*v);B0=K0(2-2*v if fr=='star' else 3+4*v);m0=K0(0) if fr=='star' else K0(1+6*v)/2;ha0=(A0-1)/2;hb0=(B0-1-m0)/2
 H=x**3-3*(1+(A0+B0)/2)*x*x+3*(A0+B0+A0*B0)*x-3*A0*B0;counts=Counter();records=[];base=nmod_poly([int(z) for z in H.coeffs()],p);assert H.degree()==3 and H.gcd(H.derivative()).degree()==0 and (2*v**2-1)%p==0 and (u**3-4*u*u-u+2)%p==0 and (3*u*u-8*u-1)%p!=0
 for f,em in factors(H):
  K,P,ip,s=extend(K0,V,f);A,B,m,ha,hb=map(ip,(A0,B0,m0,ha0,hb0));g=P.gen();t=1-g;c=t-g*u
  D,det,kk,nn=mom(g,g*s,c,t);assert em==1 and D.degree()==9 and D.gcd(D.derivative()).degree()==0 and D.gcd(det).degree()==0;aggregate=1
  for j,ej in factors(D):
   U,W,jp,G=extend(K,P,j);a,b,m1,h1,h2,s1=map(jp,(A,B,m,ha,hb,s));ell=W.gen();I=cast(W,det,jp)(G)
   assert ej==1 and not I.is_zero()
   N2=(G*ell)**2+(cast(W,kk,jp)(G)*G*ell+cast(W,nn,jp)(G))/I;L=leg(G*ell);f0=G*G*(b-a)*(s1-a)*(s1-b)*L(s1)
   assert not f0.is_zero();f0*=I*jp(D[9])
   z0,z1=s1-1,s1*s1/2-s1;ka=(b*z0-z1)/(b-a);kb=z0-ka
   alA=(ka*h1+kb*h2)/L(s1);alT=(s1**3-s1**4/4+ka*a**3+kb*b**3)/L(s1)
   la=lag(ell,[a,b],[L(a)/h1,L(b)/h2]);lA=lag(ell,[a,b],[U(1),(h2+m1*h1)/h2]);lT=lag(ell,[a,b],[(a**3-a**4/4+2*h1)/h1,(b**3-b**4/4+2*h2+m1*a**3)/h2])
   pe=[a,b,s1];haL=lag(ell,pe,[h1,h2,U(0)]);xt=lag(ell,pe,[z**3 for z in pe]);N=mul(W.one(),[ell-i for i in pe])
   def rd(h):
    mom=[ell-1-2*h,ell**2/2-ell-2*h,ell**3/3-ell**2-4*h/3]
    return h+sum((mom[j]*haL[j] for j in range(3)),W.zero())-(lA*h+alA*(L-la*h)),2*h+ell**3-ell**4/4+sum((mom[j]*xt[j] for j in range(3)),W.zero())-(lT*h+alT*(L-la*h))
   wa,wt=rd(U(0));aa,at=rd(U(1));aa-=wa;at-=wt;J,rr=divmod(wa*at-wt*aa,N);assert rr.is_zero()
   rep=any(aa(i).is_zero() and at(i).is_zero() for i in pe);coll=J.gcd(N).degree()
   assert not rep and coll==0 and J.degree()==2 and J.gcd(J.derivative()).degree()==0
   for i in pe:f0*=aa(i) if not aa(i).is_zero() else at(i)
   f0*=J[2];counts['fourth/diagonal']+=f.degree()*j.degree()
   for k,ek in factors(J):
    Y,Z,kp,y=extend(U,W,k);gg=kp(G);Q=cast(Z,N2,kp);A1,B1,s2,ha1,hb1=map(kp,(a,b,s1,h1,h2));aa1,at1,wa1,wt1=[cast(Z,z,kp)(y) for z in (aa,at,wa,wt)]
    assert ek==1 and not (aa1.is_zero() and at1.is_zero())
    h5=-wa1/aa1 if not aa1.is_zero() else -wt1/at1
    assert y not in (A1,B1,s2) and aa1*h5+wa1==at1*h5+wt1==Y(0)
    X=Z.gen();Hq=lag(X,[A1,B1,s2,y],[ha1,hb1,Y(0),h5]);M=[X-1,X*X/2-X,X**3/3-X**2,X**4/4-X**3+kp(alT)*leg(gg*X)]
    delta=sum((Hq[j]*M[j] for j in range(4)),Z.zero())-kp(alA)*leg(gg*X)
    assert Q.degree()==2 and delta.degree()<=4 and delta.gcd(Q).degree()==0
    dd=delta%Q;uz=(dd[0]**2-dd[0]*dd[1]*Q[1]/Q[2]+dd[1]**2*Q[0]/Q[2])*Q[2]**4
    z=kp(f0)*uz*(aa1 if not aa1.is_zero() else at1)*(y-A1)*(y-B1)*(y-s2)
    assert not z.is_zero();aggregate=aggregate*int(z.norm())%p;counts['fifth']+=f.degree()*j.degree()*k.degree()
  assert aggregate;records.append((nmod_poly([int(z) for z in f.coeffs()],p),aggregate))
 assert counts=={'fourth/diagonal':27,'fifth':54};print('original literal',fr,p,v,u,'complete cubic fourth; 27 full diagonal and 54 full fifth readings; both missing-node sixth choices excluded, nonzero duplicate pivots',flush=True)
 return base,records
