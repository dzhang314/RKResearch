"""Independent projective prefix pairs; only the genuine row scale and signed beta-column factors have been removed."""
from flint import nmod_poly as FF,fmpz_mod_mpoly_ctx as MC
from functools import reduce
from math import factorial
import sys,time
from pathlib import Path
R=Path(__file__).resolve().parent.parent;sys.path.insert(0,str(R/'sdirk-eight-depth-nine-first-ratios-algebraically-dependent'));import algebra as s
o=s.o
def add(x,y):return [(x[i]if i<len(x)else 0)+(y[i]if i<len(y)else 0)for i in range(max(len(x),len(y)))]
def sc(a,w):return [x*w for x in a]
def rawinc(p,g,u,v,A,D,raw=True,say=False,solved=None):
 z=v*0;un=z+1;rat=lambda a,b:a*pow(int(b)%p,-1,p)%p;U=u;u=u+z;inv2=pow(2,-1,p);inv3=pow(3,-1,p)
 h=o.head(g,u);r=o.head(g,v);Nh=o.N(h,g);Nr=o.N(r,g)
 an,ad=A;dn,dd=D;e2=add(sc(o.C(h),ad),sc(h,-an));r2=add(sc(o.C(r),dd),sc(r,-dn));integ=o.integral
 B=integ(Nh,Nr);K=integ(o.C(Nh),Nr);W=integ(o.N(Nh,g),Nr);tn=integ(o.N(e2,g),Nr);tr=integ(o.N(Nh,g),r2)
 def prop(y,d):
  return y,d
 X3=prop(an,ad);X6=prop(dd-dn,dd);X4=prop(W*integ(o.C(Nh),r2)-tr*K,W*integ(Nh,r2)-tr*B);X5=prop(W*integ(o.C(e2),Nr)-tn*K,W*integ(e2,Nr)-tn*B)
 rho=prop(tn,ad*W)
 if solved:X4,X5,rho=solved
 ls=[(g*(1+u),un),(g*(1+2*u),un),X3,X4,X5,X6];bg=1+2*v-v*v;k=4*v-bg*(2-v);ss=3*v-2
 # k*T terms in powers of Y; no division by k or a signed weight
 tg=[2*ss*(1+v)-2*k,-2*ss*(2+v)+4*k,2*ss-k];t0,t1,t2=tg
 DD=[-6*k-3*bg*t1-2*t2*(bg-1),6*k-2*t2*(bg+1)];NN=[-6*t0,6*(t0-t1),3*t1-6*t2,2*t2];BB=6*bg*k
 # Original T=(X-1-u)(X-1-2u)/(2u²); fixed Fp base
 to=[rat((1+U)*(1+2*U),2*U*U),rat(-2-3*U,2*U*U),rat(1,2*U*U)];eps=(6-2*to[2])%p
 P6=[-6*to[0],6*(to[0]-to[1]),3*to[1]-6*to[2],2*to[2]]
 def hom(c,n,d):return sum(a*n**i*d**(len(c)-i-1)for i,a in enumerate(c))
 def mulmark(poly,n,d):return [(0 if j>=len(poly)else -n*poly[j])+(0 if j==0 else j*d*poly[j-1])for j in range(len(poly)+1)]
 mat=[]
 for i,(n,d)in enumerate(ls[:4]):
  P=[un]
  for l,(nl,dl)in enumerate(ls[:5]):
   if l!=i:P=mulmark(P,nl,dl)
  n6,d6=ls[5];e=g*d*integ(mulmark(P,n6,d6),r);f=(n*d6-d*n6)*integ(o.N(P,g),r);dd=g*d;y=d-n
  e=integ(mulmark(P,n6,d6),r);be=BB*f-hom(DD,y,dd)*e;ze=6*hom(tg,y,dd)*f-hom(NN,y,dd)*e;ph=hom(P6,n,dd)
  if i<3:row=[ph*be,eps*dd*ze,eps*y*ze]
  else:
   an,ad=X3;ad=g*ad;tn0,td=rho;ph=tn0*ad*ph-6*td*(n*ad-an*dd)*hom(to,n,dd);row=[ph*be,eps*ad*tn0*dd*ze,eps*ad*tn0*y*ze]
  if say:print('rowdeg',i,[e.degrees()if hasattr(e,'degrees')else e.degree()for e in row],flush=True)
  assert raw
  mat.append(row)
 ds=[s.det(mat[:i]+mat[i+1:]) for i in range(4)];return ds,ls,mat
