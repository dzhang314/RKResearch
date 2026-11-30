from arith import *
from flint import fmpq_mpoly_ctx,fmpq,fmpz_mpoly_ctx,fmpz_poly,fmpq_poly
from functools import lru_cache
from math import gcd,lcm,factorial
import gzip,json
from pathlib import Path
@lru_cache(None)
def source():
 E,q0,q1,_,_,ds=raw();C=fmpq_mpoly_ctx.get(('u','g','s','v'));u,g,s,v=C.gens();rel=v*v-fmpq(1,2);one=C.constant(1);zero=one-1;can=lambda z:z%rel
 def transfer(z):
  d=z.to_dict();return C.from_dict({(0,k,i,t):w for (j,i,k,n,t),w in d.items() if not (n or j)})
 E,q0,q1=map(transfer,(E,q0,q1));q0=can(g*q0);a=2+2*v;b=2-2*v;y=(3*s-1)/2;x=1-g;c=x-g*u;d=x-2*g*u;k=1+2*u-u*u;H=-2+u+4*u*u-u**3;J=4*u**3-12*u*u+3*u+2;L=[1,-20,90,-140,70];leg=lambda z:can(polval(L,z));q=lambda z:can(q0+q1*z)
 def ex(z,v):qq,rr=divmod(z,v);assert not rr;return qq
 T=ex(can(H*leg(d)*q(c)*q(x)+2*J*leg(c)*q(d)*q(x)-k*J*leg(x)*q(c)*q(d)),u*u)
 ml=fmpq_poly(L)/70;lm=ml.coeffs();W=fmpq_poly([sum(lm[j]/(j-i) for j in range(i+1,5)) for i in range(4)]);_,wi,_=W.xgcd(ml)
 def rem(z):
  z=z.copy()
  for j in range(len(z)-1,3,-1):
   h=z[j]
   for i in range(4):z[j-4+i]-=lm[i]*h
  return [can(z0) for z0 in (z+[zero]*4)[:4]]
 A=can(k*leg(x)*q(c));B=can(leg(c)*q(x));rho=[-c*A+x*B,A-B];pegs=[g*a,g*s,g*y,x,c,d];G=[one]
 for z in pegs:G=list(map(can,mulplain(G,[-z,one])))
 V=rem(mulplain(mulplain(rho,mulplain([q0,q1],[q0,q1])),list(wi.coeffs())));M=[rem([zero]*j+G) for j in range(3)]+[V]
 def m(i,j,a,b):return can(M[a][i]*M[b][j]-M[a][j]*M[b][i])
 F=zero
 for i,j in itertools.combinations(range(4),2):
  n,l=[k for k in range(4) if k not in (i,j)];F+=can((-1)**(i+j+1)*m(0,1,i,j)*m(2,3,n,l))
 F=ex(ex(can(F),u),leg(x));lg=lambda z:leg(z);pole=can(sum((L[i]*(-q0)**i*q1**(4-i) for i in range(5)),zero));A,S,Y=map(leg,(g*a,g*s,g*y))
 print('original linear arithmetic two-coordinate grades',E.degrees(),T.degrees(),F.degrees(),flush=True)
 return E,T,F,{'g':g,'pole':pole,'qx':q(x),'aG':A,'sG':S,'yG':Y,'q1':q1,'qy':q(g*y)}
def base(z):
 ds=z.to_dict();den=lcm(*[int(w.q)*(2 if v else 1) for (j,i,k,v),w in ds.items()]);return den,{m:int(w.p)* (den//(int(w.q)*(2 if m[-1] else 1))) for m,w in ds.items()}
def proth():
 for k in range(2**17+1,2**21,2):
  p=(k<<40)+1
  for a in (3,5,7,11,13,17,19,23,29,31):
   if pow(a,(p-1)//2,p)==p-1:
    z=pow(a,(p-1)//8,p);dd=(z+pow(z,-1,p))%p;assert dd*dd%p==2;yield p,a,dd;break
def direct(B,p,sign):
 C=nmod_mpoly_ctx.get(('u','g','s'),p);d={}
 for (j,i,k,v),a in B.items():j0=(j,i,k);d[j0]=(d.get(j0,0)+a*(sign if v else 1))%p
 return C.from_dict(d)
def liftresultant():
 E,T,F,guards=source();dt,at=base(T);df,af=base(F);bnd=(1<<7)*factorial(14)*sum(map(abs,at.values()))**9*sum(map(abs,af.values()))**5;N=(296+1)*(129+1);a,b=[0]*N,[0]*N;M=1;ps=[]
 for p,w,delta in proth():
  if dt*df%p==0:continue
  rr=[];st=monotonic()
  for sg in (delta,-delta):
   t,f=direct(at,p,sg),direct(af,p,sg);assert t.degrees()[0]==5 and f.degrees()[0]==9;r=t.resultant(f,0);c=r.to_dict();assert r.degrees()[1:]<=(296,129);v=[0]*N
   for (l,i,j),z in c.items():assert l==0 and i<=296 and j<=129;v[130*i+j]=int(z)
   rr.append(v)
  ivm=pow(M,-1,p);i2=pow(2,-1,p);i2d=pow(2*delta,-1,p);v,z=rr
  for i,(z0,z1) in enumerate(zip(v,z)):
   a[i]+=M*((((z0+z1)*i2-a[i])*ivm)%p);b[i]+=M*((((z0-z1)*i2d-b[i])*ivm)%p)
  ps.append((p,w,delta));M*=p
  if M>2*bnd:break
 assert M>2*bnd;out=[];C=fmpz_mpoly_ctx.get(('g','s'))
 for col in (a,b):
  cs=[z if 2*z<=M else z-M for z in col];assert max(map(abs,cs))<=bnd;out.append(C.from_dict({divmod(i,130):z for i,z in enumerate(cs) if z}))
 cont=gcd(int(out[0].content()),int(out[1].content()));A,B=[q//cont for q in out];print('true original bivariate resultant',len(ps),(2*bnd).bit_length(),M.bit_length(),int(cont).bit_length(),A.degrees(),B.degrees(),flush=True)
 return A,B,((2*bnd).bit_length(),ps)
