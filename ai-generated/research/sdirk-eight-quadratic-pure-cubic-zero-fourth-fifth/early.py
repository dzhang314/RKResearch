from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-quadratic-pure-cubic-one-shared-all-placements'))
from source import *
def base(f,p,V,W):
 d={}
 for (y,s,g,v,w),h in f.to_dict().items():
  k=y,s,g;d[k]=(d.get(k,0)+int(h.p)*pow(int(h.q),-1,p)*pow(V,v,p)*pow(W,w,p))%p
 return d
from flint import fq_default_ctx,fq_default_poly_ctx
@lru_cache(None)
def parents(front,j):
 (Ea,Et,Pa,Pt,Q5,JJ,rs0),(A,B,m,ha,hb,H,D,*_)=geometry(front)
 Ea,Et,Pa,Pt,Q5,JJ,rs0,A,B,ha,hb,H,D=map(src,[Ea,Et,Pa,Pt,Q5,JJ,rs0,A,B,ha,hb,H,D])
 r=rs[j];S3=lambda x:red(x**3-R(3,2)*x*x+R(3,5)*x-R(1,20))
 Hy=ev(H,1,y);e3=red((y-A)*(y-B)*(y-s))
 zz=[]
 for E,P in ((Ea,Pa),(Et,Pt)):
  z=red(e3*P-E*Hy);d=z.degrees()[0]
  z=red(sum((op(z,0,k)*r**k*g**(d-k) for k in range(d+1)),O))
  zz.append(z)
 print('raw parents degrees s,g', [z.degrees()[:3] for z in zz],flush=True)
 N=ress(*zz,1)
 assert N
 N=mmon(N);assert N.degrees()[2]==40;print('raw gamma grade',N.degrees()[2],flush=True)
 x=1-g
 for label,z in [('g',g),('a-r',red(g*A-r)),('b-r',red(g*B-r)),('x-r',x-r),('x-a',red(x-g*A)),('x-b',red(x-g*B)),('S3(a)',S3(g*A)),('S3(b)',S3(g*B)),('S3(x)',S3(x))]:
  z=ggcd(N,z);out=[]
  while z.degrees()[2]>0:
   N=exact(N,z);out.append(z.degrees()[2]);z=ggcd(N,z)
  if out:print('cut',label,out,flush=True)
 nf=exact(N,ggcd(N,N.derivative(2)));print('reduced',nf.degrees()[2],flush=True)
 return (Ea,Et,Pa,Pt,Q5,A,B,ha,hb,H,D),zz,nf
if __name__=='__main__':
 for f,j in product(('star','arithmetic'),range(2)):parents(f,j)
def inverse_g(f,n):
 a,b=n,red(f%n);u0,u1=O,I
 while b:
  m=inv(op(b,2,b.degrees()[2]));zz=red(b*m);q,rr=divmod(a,zz);q=red(q*m);rr=red(rr);a,b,u0,u1=b,rr,u1,red((u0-q*u1)%n)
 assert a.degrees()[:3]==(0,0,0)
 u0=red(u0*inv(a));assert red((u0*f)%n)==1
 return u0
class Split(Exception):pass
@lru_cache(None)
def triangles(front,j):
 fam,fs,ns=parents(front,j);_,_,_,_,_,A,B,ha,hb,H,D=fam;r=rs[j];x=1-g;S3=lambda z:red(z**3-R(3,2)*z*z+R(3,5)*z-R(1,20))
 def branch(n):
  rr=lambda a:red(a%n)
  def im(a):
   f=ggcd(n,a)
   if f!=1:assert f!=n;raise Split(f)
   return inverse_g(a,n)
  def rem(q,f):
   hh=im(op(f,1,f.degrees()[1]));f=rr(f*hh)
   return rr(q%f)
  def gc(a,b):
   a,b=rr(a),rr(b)
   while b:a,b=b,rem(a,b)
   if not a:return O
   return rr(a*im(op(a,1,a.degrees()[1])))
  try:
   f=gc(*fs)
   assert f, 'infinite s fiber not certified'
   od=f.degrees()[1]
   for lab,h in [('s-A',s-A),('s-B',s-B),('s-y',g*s-r),('s-terminal',g*s-x),('S3(q)',S3(g*s)),('H4(q)',H),('pure-four pivot',D)]:
    h=gc(f,h)
    while h and h.degrees()[1]>0:
     q,o=divmod(f,h);assert not rr(o);f=rr(q);h=gc(f,h)
     print('head removal',front,j,lab,'gamma degree',n.degrees()[2],'remaining s grade',f.degrees()[1],flush=True)
   if f.degrees()[1]>0:
    print('retained twist deg gamma,s',n.degrees()[2],f.degrees()[1],flush=True)
    return [(n,f)]
   return []
  except Split as e:
   h=e.args[0];nn=exact(n,h);return branch(h)+branch(nn)
 return branch(ns)
