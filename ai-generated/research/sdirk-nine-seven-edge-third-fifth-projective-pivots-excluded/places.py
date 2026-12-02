"""Exploratory residue fibre census, with affine-projective/zero-rank branches retained explicitly."""
from pathlib import Path
import sys,os,math,gzip,json
from itertools import combinations
from fractions import Fraction as Q
from flint import nmod_poly as NP,fq_default_ctx as FK,fq_default_poly_ctx as FP,fmpz_mod_poly_ctx as CP
from inputs import matrices,qclass,vect,poles,parameter

from functools import lru_cache
dat=parameter()
def field(K):
 class F:
  def __init__(self,x):
   self.t=x.t if isinstance(x,F)else K(x)if isinstance(x,int)else x
  def __add__(self,x):return F(self.t+F(x).t)
  __radd__=__add__
  def __neg__(self):return F(-self.t)
  def __sub__(self,x):return F(self.t-F(x).t)
  def __rsub__(self,x):return F(x)-self
  def __mul__(self,x):return F(self.t*F(x).t)
  __rmul__=__mul__
  def __truediv__(self,x):return F(self.t/F(x).t)
  def __rtruediv__(self,x):return F(x)/self
  def __pow__(self,n):return F(self.t**n)
  def __bool__(self):return self.t!=K(0)
  def __eq__(self,x):return not(self-x)
  def __repr__(self):return repr(self.t)
 return F
@lru_cache(None)
def qr(s,p):
 a=Q(s);return a.numerator*pow(a.denominator,-1,p)%p
def reduce(a,p,q):
 return NP([sum(qr(z,p)*pow(q,j,p)for j,z in enumerate(r))%p for r in a],p)
def rref(M):
 a=[list(row)for row in M];piv=[];i=0
 for j in range(len(a[0])):
  k=next((k for k in range(i,len(a))if a[k][j]),None)
  if k is None:continue
  a[i],a[k]=a[k],a[i];v=1/a[i][j];a[i]=[h*v for h in a[i]]
  for k in range(len(a)):
   if k!=i and a[k][j]:
    v=a[k][j];a[k]=[x-v*y for x,y in zip(a[k],a[i])]
  piv.append(j);i+=1
  if i==len(a):break
 return a,piv
def det(a):
 m=[list(r)for r in a];s=type(m[0][0])(1)
 for j in range(len(m)):
  k=next((k for k in range(j,len(a))if m[k][j]),None)
  if k is None:return s*0
  if k!=j:s=-s;m[j],m[k]=m[k],m[j]
  z=m[j][j];s=s*z
  for i in range(j+1,len(m)):
   if m[i][j]:
    h=m[i][j]/z;m[i]=[a-h*b for a,b in zip(m[i],m[j])]
 return s
def pnorm(z):
 if not hasattr(z,'t'):z=z.norm()
 n=int(z.t.norm());assert n!=0;return n
def one(p,q,which,fd,singular=False):
 K=FK(modulus=CP(p)(list(map(int,fd))),fq_type='FQ_NMOD');Kp=FP(K);F=field(K);w=F(K.gen())if fd.degree()>1 else F((-int(fd[0]))%p)
 roots=lambda coeff:Kp([z.t for z in coeff]).factor()[1]
 def val(a):
  v=F(0)
  for x in reversed(a):v=v*w+F(int(x))
  return v
 assert not val(fd)
 P=val(reduce(dat['product_num'],p,q))/val(reduce(dat['product_den'],p,q));s=6-w;D=1+w*P/4;B=16*D/((4-w)*P-4*(w*w-6*w+4));c=F(3*q);T=(7*q+2)%p
 @lru_cache(None)
 def mu(n,i):return F(sum(math.comb(n,j)*math.comb(i,k)*(-1)**(n+i-j-k)*math.factorial(k)*pow(math.factorial(j+k+1),-1,p)*pow(T,j+k,p)for j in range(n+1)for k in range(i+1))%p)
 r=[mu(4,i+2)-2*mu(4,i+1)-mu(4,i)for i in range(3)];J=r[2]-s*r[1]+P*r[0];xi=c*c-2*c+B-1;psi=c*c-s*c+P;L=6*B*mu(7,0)*psi-((4+B)*c-4*B)*J;E=1+2*c-c*c-4*c*xi*J/L
 if not all([B,B-1,D,D-1,D-B,xi,psi,P,L]):return('head',)
 pa=[(F(0),F(1)),(F(2),B-1,B,F(0)),(s,P,D,F(0)),(c,E)]
 three=[(j,0)for j in range(4)]+[(0,1),(1,1)];four=[(j,0)for j in range(5)]+[(i,1)for i in range(3)]+[(0,2)]
 assert s*s-4*P and F(4)-4*(B-1)
 M,gg=matrices(F,mu,pa,three,3);rr,pv=rref(M);ind=rref(list(zip(*M)))[1];assert len(ind)==4
 minor=det([[M[i][j]for j in pv]for i in ind]);assert minor
 rr2,pv2=rref([M[i]for i in ind]);assert pv2==pv and all(x==y for r,s in zip(rr[:4],rr2)for x,y in zip(r,s))
 free=[i for i in range(6)if i not in pv]
 if len(free)!=2:return ('first-rank',len(pv))
 null=[]
 for j in free:
  h=[F(int(i==j))for i in range(6)]
  for i,k in enumerate(pv):h[k]=-rr[i][j]
  null.append(h)
 a,b=null;Kq=lambda v:v[0]*v[5]-v[1]*v[4]+v[2]*v[3];g2,g0=Kq(a),Kq(b);g1=Kq([x+y for x,y in zip(a,b)])-g2-g0
 if not any((g2,g1,g0)):return('all-klein',)
 shapes=[]
 if not g2:shapes.append((F,a,'infty',1))
 fac=roots([g0,g1,g2])
 for d,e in fac:
  if d.degree()==1:
   u=F(-d[0]/d[1]);shapes.append((F,[u*x+y for x,y in zip(a,b)],'lin',e))
  else:
   assert d.degree()==2;Z=qclass((-F(d[1]/d[2]),F(d[0]/d[2])),F);u=Z(0,1);shapes.append((Z,[u*Z(x)+Z(y)for x,y in zip(a,b)],'quad',e))
 assert sum((2 if t=="quad"else 1)*e for _,_,t,e in shapes)==2 and all(e==1 for _,_,t,e in shapes)
 profiles=[]
 for Z,cp,label,ex in shapes:
  if not cp[0]:profiles.append((label,ex,'z01=0'));continue
  sx,px,eta,th=cp[1]/cp[0],cp[3]/cp[0],cp[2]/cp[0],-cp[4]/cp[0];p4=[tuple(Z(h)for h in r)for r in pa]+[(sx,px,th,eta)]
  ev=[r for pair in p4 for r in vect(Z,pair,four)];_,ei=rref(ev)
  if len(ei)<8:
   if not singular:profiles.append((label,ex,'E4',len(ei)));continue
   ee,js=rref(ev);kernel=[]
   for col in range(9):
    if col in js:continue
    r=[Z(int(i==col))for i in range(9)]
    for i,j in enumerate(js):r[j]=-ee[i][col]
    kernel.append(r)
   phi=[(0,0),(1,0),(2,0),(0,1)]
   wr=[[sum((x*Z(mu(2,i+j))for x,(i,k)in zip(r,four)if not k+l),Z(0))for j,l in phi]for r in kernel]
   _,rw=rref(wr)
   if len(rw)!=2:profiles.append((label,ex,'E4',len(ei),'Wr',len(rw)));continue
   aw,bw=wr[:2];p5=[aw[i]*bw[j]-aw[j]*bw[i]for i,j in combinations(range(4),2)]
   if not p5[0]:profiles.append((label,ex,'E4',len(ei),'W5p01=0'));continue
   v5=tuple(x/p5[0]for x in (p5[1],p5[3],-p5[4],p5[2]));allp=p4+[v5]
   modes=[(j,l)for l in range(4)for j in range(7-2*l)]
   # Each unknown scalar pair functional is represented on a+bx by its two moments; use arbitrarily high powers.
   def evaluate(v,mode):
    if len(v)==2:return[(v[0]**i)*(v[1]**j)for i,j in mode],
    s5,pv5,a5,b5=v;su=[(Z(1),Z(0))];se=su[:]
    def mul(u,v):
     aa,bb=u;cc,dd=v;return aa*cc-pv5*bb*dd,aa*dd+bb*cc+s5*bb*dd
    for _ in range(6):su.append(mul(su[-1],(Z(0),Z(1))))
    for _ in range(3):se.append(mul(se[-1],(a5,b5)))
    return zip(*(mul(su[i],se[j])for i,j in mode))
   DD=[r for vv in allp for r in evaluate(vv,modes)]
   Hs=[Z(mu(2,j))if l==0 else Z(0)for j,l in modes];_,p10=rref(DD);_,p11=rref(DD+[Hs]);mm=DD+[Hs];sel=rref(list(zip(*mm)))[1];cc=rref([mm[j]for j in sel])[1];good=pnorm(det([[mm[i][j]for j in cc]for i in sel]))
   profiles.append((label,ex,'E4',len(ei),'W',2,'10/target',len(p10),len(p11),'minor_norm',good));continue
  om=next(i for i in range(9)if i not in ei);modes=[four[j]for j in ei]+[four[om]]
  rows,_=matrices(Z,lambda n,j:Z(mu(n,j)),p4,modes,2);_,ri=rref(rows);si=rref(list(zip(*rows)))[1];norm0=pnorm(det([[rows[i][j]for j in ri]for i in si]));profiles.append((label,ex,'rank5',len(ri),'om',om,'minor_norm',norm0))
 return tuple(profiles)
def run(p,q,inds,singular=False):
 assert NP(dat['D'],p)(q)==0 and NP(dat['D'],p).derivative()(q)!=0;out=[]
 ps=poles()
 for j in inds:
  f=reduce(ps[j],p,q);assert f.degree()==len(ps[j])-1 and f.leading_coefficient()==1
  fa=f.factor()[1];fm=NP([1],p)
  for h,e in fa:assert e==1;fm*=h
  assert fm==f;result=[]
  for h,e in sorted(fa,key=lambda r:(r[0].degree(),list(map(int,r[0])))):
   vals=one(p,q,j,h,singular);result.append((h.degree(),tuple(sorted(vals,key=repr))))
  out.append((j,f.degree(),result))
 return out
