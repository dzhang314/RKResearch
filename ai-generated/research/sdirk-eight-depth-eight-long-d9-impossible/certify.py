"""Full D9 elimination in the original integer ring and exact Euclid in the only exceptional degree-42 field."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpz_mpoly_ctx as M,fmpz_poly as Z,fmpq_poly as Q,nmod_poly as F
from math import factorial,gcd,lcm,prod
from functools import reduce
import hashlib,json,sys
D=Path(__file__).resolve().parent
old=SourceFileLoader('d9GenuineLongCovariances',str(D.parent/'sdirk-eight-depth-eight-long-ordinary-finite-diagonals/place.py')).load_module()
sy,op=old.sy,old.op;K=sy.K;g,v=K.gens();I=K.constant(1);O=K.constant(0)
def inputs():
 fs=sy.factors()[0];d9,L=fs['D9'],fs['L'];ab=sy.cv([0],[2]);bd=sy.cv([1],[3]);cuts=[];guard=[]
 for i in (0,1):
  u=2*ab[i]+(g-1)*ab[4+i];w=3*ab[4+i];h=w*bd[2]-u*bd[10];h0=w*bd[0]-u*bd[8];t,z=divmod(h,d9);assert z.is_zero()and h==t*d9;cuts.append(h0%d9);guard.append((-u,w))
 # last guard means d = d_n / d_d or (0,0): do not dehomogenize.
 dn,dd=guard[1];cn,cd=3*dn+(g-1)*dd,2*dd
 H=op.head(g,v);spin=lambda z,s:op.spin(z,s,g);pair=lambda a,b:old.mix(a,'',b,g);NH=spin(H,'N');n2=spin([I],'NN');n3=spin(n2,'N');n4=spin(n3,'N');live=pair(NH,n4);U=[dd*y-(dd-dn)*z for y,z in zip(spin(n2,'C'),n2+[O])];s=pair(spin(NH,'N'),U);W=[live*y-s*z for y,z in zip(U,n3)]
 r=sy.cv([0],[2,3]);cols=[]
 for aa,ad in ((O,I),(I,O)):
  pts=[(aa,ad),None,(cn,cd),(dn,dd)];e=sum(p*prod(pts[j][0 if mask&(1<<j)else 1]for j in(0,2,3))for mask,p in r.items());P=[ad*y-aa*z for y,z in zip(spin(H,'C'),H+[O])];q=live*pair(P,W)-pair(P,n4)*pair(NH,W)
  cols.append([e%d9,q%d9])
 (a,b),(c,d)=cols;Z0=(a*d-b*c)%d9;cuts.append(Z0);assert [t.degrees()for t in cuts]==[(21,11),(20,11),(53,33)];return d9,L,cuts
def prim(a):return (a if a.leading_coefficient()>0 else -a)//a.content()
def asu(p):dd=p.to_dict();return prim(Z([int(dd.get((i,0),0))for i in range(p.degrees()[0]+1)]))
def gg(p):d=p.to_dict();return [Q([int(d.get((i,j),0))for i in range(p.degrees()[0]+1)])for j in range(p.degrees()[1]+1)]
def field(f,D9,k,L):
 f=Q(f)
 def red(t):
  t=[p%f for p in t]
  while t and t[-1].is_zero():t.pop()
  if not t:return []
  n=lcm(*(int(x.denom())for x in t));a=[(x*n).numer()for x in t];m=reduce(gcd,[int(x.content())for x in a]);return [Q(p//m)for p in a]
 def rem(a,b):
  a=red(a);b=red(b);assert b
  while len(a)>=len(b):
   j=len(a)-len(b);u=a[-1];w=b[-1];a=red([w*p-(u*b[i-j]if i>=j else 0)for i,p in enumerate(a)])
  return a
 def monogcd(a,b):
  a=red(a);b=red(b)
  while b:a,b=b,rem(a,b)
  return a
 d=red(gg(D9));ll=red(gg(L));K0=red(gg(k));w=monogcd(d,K0);assert [len(d),len(K0),len(ll),len(w)]==[4,12,4,2]and not rem(ll,w)
 h,inv,_=w[1].xgcd(f);assert h==1;root=(-w[0]*inv)%f
 for p in (d,K0,ll):
  y=Q([])
  for a in reversed(p):y=(y*root+a)%f
  assert y.is_zero()
 return list(map(int,root.numer())),int(root.denom())
def hh(p):return hashlib.sha256(repr(sorted([(int(i),int(j),int(a))for(i,j),a in p.to_dict().items()])).encode()).hexdigest()
def run():
 d,L,ks=inputs();R=[asu(d.resultant(q,1))for q in ks];assert [t.degree()for t in R]==[146,143,416];H=prim(R[0].gcd(R[1]));out=prim(H.gcd(R[2]));z=Z([0,1]);f,r=divmod(out,z**20);assert r.is_zero()and f.degree()==42 and f.factor()[1]==[(f,1)] and f[0]
 vn,vd=field(f,d,ks[0],L);jobs=[]
 for p in (1009,1013):
  for u,w,div in ((R[0],R[1],H),(H,R[2],out)):
   a,b=u//div,w//div;aa,bb=F(list(map(int,a)),p),F(list(map(int,b)),p);assert [aa.degree(),bb.degree()]==[a.degree(),b.degree()]and aa.gcd(bb).is_one();jobs.append([p,list(map(int,aa)),list(map(int,bb))])
 dat={'hashes':[hh(p)for p in ks],'R':[list(map(int,h))for h in R],'gcd':list(map(int,out)),'f42':list(map(int,f)),'ratio':[vn,vd],'units':jobs}
 print('both undivided short coefficient conditions and the additional common-singleton cut: original (gamma,v) degrees',[t.degrees()for t in ks]);print('original three ratio-resultant gamma degrees',[t.degree()for t in R],'; complete Q-gcd is gamma^20 F42 with F42 irreducible')
 print('in the original degree-42 field: deg_v D9/K0/L = 3/11/3; gcd(D9,K0) linear, its unique root also annihilates the proved live L')
 f0=D/'controls.json'
 if '--emit'in sys.argv:f0.write_text(json.dumps(dat,separators=(',',':'))+'\n')
 else:assert dat==json.loads(f0.read_text())
if __name__=='__main__':run()
