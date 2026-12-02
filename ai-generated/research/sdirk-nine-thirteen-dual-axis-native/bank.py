"""A certificate over the original 24-dimensional field; no finite-place rank assumption."""
from pathlib import Path
from math import lcm
import sys
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
here=Path(__file__).resolve().parent; par=here.parent/'sdirk-nine-thirteen-real-upper'
sys.path.insert(0,str(par));from readback import load
from tower import F,q,encode
from base import flat
sys.path.insert(0,str(here.parent/'sdirk-nine-thirteen-real-upper-independent'));from independent import trees,children
e,o=F(1),F(0)
select={9:[0],8:[0,1],7:[0,1,3,4],6:[0,1,3,4,5,6],5:[0,1,3,4,5,6,9,10,11]}
cols={9:[3],8:[3,4],7:[3,4,6,7],6:[3,4,6,7,8,9],5:[1,3,4,6,7,8,9,10,11]}
def dot(a,b):return sum((x*y for x,y in zip(a,b)if not(x.is_zero()or y.is_zero())),o)
def same(x,y):return all((a-b).is_zero()for a,b in zip(x,y))
def coords(B,p):
 d=len(p);mat=[[b[k]for k in p]+[F(i==j)for j in range(d)]for i,b in enumerate(B)]
 for j in range(d):
  i=next(i for i in range(j,d)if not mat[i][j].is_zero());mat[j],mat[i]=mat[i],mat[j];v=mat[j][j].inv();mat[j]=[v*x for x in mat[j]]
  for i in range(d):
   if i!=j and not mat[i][j].is_zero():
    f=mat[i][j];mat[i]=[x-f*y for x,y in zip(mat[i],mat[j])]
 inverse=[r[d:]for r in mat]
 def fit(x):
  xi=[x[k]for k in p];c=[dot(xi,v)for v in zip(*inverse)];assert same(x,[dot(c,v)for v in zip(*B)]);return c
 return fit
def raw(x):
 data=encode(x);den=lcm(*(r[0]for r in data));return (den,*(tuple(a*(den//r[0])for a in r[1:])for r in data))
def mag(x):return max([x[0].bit_length()]+[abs(c).bit_length()for r in x[1:]for c in r])
def nbytes(x):return sum(4+(abs(v).bit_length()+3)//4 for v in (x[0],*(c for r in x[1:]for c in r)))
class Bank:
 def __init__(self):
  bs,N,b=load();self.bs=bs;self.g=g=e/(7*q+2);self.w=flat([s.dual(a)for s,a in zip(bs,b)]);self.one=flat([s.scalar(e)for s in bs]);self.A=[[g*(x+int(i==j))for j,x in enumerate(r)]for i,r in enumerate(N)]
 def step(self,x):return [dot(x,r)for r in self.A]
 def M(self,v):
  out=[[o]*13 for _ in range(13)];i=0
  for s in self.bs:
   if s.dim==1:out[i][i]=v[i];i+=1
   else:
    x,y=v[i:i+2];out[i][i],out[i][i+1],out[i+1][i],out[i+1][i+1]=x,-s.p*y,y,x+s.s*y;i+=2
  return out
 def mul(self,v,z):
  a=[];i=0
  for s in self.bs:d=s.dim;a+=s.mul(v[i:i+d],z[i:i+d]);i+=d
  return a
 def join(self,n,k,v,u):return self.mul(v[:-1],[k*t for t in self.step(u[:-1])])+[v[-1]*u[-1]]
 def move(self,n,k,v,l,orient):
  if not orient: # Higher left (unknown left); right low whose size is k
   ma=self.M([k*x for x in self.step(v[:-1])]);return [dot(l[:-1],col)for col in zip(*ma)]+[l[-1]*v[-1]]
  else:         # Higher right (unknown right); left low whose size is k
   ma=self.M(v[:-1]);row=[dot(l[:-1],col)for col in zip(*ma)]
   return [(n-k)*dot(row,col)for col in zip(*self.A)]+[l[-1]*v[-1]]
 def build(self):
  self.lo=lo={};self.hi=hi={};self.pools={};self.fits={};self.lfits={};self.primitive={};self.acts={}
  st={};candidates={}
  for n in range(1,5):
   lo[n]=[];ts=trees(n)
   for t in ts:
    a=self.one
    for c in children(t):a=self.mul(a,st[c])
    st[t]=[n*y for y in self.step(a)];assert n*dot(self.w,a)==e
    if n<4 or len(lo[n])<3:lo[n].append(a+[e])
  lpivs={1:[0],2:[0],3:[0,1],4:[0,1,2]}
  # Locate valid original pivots for the small banks without relying on a reduction.
  from itertools import combinations
  for n in range(1,5):
   for piv in combinations(range(14),len(lo[n])):
    try:fit=coords(lo[n],piv);break
    except StopIteration:pass
   else:assert False
   self.lfits[n]={};aa=[]
   for i in range(1,n):
    for x in lo[i]:
     for y in lo[n-i]:
      z=self.join(n,n-i,x,y);fs=fit(z);aa.append(fs)
   self.lfits[n]=(piv,aa);print('small',n,'rank',len(piv),'pivots',piv,'paid attachments',len(aa),flush=True)
  for n in range(9,4,-1):
   pool=[[n*x for x in self.w]+[-e]]; tags=[('output',)]
   for k in range(1,10-n):
    for j,x in enumerate(lo[k]):
     for p,l in enumerate(hi[n+k]):
      for orient in [False,True]:tags.append((n+k,k,j,p,orient));pool.append(self.move(n+k,k,x,l,orient))
   hi[n]=[pool[i]for i in select[n]];fit=coords(hi[n],cols[n]);fc=[fit(u)for u in pool]
   self.pools[n]=(tags,pool);self.fits[n]=fc;vv=[];count=0
   for i in range(1,5):
    if not 1<=n-i<=4:continue
    for x in lo[i]:
     for y in lo[n-i]:
      v=self.join(n,n-i,x,y);vv.append(v);assert all(dot(v,l).is_zero()for l in hi[n])
   self.primitive[n]=vv
   print('large',n,'exact independent',len(hi[n]),'rows in full span',len(pool),'primitive',len(vv),'residuals',len(vv)*len(hi[n]),flush=True)
  return self
if __name__=='__main__':Bank().build()
