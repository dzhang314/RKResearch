"""One shared-stage pair, independently rounded weights, fixed direct Butcher form."""
from core import *
from rkstep import Program
import time
TABLES=json.loads((BASE/'tableaux.json').read_text());MODELS=json.loads((BASE/'models.json').read_text());DES=json.loads((BASE/'design.json').read_text())
HP=448
class Pair:
 def __init__(self,z,storebits=None):
  A,b=load(z);l=tuple(map(Q,z['low']));d=tuple(a-v for a,v in zip(b,l));assert not sum(d)
  if storebits is not None:
   with G.context(precision=storebits):
    def rn(x):return Q(G.mpfr(x))
    A=tuple(tuple(map(rn,r))for r in A);b=tuple(map(rn,b));l=tuple(map(rn,l));d=tuple(map(rn,d))
  self.A=A;self.b=b;self.l=l;self.d=d;self.fsal=z['FSAL'];self.s=len(b);self.p=z['p']
  if self.fsal:assert A[-1]==b[:-1] and b[-1]==0
 def cast(self,bits):
  with G.context(precision=bits):
   def sparse(r):return tuple((i,G.mpfr(x))for i,x in enumerate(r)if x)
   return tuple(map(sparse,self.A)),sparse(self.b),sparse(self.l),sparse(self.d)
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def weighted(r,K,d,h):
 v=[G.mpfr(0)]*d
 for j,a in r:
  for i,x in enumerate(K[j]):v[i]+=a*x
 return tuple(h*x for x in v)
def stages(P,R,y,h,first=None):
 K=[];d=len(y);zero=G.mpfr(0);last=None
 for j,r in enumerate(R):
  Y=plus(y,weighted(r,K,d,h))if r else y
  k=first if j==0 and first is not None else P.calc(zero,Y)
  K.append(k);last=Y
 return K,last
def direct(D,K,d,h):return weighted(D,K,d,h)
def centered(D,K,d,h):
 C=[None]+[sub(k,K[0])for k in K[1:]]
 return weighted(tuple((i,w)for i,w in D if i),C,d,h)
def local(P,rep,y,h,fsal=False):
 A,b,l,d=rep;K,last=stages(P,A,y,h);dim=len(y)
 u=weighted(b,K,dim,h);v=weighted(l,K,dim,h)
 high,low=plus(y,u),plus(y,v)
 if fsal:assert high==last
 return {'high':u,'low':v,'highState':high,'lowState':low,
         'direct':direct(d,K,dim,h),'centered':centered(d,K,dim,h),'separateIncrement':sub(u,v),'separateState':sub(high,low)}
def trial(P,rep,y,h,fsal,kind,first=None):
 A,b,l,d=rep;K,last=stages(P,A,y,h,first);dim=len(y)
 u=weighted(b,K,dim,h);v=plus(y,u)
 if fsal:assert v==last
 er=direct(d,K,dim,h)if kind=='direct' else centered(d,K,dim,h)
 return v,er,K[0],K[-1]
def primary(P,rep,y,h,fsal=False):
 A,b,l,d=rep;K,last=stages(P,A,y,h);u=plus(y,weighted(b,K,len(y),h))
 if fsal:assert u==last
 return u
def sq(v,d):return sum(x*x for x in v[:d])/d
def norm(v,d):return G.sqrt(sq(v,d))
def lognorm(v,d):
 a=sq(v,d);return float(G.log2(a)/2)if a else None
def logratio(v,w,d):
 a=sq(v,d);b=sq(w,d);return float(G.log2(a/b)/2)if a and b else None
