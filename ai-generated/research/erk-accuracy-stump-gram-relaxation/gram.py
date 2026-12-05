"""Grade-block Gram relaxation; every elementary root context and insertion cost."""
from core import *
from collections import defaultdict
@cache
def grad(n):return {t:i for i,t in enumerate(trees(n))}
@cache
def canonical_order(n):return {t:i for i,t in enumerate(t for j in range(1,n+1)for t in trees(j))}
class Geometry:
 def __init__(self,n):
  self.n=n;self.d={k:len(trees(k))for k in range(1,n+1)};self.ind={};self.pos=[]
  for k,d in self.d.items():
   for j in range(d):
    for i in range(j,d):
     self.ind[k,i,j]=self.ind[k,j,i]=len(self.pos);self.pos.append((k,i,j))
  self.diags=[(k,i)for k,d in self.d.items()for i in range(d)]
  # Every simple root context: side tree sigma, side root counts as one vertex.
  # C_sigma(t) is root with sigma's children plus one child t.
  order=canonical_order(n);self.contexts=[]
  for c in range(1,n):
   for z,sigma in enumerate(trees(c)):
    for r in range(1,n-c+1):
     U=[tuple(sorted(sigma+(t,),key=order.__getitem__))for t in trees(r)]
     q=[grad(r+c)[t]for t in U]
     assert len(set(q))==len(q) and all(size(t)==r+c for t in U)
     self.contexts.append({'cost':c,'sideIndex':z,'inputGrade':r,'outputGrade':r+c,'map':q})
  self.blocks=[(k,None,tuple(range(d)))for k,d in self.d.items()]+[(z['inputGrade'],z['outputGrade'],tuple(z['map']))for z in self.contexts]
 def index(self,k,i,j):return self.ind[k,i,j]
 def record(self):
  C=Counter(z['cost']for z in self.contexts)
  return {'grade':self.n,'dimensionByGrade':self.d,'variables':len(self.pos),'rootContextCount':sum(len(trees(k))for k in range(1,self.n)),
      'contextLMICount':len(self.contexts),'LMIsByCost':dict(C),'diagConstraints':len(self.diags),
      'maxContextDimension':max((len(z['map'])for z in self.contexts),default=0)}
def sign_profile(n):
 t=(((),),);u=((),());S=[((t,),),((u,),),((),t),((),u)]
 for _ in range(n-5):S=[(z,)for z in S]
 assert all(size(z)==n for z in S)
 return S
def scalar_lower(e,n):
 # Scalar polynomial jets with derivatives +-1, no fitting.
 par=[]
 @cache
 def p(t):
  v=1<<len(t)
  for z in t:v^=p(z)
  return v
 par=[p(t)for t in trees(n)]
 # Only parity classes influence a scalar sign jet.
 d=defaultdict(lambda:Q(0))
 for c,k in zip(e,par):d[k]+=c
 return max(abs(sum((-v if (k&s).bit_count()%2 else v)for k,v in d.items()))for s in range(1<<n))
