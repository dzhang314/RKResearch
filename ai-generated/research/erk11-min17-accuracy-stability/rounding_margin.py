"""Certify that the sole unresolved tiny rounded tap cannot change the tested
direct-Butcher floating-point stage states, for every coefficient in its
rigorous RNE interval. No assumption that the true coefficient is zero.
"""
from core import Q,G
import math
from collections import defaultdict
class MarginAudit:
 def __init__(self,run,rep,valid):
  self.run=run;self.rep=rep;self.valid=valid;self.bounds={};self.stats=defaultdict(lambda:{'runs':0,'rowSumMargins':0,'stateAdditionMargins':0,'exactZeroProducts':0,'minimumLog2SafetyMargin':None})
 def register(self,T,bound):self.bounds[id(T)]=bound
 def margin(self,x,upper,s,key):
  if not upper:s['exactZeroProducts']+=1;return
  assert x!=0,key
  # MPFR x is a represented finite number. A perturbation strictly less
  # than half the smaller adjacent gap rounds back to x, even at binades.
  v=Q(x);gap=min(Q(G.next_above(x))-v,v-Q(G.next_below(x)))
  assert gap>0 and 2*upper<gap,(key,float(gap),float(upper))
  lg=math.log2(float(gap/(2*upper))) if float(gap/(2*upper))<math.inf else 1000.
  mn=s['minimumLog2SafetyMargin'];s['minimumLog2SafetyMargin']=lg if mn is None else min(mn,lg)
 def __call__(self,m,T,P,y,h,bits,oracle=False):
  if id(T)not in self.bounds:return self.run(m,T,P,y,h,bits,oracle)
  B=self.bounds[id(T)];A,b=self.rep(T,bits);n=len(y)
  zkey=(m['id'],bits,bool(oracle));s=self.stats[zkey];s['runs']+=1
  with G.context(precision=bits):
   F=G.mpfr;zero=F(0);x=tuple(F(v)for v in y);h=F(h);f=P.evaluator(F);exact=P.evaluator();K=[];bad=0
   def cmb(r):
    z=[zero]*n
    for j,a in r:
     for i,w in enumerate(K[j]):z[i]=z[i]+a*w
    return z
   for l,r in enumerate(A):
    z=cmb(r)
    if l==11:
     # The unresolved coefficient is a_11,10, the last possible row term.
     assert all(j<10 for j,_ in r)
     UB=Q(F(B)) # monotone rounding of exact nonnegative upper bound
     for i,(v,w)in enumerate(zip(z,K[10])):
      product=Q(F(UB*abs(Q(w))))
      if not product:s['exactZeroProducts']+=1
      elif v:
       self.margin(v,product,s,(m['id'],bits,oracle,l,i,'row'));s['rowSumMargins']+=1
      else:
       # If preceding sum is zero, check the subsequent state addition
       # instead. The dyadic h multiplication has a rigorously rounded
       # bound obtained by monotonicity at its interval endpoint.
       e=Q(F(abs(Q(h))*product))
       self.margin(x[i],e,s,(m['id'],bits,oracle,l,i,'state'));s['stateAdditionMargins']+=1
    Y=x if not r else tuple(a+h*v for a,v in zip(x,z));bad+=not bool(self.valid(m,Y))
    K.append(tuple(F(v)for v in exact(tuple(map(Q,Y))))if oracle else f(Y))
    assert all(G.is_finite(v)for v in K[-1])
   delta=tuple(h*v for v in cmb(b));out=tuple(a+b for a,b in zip(x,delta))
   assert all(G.is_finite(v)for v in delta+out)
  # Compare exact deterministic surrogate implementation against independent
  # existing standard implementation. The margin proof applies to the
  # original unknown coefficient before this comparison.
  ans=self.run(m,T,P,y,Q(h),bits,oracle)
  assert ans==(delta,out,bad)
  return ans
 def result(self):return {str(k):v for k,v in sorted(self.stats.items())}
