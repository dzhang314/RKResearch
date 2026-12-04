from varfull import *
from trees import trees,fact
import sys
def evaluate(case):
 n=20
 c,bw,f,g,h,a,Q,delta=sol(case)
 @lru_cache(None)
 def adv(t):return av(a,pf(t))
 @lru_cache(None)
 def pf(t):
  if not t:return[O]*n
  u=adv(t[0])
  for cc in t[1:]:u=[z*w for z,w in zip(u,adv(cc))]
  return u
 counts=[];err=Z
 for k in range(1,14):
  vv=[dp(bw,pf(t))-O/fact(t)for t in trees(k)];ab=max(abs(v).upper()for v in vv);ct=sum(0 not in v for v in vv);print('size',k,'failing',ct,'worst',ab.str(5),flush=True)if ct else None
  counts.append((len(vv),ct));err=max(err,ab)
  assert ct==0 and ab<A('1e-45')
 assert sum(i for i,j in counts)==20299
 if sum(c[1]for c in counts)==0:
  print('true original vector weights through order13',sum(i for i,j in counts),'worst outward',err.str(8));z=tuple([()]*6+[tuple([()]*6)]);v=nz(dp(bw,pf(z))-O/fact(z));print('13/14 separation',v.str(14))
 return locals()
if __name__=='__main__':
 for case in range(2):evaluate(case)
