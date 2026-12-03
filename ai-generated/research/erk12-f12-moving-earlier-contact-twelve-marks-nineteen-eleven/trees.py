from tableau import build
from old_source import graft,multisets,size,dens
from raw_bound import arb
from functools import lru_cache
from math import prod
O=arb(1);Z=arb(0)
def name(t):return '('+''.join(sorted(map(name,t)))+')'
def check(A,b,gen):
  @lru_cache(None)
  def phi(t):
    ch=[phi(c)for c in t]
    return [prod((sum(x*y for x,y in zip(r,v))for v in ch),start=O) for r in A]
  sets=[set()for _ in range(13)];fails={}; boxes=[]
  for n,ts in enumerate(gen(12)):
    for t in ts:
      key=name(t);assert key not in sets[n];sets[n].add(key)
      f=phi(t);v=sum(q*u for q,u in zip(b,f,strict=True))-O/dens(t)
      if n<=11:assert 0 in v and v.rad()<arb('1e-20'),(key,v)
      elif 0 not in v:fails[key]=v
      else:assert v.rad()<arb('1e-20'),(key,v)
  assert sum(map(len,sets[:12]))==3047 and len(sets[12])==4766 and fails
  return sets,fails
if __name__=='__main__':
  A,b,S=build();u,f=check(A,b,graft);v,h=check(A,b,multisets)
  assert u==v and f.keys()==h.keys()
  for n in f:assert f[n].overlaps(h[n])
  chain=()
  for i in range(11):chain=(chain,)
  k=name(chain);assert k in f
  print("Two independent original enumerations agree on all 3,047 rooted trees through eleven.")
  print("Both separate",len(f),"of 4,766 size-twelve conditions; first twelve-chain defect:",f[k].str(18))
