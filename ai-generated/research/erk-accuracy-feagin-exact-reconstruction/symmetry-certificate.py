"""Exact sufficient symmetry certificate using only short subtree extensions.

For even p=2r, L=r-2. Verify stage-wise extension orders and equal-clock
matching pairs, plus d_a row anti-symmetry and annihilation, enough for
the direct defect-expansion proof in SYMMETRY-PROOF.md.
"""
from feagin import *
from mixed import mixed_load
from collections import defaultdict
from functools import cache

def check(z,metadata,verbose=True):
 ring,T=mixed_load(z);f=F(ring);A,b=T;s=len(b);p=z['order'];r=p//2;L=r-2
 c=clocks(ring,T);pairs=[tuple(x)for x in metadata['matchingPairs']]
 lo=[i for g in pairs for i in g];assert len(lo)==len(set(lo))
 Qsites=[i for i in range(s)if any(b[i])and i not in lo]
 Nsites=[i for i in range(s)if i not in lo and i not in Qsites]
 for i,j in pairs:assert c[i]==c[j]and b[i]==f.neg(b[j])
 assert all(not any(b[i])for i in Nsites)
 for k in range(p):assert f.dot(b,[f.power(x,k)for x in c])==f.c(Q(1,k+1))
 full=tuple(row+(f.zero,)*(s-i)for i,row in enumerate(A))
 dr=[]
 for a in range(L+1):
  b0=[f.mul(bi,f.power(ci,a))for bi,ci in zip(b,c)]
  d=tuple(f.sub(f.dot(b0,col),f.scale(f.mul(b[j],f.sub(f.one,f.power(c[j],a+1))),Q(1,a+1)))for j,col in enumerate(zip(*full)))
  assert all(not any(d[i])for i in Qsites)
  for i,j in pairs:assert d[i]==f.neg(d[j])
  for j in range(p-a-1):assert f.dot(d,[f.power(x,j)for x in c])==f.zero
  dr.append(d)
 # Stage moment order known from source defines the candidate stage
 # defect cutoff; now verify it for every rooted tree, not just bushes.
 m0=[]
 for i,V in enumerate(metadata['stageMomentPowers']):
  m0.append(min(r,next((k-1 for k in range(1,r+1)if k not in V),r)))
 stageNeed={i:r for i in Qsites}
 matchNeed={}
 nonmatchingNeed={i:max((p-a-2 for a in range(L+1)if any(dr[a][i])),default=0)for i in Nsites}
 for i,v in nonmatchingNeed.items():stageNeed[i]=v
 for i,j in pairs:
  m=min(m0[i],m0[j]);stageNeed[i]=stageNeed[j]=m
  # Two nonzero defects have orders >=m+1; each at most p-m-2
  # if at least two. One-defect with a>L needs equality through r.
  # For active backward row d_a, all its possible subtree children
  # have order <=p-a-2.
  depth=max([r,p-m-2]+[p-a-2 for a in range(L+1)if any(dr[a][i])])
  matchNeed[i,j]=depth
 N=max(max(stageNeed.values()),max(matchNeed.values()))
 # Exact integer-scaled extension recurrence, requiring only the shorter
 # subtrees. Compare each needed component and pair against exact identities.
 D=G.lcm(*(Q(x).denominator for row in A+(b,)for a in row for x in a))
 def cv(a):return tuple(G.mpz(x*D)for x in a)
 R=[[(j,cv(a))for j,a in enumerate(row)if any(a)]for row in A]
 c0=tuple(cv(v)for v in c);one=(ring.one,)*s
 checks=defaultdict(int)
 @cache
 def av(t):
  if not t:v=one
  else:
   ch=[av(u)for u in t];v=tuple(ring.prod(a)for a in zip(*ch))
  return tuple(ring.sum(ring.mul(a,v[j])for j,a in row if any(v[j]))for row in R)
 start=time.monotonic()
 for n in range(1,N+1):
  target={i:f.power(c0[i],n)for i,k in stageNeed.items()if n<=k}
  for t in trees(n):
   v=av(t)
   for i,x in target.items():
    assert ring.scale(v[i],fac(t))==x,('stage defect',n,i,t)
    checks['stage']+=1
   for (i,j),k in matchNeed.items():
    if n<=k:
     assert v[i]==v[j],('matching extension',n,i,j,t)
     checks['pair']+=1
  if verbose:print('short trees',n,len(trees(n)),'seconds',round(time.monotonic()-start,1),flush=True)
 return {'order':p,'quadratureSites':Qsites,'nonmatchingSites':Nsites,'matchingPairs':pairs,
  'shortTreeCutoff':N,'shortTreeCounts':[len(trees(n))for n in range(1,N+1)],
  'stageExtensionOrderRequired':stageNeed,'matchingExtensionThrough':{f'{i}/{j}':k for (i,j),k in matchNeed.items()},
  'resolvedExactChecks':dict(checks),'backwardRowsThrough':L,
  'firstNonzeroBackwardGrade':{str(i):next((a for a in range(L+1)if any(dr[a][i])),None)for i in range(s)},
  'sufficientForAllOrderConditions':True}
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--order',type=int,default=12);a=ap.parse_args()
 p=a.order;suffix='12'if p==12 else ''
 T=json.load(open(f'feagin{suffix}-exact-tables.json'));meta=json.load(open(f'linear-chart{suffix}.json'))
 k,z=next(iter(T.items()));S=check(z,meta);print('symmetry certificate',S,flush=True)
 dump(f'feagin{suffix}-symmetry-certificate.json',S)
