"""Orthogonal symmetric-tensor principal-error witness and held-order-10 test."""
import itertools,json,math
from collections import Counter,defaultdict
from decimal import Decimal as D,localcontext
from pathlib import Path
B=Path(__file__).resolve().parent.parent/'erk-accuracy-held-order10-constructors'
T={1:[()]}; size={():1}; fact={():1}; sig={():1}; arity={():1}
for n in range(2,12):
 bank=[t for j in range(1,n) for t in T[j]]
 def forests(k,start=0):
  if k==0:yield ();return
  for i in range(start,len(bank)):
   t=bank[i]
   if size[t]<=k:
    for f in forests(k-size[t],i):yield (t,)+f
 T[n]=list(forests(n-1))
 for t in T[n]:
  size[t]=n;fact[t]=n*math.prod(fact[u] for u in t)
  sig[t]=math.prod(sig[u] for u in t)*math.prod(math.factorial(m) for m in Counter(t).values())
  arity[t]=math.factorial(len(t))*math.prod(arity[u] for u in t)
assert len(T[11])==1842
prior={x['name']:x for x in json.loads((B/'structure-norms.json').read_text())}
scores={}
with localcontext() as ctx:
 ctx.prec=90
 for method in json.loads((B/'methods.json').read_text()):
  A=[[D(v) for v in row] for row in method['A']]; b=[D(v) for v in method['b']]
  n=len(b); V={():[D(1)]*n}
  for k in range(2,12):
   for t in T[k]:
    children=[[sum(a*v for a,v in zip(row,V[u])) for row in A] for u in t]
    V[t]=[math.prod(v) for v in zip(*children)]
  e={t:(sum(a*v for a,v in zip(b,V[t]))-D(1)/D(fact[t]))/D(sig[t]) for t in T[11]}
  M=defaultdict(D)
  for t,v in e.items(): M[len(t)]+=v*v*D(sig[t])/D(arity[t])
  score=sum(v.sqrt() for v in M.values())
  l2=sum(v*v for v in e.values()).sqrt();l1=sum(abs(v) for v in e.values())
  name=method['name']
  assert abs(float(l2)/prior[name]['L2']-1)<1e-10
  assert score<=l1
  scores[name]={'n':n,'hilbert':float(score),'L1':float(l1),'L2':float(l2),'relL2':prior[name]['relL2']}
cases=json.loads((B/'applications.json').read_text()); counts=Counter(c['model'] for c in cases)
def calc(mode,score):
 sse=base=hit=wt=0
 for p in cases:
  if p['model']=='cascade':continue
  rr=[x for x in p['rows'] if x['mode']==mode and 'high' in x]
  if len(rr)!=3 or min(x['high'] for x in rr)<=100*p['refdiff']:continue
  for a,b in itertools.combinations(rr,2):
   y=math.log10(a['high']/b['high']); pa,pb=scores[a['name']],scores[b['name']]
   pred=math.log10(pa[score]/pb[score])
   if mode:pred+=10*math.log10(pa['n']/pb['n'])
   w=1/counts[p['model']];wt+=w;hit+=w*(y*pred>0);sse+=w*(y-pred)**2;base+=w*y*y
 return dict(pair_sign=hit/wt,no_fit_skill=1-sse/base,weighted_pairs=wt)
print(json.dumps({'scores':scores,'test':{str(mode):{score:calc(mode,score) for score in ('hilbert','L1','L2','relL2')} for mode in (0,4080,8160)}},indent=2))
