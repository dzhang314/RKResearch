"""Re-evaluate the prior 74-model principal-error panel, same weighting and exact tableaux."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from pathlib import Path
import math,itertools,json,gzip,runpy,sys
B=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent.parent
sys.path.insert(0,str(B/"erk-accuracy-hilbert-tree-envelope"))
from exact import certificate
inputs=json.loads((Path(__file__).resolve().parent/"certificate-inputs.json").read_text())
E=B/'erk-accuracy-measures-earth-applications'
A=B/'erk-accuracy-measures-application-atlas'
P=B/'erk-accuracy-measures-high-order-trajectory'
sys.path.insert(0,str(E))
tables=json.loads((P/'published-tableaux.json').read_text())
names=[('BuRK65','Butcher 5','Butcher RK65'),('HH5','Higham-Hall 5','Higham-Hall'),('HH5S','Higham-Hall S 5','Higham-Hall'),('BS5','Bogacki-Shampine 5','Bogacki-Shampine'),('CK5','Cash-Karp 5','Cash-Karp'),('DP5','Dormand-Prince 5','Dormand-Prince 54'),('Fehlberg45','Fehlberg 5','Fehlberg 45')]+[(k+'.other',f+' (5)',f) for k,f in [('rkdp65','Dormand-Prince 65'),('rkv65','Verner 65'),('dverk65','DVERK 65')]]
from tree_norm import tree_data,defects,hilbert_groups
T,fac,sym,arity=tree_data(6)
assert len(T[6])==20
scores={};families={};certs={}
prior=json.loads((E/'normalization-comparison.json').read_text())['ordinary']
for key,name,family in names:
 tab=tables[key];a=[[F(v) for v in row[:i]] for i,row in enumerate(tab['A'])];b=list(map(F,tab['b']))
 delta=defects(a,b,T,fac,F)
 ep={t:v/sym[t] for t,v in delta.items()}
 L,U,eps=certificate(T,ep,list(map(F,inputs[name])))
 certs[name]={"lower":str(L),"upper":str(U),"dualShift":str(eps)}
 g=hilbert_groups(ep,sym,arity,F)
 s={'hilbert':sum(math.sqrt(v) for v in g.values()),'gradedHilbertLower':float(L),'gradedHilbertUpper':float(U)}
 for label,d in [('conventional',ep),('relative',{t:v*fac[t] for t,v in delta.items()})]:
  s[label+'L1']=float(sum(map(abs,d.values())))
  s[label+'L2']=math.sqrt(sum(v*v for v in d.values()))
  s[label+'Linf']=float(max(map(abs,d.values())))
  assert abs(s[label+'L2']**2/float(F(prior['exactNorms'][name][label+'L2Squared']))-1)<1e-12
 scores[name]=s;families[name]=family
def load(p):return json.load(gzip.open(p,'rt'))
models=[];obs={}
for src,meta,raw in [('earth',runpy.run_path(str(E/'earth_atlas.py'))['S'],load(E/'earth-aggregates.json.gz')),('spatial',runpy.run_path(str(E/'spatial_atmosphere.py'))['S'],load(E/'spatial-aggregates.json.gz')),('atlas',json.loads((A/'catalog.json').read_text()),load(A/'aggregates.json.gz'))]:
 for sp in meta:
  if sp['id'] not in ('goodwin-wage-employment','ramanless-lossy-dimer'):
   models.append((src,sp.get('broad_domain',sp['domain']),sp['subtype'],sp['duplicate_group'],sp['id']))
 for r in raw['data']:obs[tuple(r[:3])]=r
assert len(models)==74
def bw(keys):
 children=[Counter(k[:-1] for k in set(r[:i+1] for r in keys)) for i in range(len(keys[0]))];repeats=Counter(keys)
 w=[1/(math.prod(k[t[:i]] for i,k in enumerate(children))*repeats[t]) for t in keys]
 return [x/sum(w) for x in w]
pairs=[(a,b) for a,b in itertools.combinations(scores,2) if families[a]!=families[b]]
fp=[(tuple(sorted((families[a],families[b]))),) for a,b in pairs]
wm=bw(models);wp=bw(fp)
def calc(label,modelindices=None,pairindices=None):
 mi=list(range(len(models))) if modelindices is None else modelindices
 pi=list(range(len(pairs))) if pairindices is None else pairindices
 mweights=bw([models[i] for i in mi]);pweights=bw([fp[i] for i in pi])
 base=sse=hit=wt=0;count=0
 for i,w1 in zip(mi,mweights):
  for j,w2 in zip(pi,pweights):
   m=models[i][-1];a,b=pairs[j]
   u,v=float(obs[m,a,53][4]),float(obs[m,b,53][4])
   if min(u,v)<=0 or not math.isfinite(u+v):continue
   y=math.log(u/v);x=math.log(scores[a][label]/scores[b][label]);w=w1*w2
   base+=w*y*y;sse+=w*(y-x)**2
   if y:hit+=w*(1+(1 if x*y>0 else -1 if x*y<0 else 0))/2;wt+=w
   count+=1
 return dict(skill=1-sse/base,rank=hit/wt,pairs=count)
out={}
for l in next(iter(scores.values())):
 r=calc(l)
 if l not in ('hilbert','gradedHilbertLower','gradedHilbertUpper'):assert abs(r['skill']-prior['results'][l]['skill'])<1e-10
 r['source']={s:calc(l,[i for i,m in enumerate(models) if m[0]==s]) for s in sorted({m[0] for m in models})}
 z=[calc(l,pairindices=[i for i,(a,b) in enumerate(pairs) if f not in (families[a],families[b])])['skill'] for f in sorted(set(families.values()))]
 r['leaveFamilyRange']=[min(z),max(z)]
 out[l]=r
print(json.dumps({'models':len(models),'methods':len(scores),'scores':scores,'results':out,'exactCertificates':certs},indent=2))
