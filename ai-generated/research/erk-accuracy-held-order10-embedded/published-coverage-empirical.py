"""Held-out test of scalar estimator coverage against actual adaptive work."""
import json,gzip,itertools,math,statistics
from pathlib import Path
B=Path(__file__).parent
S=B.parent/'erk-accuracy-embedded-adaptive'
coverage=json.loads((B/'published-pair-coverage.json').read_text())
profiles=json.loads((S/'profiles.json').read_text())
models={m['id']:m for m in json.loads((S/'models.json').read_text())}
data=json.load(gzip.open(S/'adaptive-cells.json.gz','rt'))['rows']
# Compare only a single implementation and actual completed trajectories.
# Use both members' achieved endpoint error levels, not their requested tolerance.
def fraction(name):
 a=coverage[name]
 return min(1,a['certified_lower']/a['stability_lower'])
def logerr(r):return r['errorLog2RMS']['total']
def pairs():
 for p in (5,6,8):
  names=sorted(n for n,a in coverage.items() if a['order']==p)
  for a,b in itertools.combinations(names,2):
   for model in models:
    for precision in (24,53,113):
     case=[r for r in data if r['model']==model and r['precision']==precision and r['estimator']=='centered' and r['status']=='complete' and r['method'] in (a,b) and logerr(r) is not None]
     A=[r for r in case if r['method']==a];B=[r for r in case if r['method']==b]
     if not A or not B:continue
     pred=fraction(a)-fraction(b)
     for target in sorted({logerr(r) for r in case}):
      x=[r['RHS'] for r in A if logerr(r)<=target];y=[r['RHS'] for r in B if logerr(r)<=target]
      if x and y:
       # More coverage would predict less work; test rather than assume.
       yield dict(order=p,model=model,selection=models[model]['selection'],precision=precision,pair=[a,b],target=target,pred=pred,actual=math.log2(min(y)/min(x)))
def block_macro(x,key):
 groups={}
 for r in x:groups.setdefault(key(r),[]).append(r)
 z=[]
 for g in groups.values():
  a=sum(r['pred']*r['actual']>0 for r in g);b=sum(r['pred']*r['actual']<0 for r in g)
  if a+b:z.append(a/(a+b))
 return dict(groups=len(z),concordance=statistics.mean(z) if z else None)
def summarize(x):
 n=len(x);agree=sum(r['pred']*r['actual']>0 for r in x);disagree=sum(r['pred']*r['actual']<0 for r in x);ties=n-agree-disagree
 return dict(n=n,agree=agree,disagree=disagree,ties=ties,concordance=agree/(agree+disagree) if agree+disagree else None,equal_pair=block_macro(x,lambda r:tuple(r['pair'])),equal_ode=block_macro(x,lambda r:r['model']),median_actual_log2_advantage=statistics.median([r['actual']*(1 if r['pred']>0 else -1) for r in x if r['pred']]) if any(r['pred'] for r in x) else None)
if __name__=='__main__':
 R=list(pairs());out=dict(coverage_fraction={n:fraction(n) for n in coverage},all=summarize(R),selection={s:summarize([r for r in R if r['selection']==s]) for s in ('discovery','holdout')},order={str(p):summarize([r for r in R if r['order']==p]) for p in (5,6,8)},precision={str(q):summarize([r for r in R if r['precision']==q]) for q in (24,53,113)},by_pair={str(pair):summarize([r for r in R if tuple(r['pair'])==pair]) for pair in sorted({tuple(r['pair']) for r in R})})
 # Contrast with the fixed-work leading-error proxies already studied.
 # No fitting or tuning on the discovery or holdout cases.
 scores={key:{n:profiles[n]['effectiveAcceptedStages']*profiles[n]['high'][key]**(1/coverage[n]['order']) for n in profiles}
         for key in ('conventionalL1','conventionalL2','conventionalMax','relativeL2','relativeMax')}
 out['fixed_work_proxies']={}
 for key,sc in scores.items():
  Z=[dict(r,pred=sc[r['pair'][1]]-sc[r['pair'][0]]) for r in R]
  out['fixed_work_proxies'][key]=dict(all=summarize(Z),holdout=summarize([r for r in Z if r['selection']=='holdout']),scores=sc)
 print(json.dumps(out,indent=2))
