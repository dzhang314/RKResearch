"""Summarize completed adaptive runs, using common achieved-error targets."""
import json,statistics
from pathlib import Path
B=Path(__file__).parent
modes=('companion0','companion1','companion2','doubling')
def load(p):return [json.loads(l) for l in p.read_text().splitlines()]
def summary(x, compare_modes=modes):
 out={}
 for m in compare_modes:
  a=[r for r in x if r['mode']==m]
  out[m]=dict(n=len(a),failed=sum(r['failed'] for r in a),false_accepts=sum(r['false_accept'] for r in a),full_rhs_calls=sum(r['calls'] for r in a),worst=max(r.get('worst_accepted_ratio',0) for r in a))
  if m=='doubling':continue
  ratios=[]
  for k in sorted({(r['case'],r['prec']) for r in x}):
   u=[r for r in a if (r['case'],r['prec'])==k and not r['failed']];v=[r for r in x if (r['case'],r['prec'])==k and r['mode']=='doubling' and not r['failed']]
   for target in [r['error'] for r in v]:
    uu=[r['calls'] for r in u if r['error']<=target];vv=[r['calls'] for r in v if r['error']<=target]
    if uu and vv:ratios.append(min(uu)/min(vv))
  out[m]['matched_doubling']=dict(n=len(ratios),cheaper=sum(r<1 for r in ratios),median=statistics.median(ratios),max=max(ratios))
 return out
x=load(B/'two-clock-adaptive.jsonl');y=load(B/'two-clock-adaptive-low.jsonl')
assert len(x)==352 and len(y)==112
out=dict(main=summary(x),low=summary(y),false_accepts=[r for r in x+y if r['false_accept']])
smallpath=B/'two-clock-adaptive-small.jsonl'
if smallpath.exists():
 s=load(smallpath);assert len(s)==528
 out['small']=summary(s+[r for r in x if r['mode']=='doubling'],tuple('small'+str(i) for i in range(6)))
 out['small_failures']=[r for r in s if r['failed']]
print(json.dumps(out,indent=2))
