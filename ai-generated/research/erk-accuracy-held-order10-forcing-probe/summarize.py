import json,collections,statistics as S
from pathlib import Path
from adaptive_probe import A,c,b,q0,q1,w0,w1,err,F
B=Path(__file__).resolve().parent
def read(n):return [json.loads(l) for l in (B/n).open()]
a=read('observations.jsonl')+read('low.jsonl');g=collections.defaultdict(dict)
for r in a:g[r['case'],r['prec'],r['tol_exp']][r['mode']]=r
assert len(a)==736 and len(g)==184 and all(not r['failed'] for r in a)
forcing=[v for (k,_,_),v in g.items() if k.startswith(('forced','quadrature'))]
assert len(forcing)==108
def agg(v,m):
 return {'false_accepts':sum(x[m]['false_accept'] for x in v),
 'configs_with_false_accept':sum(x[m]['false_accept']>0 for x in v),
 'rhs_calls':sum(x[m]['calls'] for x in v),'extra_forcing_samples':sum(x[m]['extra'] for x in v),
 'median_work_ratio_equal_unit':S.median((x[m]['calls']+x[m]['extra'])/x['doubling']['calls'] for x in v),
 'less_work_than_doubling':sum(x[m]['calls']+x[m]['extra']<x['doubling']['calls'] for x in v)}
D=collections.defaultdict(dict)
for r in read('roundoff.jsonl'):D[r['dps'],r['k'],r['t']][r['mode']]=r['relative_arithmetic_error']
assert len(D)==260
def comp(p):
 v=[x for (d,_,_),x in D.items() if d==p]
 return {'one_smaller':sum(x['one']<x['zero'] for x in v),'zero_below_10pct':sum(x['zero']<.1 for x in v),'one_below_10pct':sum(x['one']<.1 for x in v)}
ac=[sum(v*c[j] for j,v in enumerate(row)) for row in A]
pollution=sum(w*ac[c.index(t)] for t,w in zip(q0,w0))
assert F(-101,10**6)<pollution<F(-100,10**6)
assert max(abs(F(1,k+1)-sum(w*t**k for w,t in zip(b,c))) for k in range(10)) < F(1,10**72)
summary={'runs':len(a),'forcing_configs':len(forcing),'forcing':{m:agg(forcing,m) for m in ('shared','zero_probe','one_probe','doubling')},
 'roundoff_pairs':len(D),'roundoff':{p:comp(p) for p in (8,12,16,30,55)},'calibration':float(err),'sample_noise_gain':[float(sum(map(abs,w))) for w in (w0,w1)],'grade3_full_derivative_pollution':float(pollution)}
groups=collections.defaultdict(list)
for r in a:
 if r['case'].startswith(('forced','quadrature')):groups[r['case'],r['prec']].append(r)
for mode in ('shared','zero_probe','one_probe'):
 ratios=[]
 for v in groups.values():
  for e in sorted({r['tol_exp'] for r in v}):
   target=10.**-e
   x=[r['calls']+r['extra'] for r in v if r['mode']==mode and r['error']<=target]
   y=[r['calls'] for r in v if r['mode']=='doubling' and r['error']<=target]
   if x and y:ratios.append(min(x)/min(y))
 summary['forcing'][mode]['matched_endpoint_target']={'jointly_feasible':len(ratios),'less_work':sum(x<1 for x in ratios),'median_ratio':S.median(ratios)}
(B/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
