import json,glob,math,itertools
from collections import Counter
from statistics import median
from pathlib import Path
B=Path(__file__).resolve().parent
paths=sorted(glob.glob(str(B/'cases/*.json')))
cases=[json.load(open(p)) for p in paths] if len(paths)==21 else json.load(open(B/'applications.json'))
principal={x['name']:x for x in json.load(open(B/'pilot.json'))['fixed73']}
models=Counter(c['model'] for c in cases)
result={}
for mode in (0,4080,8160):
 groups={};rank={}
 for q in ('high','24','53'):
  wins=Counter();weighted=Counter();n=0;model_weights=Counter()
  for p in cases:
   rr=[x for x in p['rows'] if x['mode']==mode and 'high' in x and (q=='high' or 'total' in x[q])]
   if len(rr)!=3:continue
   vals=[x['high'] if q=='high' else x[q]['total'] for x in rr]
   # High precision ranking requires reference discrepancy negligible.
   if q=='high' and min(vals)<=100*p['refdiff']:continue
   w=[x['name'] for x,v in zip(rr,vals) if v==min(vals)]
   n+=1;model_weights[p['model']]+=1
   for name in w:wins[name]+=1/len(w);weighted[name]+=1/len(w)/models[p['model']]
  groups[q]=dict(n=n,wins=dict(wins),weighted=dict(weighted))
 for score in ('L2','relL2','relMax'):
  sse=base=hit=wt=0;ratios=[]
  for p in cases:
   rr=[x for x in p['rows'] if x['mode']==mode and 'high'in x]
   if len(rr)!=3 or min(x['high'] for x in rr)<=100*p['refdiff']:continue
   for a,b in itertools.combinations(rr,2):
    y=math.log10(a['high']/b['high'])
    pred=math.log10(principal[a['name']][score]/principal[b['name']][score])
    if mode:pred+=10*math.log10(principal[a['name']]['n']/principal[b['name']]['n'])
    w=1/models[p['model']];wt+=w;hit+=w*(y*pred>0);sse+=w*(y-pred)**2;base+=w*y*y
    ratios.append(abs(y-pred))
  rank[score]=dict(pair_sign=hit/wt,no_fit_skill=1-sse/base,median_abs_log10=median(ratios))
 result[str(mode)]=dict(winners=groups,score_predictions=rank)
print(json.dumps(result,indent=2))
