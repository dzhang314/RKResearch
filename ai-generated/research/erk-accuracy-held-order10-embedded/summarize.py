import json,gzip,collections
from pathlib import Path
from statistics import median
B=Path(__file__).resolve().parent
files=[B/'observations.jsonl',B/'extra.jsonl']
if all(f.exists() for f in files):R=[json.loads(x) for p in files for x in p.read_text().splitlines()]
else:
 with gzip.open(B/'all-observations.jsonl.gz','rt') as f:R=[json.loads(x) for x in f]
R80=[x for x in R if x['prec']==80]
a={(x['case'],x['mode'],x['tol_exp']):x for x in R if x['prec']==55}
b={(x['case'],x['mode'],x['tol_exp']):x for x in R80}
fields=('calls','accepted','rejected','false_accept','error')
assert all(tuple(v[f] for f in fields)==tuple(b[k][f] for f in fields) for k,v in a.items())
summary={'runs':len(R),'runs80':len(R80),'matched_precision_runs':len(a),'cases':{}}
for case in sorted({x['case'] for x in R80}):
 out={}
 for mode in ('shared','doubling'):
  runs=[x for x in R80 if x['case']==case and x['mode']==mode]
  out[mode]={'runs':len(runs),'accepted':sum(x['accepted'] for x in runs),'rejected':sum(x['rejected'] for x in runs),'false_accepts':sum(x['false_accept'] for x in runs),'max_local_ratio':max(x['worst_accepted_ratio'] for x in runs),'min_error':min(x['error'] for x in runs),'target_work':{str(e):min((x['calls'] for x in runs if x['error']<=10**(-e)),default=None) for e in (9,12,16,20,24)}}
 summary['cases'][case]=out
print(json.dumps(summary,indent=2))
