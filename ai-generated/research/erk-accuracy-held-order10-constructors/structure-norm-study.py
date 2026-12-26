"""No-fit grade-11 structural mask study on the existing constructor panel."""
import json,itertools,math,statistics
from collections import Counter
from pathlib import Path
B=Path(__file__).parent
cases=json.loads((B/'applications.json').read_text())
principal={x['name']:x for x in json.loads((B/'structure-norms.json').read_text())}
mask={'kepler':'all','top':'autonomousQuadratic','kaps':'autonomousQuadratic','lorenz':'autonomousQuadratic','sir':'autonomousQuadratic','hires':'autonomousQuadratic','burgers':'autonomousQuadratic','a3':'nonautonomousLinear','pr':'nonautonomousLinear','riccati':'nonautonomousQuadratic','cascade':'linear'}
counts=Counter(c['model'] for c in cases)
def calc(mode,score,filtered):
 sse=base=hit=wt=0
 for p in cases:
  # Linear cascade: one constructor has almost-zero grade-11 defect and
  # higher grades dominate. Do not compare a zero leading norm.
  if p['model']=='cascade':continue
  rr=[x for x in p['rows'] if x['mode']==mode and 'high'in x]
  if len(rr)!=3 or min(x['high'] for x in rr)<=100*p['refdiff']:continue
  for a,b in itertools.combinations(rr,2):
   y=math.log10(a['high']/b['high']);key=mask[p['model']] if filtered else 'all'
   pa,pb=principal[a['name']],principal[b['name']]
   pred=math.log10(pa['filtered'][key][score]/pb['filtered'][key][score])
   if mode:pred+=10*math.log10(pa['n']/pb['n'])
   w=1/counts[p['model']];wt+=w;hit+=w*(y*pred>0);sse+=w*(y-pred)**2;base+=w*y*y
 return dict(pair_sign=hit/wt,no_fit_skill=1-sse/base,weighted_pairs=wt)
if __name__=='__main__':
 print(json.dumps({str(mode):{score:{'all':calc(mode,score,False),'mask':calc(mode,score,True)} for score in ('L2','LMax','relL2','relMax')} for mode in (0,4080,8160)},indent=2))
