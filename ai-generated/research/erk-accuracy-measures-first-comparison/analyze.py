import json,statistics,math
from pathlib import Path
from collections import defaultdict
import numpy as np
from scipy.stats import spearmanr
base=Path(__file__).resolve().parent
s=json.loads((base/'scores.json').read_text())
loc=json.loads((base/'local.json').read_text())
def med(x):return statistics.median(x) if x else float('nan')
def rho(a,b):
    if len(a)<3 or max(a)==min(a) or max(b)==min(b):return float('nan')
    # round theoretical ties via 12 significant digits
    a=[float(f'{x:.12g}') for x in a];b=[float(f'{x:.12g}') for x in b]
    if len(set(a))==1 or len(set(b))==1:return float('nan')
    return spearmanr(a,b).statistic
def report(ag,metrics,groups,conditions):
    for gn,ms in groups.items():
        print(gn,len(ms))
        for k in metrics:
            rs=[]
            for c in conditions:
                valid=[m for m in ms if (m,*c) in ag]
                if len(valid)<3:continue
                r=rho([s[m][k] for m in valid],[ag[(m,*c)] for m in valid])
                if math.isfinite(r):rs.append(r)
            print(f'  {k:20} median rho {med(rs):+.3f}  n={len(rs):3} positive={sum(x>0 for x in rs):3}')
groups={f'p={p}':[m for m in s if s[m]['order']==p] for p in (2,4,5)}
groups['all']=[m for m in s]
groups['moderate']=[m for m in s if s[m]['weightedResidual']<25]
d=defaultdict(list)
for m,n,j,scale,e,unc,raw in loc:
    if unc <= max(e*1e-5,1e-30):d[(m,n,scale)].append(e)
ag={k:med(v) for k,v in d.items()}
ns=sorted(set(r[1] for r in loc))
print('local reference check: rejected',len(loc)-sum(map(len,d.values())),'/',len(loc))
print('local error medians h/32, nonlinear and forced systems:')
report(ag,['treeL1','treeL2','treeLinf','relativeTreeL1','relativeTreeLinf','chainError'],{k:v for k,v in groups.items() if k.startswith('p=')},[(n,32) for n in ns if n not in ('linear decay','damped rotation','harmonic oscillator','nonnormal transient','stiff separated modes','linear growth')])
print('step halving consistency, per method/start')
ld={(m,n,j,sc):e for m,n,j,sc,e,unc,raw in loc if unc<=max(e*1e-5,1e-30)}
rat=[abs(math.log2(ld[m,n,j,16]/e)) for (m,n,j,sc),e in ld.items() if sc==32 and e>0 and ld.get((m,n,j,16),0)>0]
print(np.quantile(rat,[.5,.9,.99]))
if (base/'roundoff.json').exists():
    rr=json.loads((base/'roundoff.json').read_text())
    for idx,label in [(4,'first'),(5,'peak'),(6,'final')]:
        d=defaultdict(list)
        for r in rr:
            if r[7] is None:d[tuple(r[:2]+[r[3]])].append(r[idx]*2**r[3])
        ag={k:med(v) for k,v in d.items()}
        print('roundoff',label)
        report(ag,['orderCond','orderCondL1','linearCond','stagePeak','stageGain','stageGainInf','weightedResidual','sumB','maxA','sumA'],groups,[(n,b) for n in ns for b in (24,53)])
        print('failed',sum(r[7] is not None for r in rr))
