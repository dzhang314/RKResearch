#!/usr/bin/env python3
"""Expected-energy rank comparisons; sample uncertainty is reported explicitly."""
import json,math,itertools,statistics
from collections import defaultdict
from pathlib import Path
from scipy.stats import spearmanr
H=Path(__file__).resolve().parent
data=json.loads((H/'stochastic-results.json').read_text());scores=json.loads((H/'energy-scores.json').read_text())
metrics=['outputEnergy','smallStepEnergy','circleEnergy','negativeIntervalEnergy','bNorm2Energy','dotMajorant','sumBSquare','pointwiseRelative','roundedPointwise','finiteBound']
zp={'-1/16':'minus1_16','-1/2':'minus1_2','-1':'minus1','-2':'minus2'}
def info(m,key):
    d=data[m][key];q,z=key.split('|');s={k:float(d0) for k,d0 in scores[m]['rms'].items()}
    # Static ordering uses RMS or its square consistently; here square first.
    return {**{k:v*v for k,v in s.items()},'pointwiseRelative':s['energy_'+zp[z]]**2,'roundedPointwise':d['relativeModel'],'finiteBound':d['finiteBound']}
def sgn(x):return int(x>0)-int(x<0)
def cmp(ms,distinct=False):
    rows=defaultdict(list);diff=defaultdict(list);counts={}
    for key in data[ms[0]]:
        r=defaultdict(list);rr=defaultdict(list);n=nr=0
        for a,b in itertools.combinations(ms,2):
            if distinct and scores[a]['family']==scores[b]['family']:continue
            A=data[a][key];B=data[b][key];e=A['conditionalVarianceMean'];f=B['conditionalVarianceMean'];s=sgn(e-f)
            if not s:continue
            resolved=abs(e-f)>4*math.hypot(A['conditionalVarianceSE'],B['conditionalVarianceSE'])
            n+=1;nr+=int(resolved);x=info(a,key);y=info(b,key)
            for m in metrics:
                v=(1+s*sgn(x[m]-y[m]))/2;r[m].append(v)
                if resolved:rr[m].append(v)
        counts[key]=(n,nr)
        for m,v in r.items():rows[m].append(statistics.mean(v))
        for m,v in rr.items():diff[m].append(statistics.mean(v))
    return {'all':{m:statistics.mean(v)for m,v in rows.items()},'separated':{m:statistics.mean(v)for m,v in diff.items()},'counts':counts}
def main():
    rows=[x for v in data.values()for x in v.values()];rat=[x['varianceRatioToBound']for x in rows if x['varianceRatioToBound'] is not None]
    z=[abs(x['pairedMseMinusVariance'])/x['pairedSE']for x in rows if x['pairedSE']>0];bias=[abs(x['meanNormalizedBias'])/x['biasSE']for x in rows if x['biasSE']>0]
    print('MC cells',len(rows),'draws',sum(x['draws']for x in rows),'max paired standardized MSE vs martingale estimator',max(z),'max standardized bias',max(bias))
    print('bound ratios minimum/median/maximum',min(rat),statistics.median(rat),max(rat),'positive bound but zero SR',sum(r==0 for r in rat))
    out={}
    for p in (2,4,5,6,8):
        ms=[m for m in data if scores[m]['order']==p]
        for cohort,nn in [('all',ms),('ordinary',[m for m in ms if scores[m]['family'] not in ('contrived order2','six-stage stress')])]:
            if len(nn)<2:continue
            d=cmp(nn,cohort=='ordinary');out[f'{p}/{cohort}']=d
            print('p',p,cohort,len(nn),'pairs',sum(a for a,b in d['counts'].values()),'separated',sum(b for a,b in d['counts'].values()))
            print('  all', {m:round(v,3)for m,v in d['all'].items()})
            print('  separated', {m:round(v,3)for m,v in d['separated'].items()})
    (H/'analysis.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n')
if __name__=='__main__':main()
