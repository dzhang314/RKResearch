import json,statistics
from pathlib import Path
from collections import defaultdict
import numpy as np
from scipy.stats import spearmanr
B=Path(__file__).resolve().parent
s=json.loads((B/'refined-scores.json').read_text())
r=json.loads((B/'increment.json').read_text())
metrics=['sumB','maxA','sumA','orderCond','orderCondL1','degreeNormalizedCond','degreeNormalizedRMS','degreeNormalizedMean','monomialCancellation','monomialCancellationRoot','monomialCancellationMean','absolutePathMajorant','linearCond','stagePeak','stageGain','stageGainInf','weightedResidual','weightL2','weightLinf','sumRMS','sumRMSWithCoef','sumWorst','pathL2','pathLinf','firstPathMoment']
groups={f'p={p}':[m for m in s if s[m]['order']==p] for p in (2,3,4,5)}
groups['all']=list(s);groups['moderate']=[m for m in s if s[m]['weightedResidual']<25]
ns=sorted({a[1] for a in r})
def rho(x,y):
    x=[float(f'{v:.12g}') for v in x];y=[float(f'{v:.12g}') for v in y]
    if len(x)<3 or len(set(x))<2 or len(set(y))<2:return None
    return float(spearmanr(x,y).statistic)
for index,label in [(5,'actual increment'),(6,'coefficient rounding'),(7,'arithmetic-only increment')]:
    print(label)
    for div in (1,8,64):
        print(' scale divisor',div)
        vals=defaultdict(list)
        for row in r:
            if row[3]==div and row[4] in (24,53): vals[row[0],row[1],row[4]].append(row[index])
        ag={k:statistics.median(v) for k,v in vals.items()}
        for name,ms in groups.items():
            results={}
            for k in metrics:
                rr=[]
                for n in ns:
                    for bit in (24,53):
                        sel=[m for m in ms if (m,n,bit) in ag]
                        x=rho([s[m][k] for m in sel],[ag[m,n,bit] for m in sel])
                        if x is not None:rr.append(x)
                if rr:results[k]=statistics.median(rr)
            print(name,' '.join(f'{k}={v:+.3f}' for k,v in sorted(results.items(),key=lambda x:-x[1])))
print('N',len(r))
