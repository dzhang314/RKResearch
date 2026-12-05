import json,statistics,math
from pathlib import Path
from collections import defaultdict
import numpy as np
from scipy.stats import spearmanr
B=Path(__file__).resolve().parent
s=json.loads((B/'refined-scores.json').read_text())
d=json.loads((B/'holdout.json').read_text())
def med(x):return statistics.median(x)
def rho(a,b):
    a=[float(f'{x:.12g}') for x in a];b=[float(f'{x:.12g}') for x in b]
    if len(a)<3 or len(set(a))<2 or len(set(b))<2:return None
    return float(spearmanr(a,b).statistic)
groups={f'p={p}':[m for m in s if s[m]['order']==p] for p in (2,3,4,5)}
groups['all']=list(s)
groups['moderate']=[m for m in s if s[m]['weightedResidual']<25]
names=sorted({r[1] for r in d})
trunc=['treeL1','treeL2','treeLinf','relativeTreeL1','relativeTreeLinf','scalarJetL1','scalarJetLinf','chainError']
cond=['orderCond','orderCondL1','degreeNormalizedCond','degreeNormalizedRMS','degreeNormalizedMean','monomialCancellation','monomialCancellationRoot','monomialCancellationMean','linearCond','stagePeak','stageGain','stageGainInf','weightedResidual','sumB','maxA','sumA','absolutePathMajorant']
def compare(rows,idx,metrics,gs,scales,systems):
    vals=defaultdict(list)
    for r in rows:
        if r[idx] is not None:vals[r[0],r[1],r[3]].append(r[idx])
    val={k:med(v) for k,v in vals.items()}
    for g,ms in gs.items():
        result={}
        for k in metrics:
            rhos=[]
            for n in systems:
                for l in scales:
                    good=[m for m in ms if (m,n,l) in val]
                    r=rho([s[m][k] for m in good],[val[m,n,l] for m in good])
                    if r is not None:rhos.append(r)
            if rhos:result[k]=med(rhos)
        print(g,len(ms), ' '.join(f'{k}={r:+.3f}' for k,r in sorted(result.items(),key=lambda x:-x[1])))
print('holdout dataset',len(d),'rows',len(s),'methods',len(names),'systems', 'failed arithmetic',sum(r[7] is None for r in d))
for idx in (4,5,6):
    print('truncation',('first','peak','final')[idx-4])
    compare(d,idx,trunc,{k:v for k,v in groups.items() if k.startswith('p=')},(16,32,64),names)
for idx in (13,14,15,19,20,21):
    print('roundoff',idx)
    compare(d,idx,cond,groups,(16,32,64),names)
print('Scalar systems only, principal truncation first')
compare(d,4,trunc,{k:v for k,v in groups.items() if k.startswith('p=')},(32,64),[n for n in names if n in ('quadratic decay','cubic decay','reciprocal growth','exponential decay rate','tanh relaxation')])
# cross-check analytic flow against Richardson based on study flow implementation
