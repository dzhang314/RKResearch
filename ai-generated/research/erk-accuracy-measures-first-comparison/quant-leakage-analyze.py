import json,statistics,math
from pathlib import Path
from collections import defaultdict
from scipy.stats import spearmanr
import numpy as np
B=Path(__file__).resolve().parent
S=json.loads((B/'quant-leakage-results.json').read_text());Q=json.loads((B/'quant-leakage-sampled.json').read_text())
R=json.loads((B/'quant-leakage-test.json').read_text())
s2={m:(v['order2RMS'] if v['order2RMS'] is not None else Q[m]) for m,v in S.items()}
zero=[m for m,v in S.items() if v['order1RMS']==0 and m!='Euler']
print('zero first-order subgroup',len(zero),zero)
print('order2 exact nonzero',[(m,round(s2[m],8)) for m in zero])
def analysis(idx,div,ms,metric):
    vals=defaultdict(list)
    for r in R:
        if r[3]==div and r[idx] is not None:vals[(r[0],r[1],r[4])].append(0 if r[idx]<1e-20 else r[idx])
    ag={k:statistics.median(v) for k,v in vals.items()};conds=sorted({k[1:] for k in ag})
    rr=[]
    for n,bits in conds:
        sel=[m for m in ms if (m,n,bits) in ag]
        if len(sel)<3:continue
        x=[float(f'{metric[m]:.12g}') for m in sel];y=[float(f'{ag[m,n,bits]:.12g}') for m in sel]
        if len(set(x))<2 or len(set(y))<2:continue
        rr.append(spearmanr(x,y).statistic)
    return statistics.median(rr) if rr else None,len(rr)
for msname,ms in [('all',list(S)),('zero-first-order',zero)]:
    for div in (1,8,64):
        print(msname,div,'raw order1',analysis(5,div,ms,{m:v['order1RMS'] for m,v in S.items()}),'raw order2',analysis(5,div,ms,s2),'residual order2',analysis(6,div,ms,s2))
for div in (1,8,64):
    err=[abs(r[6]-r[7])/r[7] for r in R if r[3]==div and r[7]>1e-12 and r[6] is not None]
    print('relative deviation from asymptotic order2',div,np.quantile(err,[.5,.9,.99]))
print('rows',len(R))
for m in ('paired dyadic','paired nondyadic'):
    rows=[r for r in R if r[0]==m and r[1]=='linear decay' and r[3]==64]
    print(m,'linear decay at smallest scale',[(r[4],r[6],r[7]) for r in rows[:2]])
