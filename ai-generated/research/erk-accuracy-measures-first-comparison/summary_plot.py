import json,statistics
from collections import defaultdict
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from scipy.stats import spearmanr
B=Path(__file__).resolve().parent
s=json.loads((B/'refined-scores.json').read_text())
def corr(x,y):
    x=[float(f'{v:.12g}') for v in x];y=[float(f'{v:.12g}') for v in y]
    if len(x)<3 or len(set(x))<2 or len(set(y))<2:return np.nan
    return spearmanr(x,y).statistic
def matrix(data,groups,keys,scales,idx,cond=lambda r:True):
    d=defaultdict(list)
    for r in data:
        if cond(r) and r[idx] is not None:d[(r[0],r[1],*scales(r))].append(r[idx])
    med={k:statistics.median(v) for k,v in d.items()};cases=sorted({k[1:] for k in med})
    out=[]
    for ms in groups:
        row=[]
        for key in keys:
            vals=[]
            for c in cases:
                good=[m for m in ms if (m,*c) in med]
                vals.append(corr([s[m][key] for m in good],[med[(m,*c)] for m in good]))
            row.append(np.nanmedian(vals) if np.isfinite(vals).any() else np.nan)
        out.append(row)
    return np.array(out)
tr=json.loads((B/'holdout.json').read_text())
ri=json.loads((B/'increment.json').read_text())
g=[[m for m in s if s[m]['order']==p] for p in (2,3,4,5)]
tk=['treeL1','treeL2','treeLinf','relativeTreeLinf','scalarJetL1']
rk=['sumB','firstPathMoment','absolutePathMajorant','orderCond','weightedResidual','stageGain','stagePeak']
tm=matrix(tr,g,tk,lambda r:(r[3],),6)
rm=matrix(ri,[list(s),[m for m in s if s[m]['weightedResidual']<25]],rk,lambda r:(r[3],r[4]),5,lambda r:r[4] in (24,53))
fig,axes=plt.subplots(2,1,figsize=(10.5,7.3),height_ratios=[1.5,1],layout='constrained')
for ax,m,labels,groups,title in [(axes[0],tm,['Tree ℓ₁','Tree ℓ₂','Tree ℓ∞','Relative ℓ∞','Scalar jet ℓ₁'],['Order 2','Order 3','Order 4','Order 5'],'True-flow final truncation error · 9 exact-flow ODEs'),(axes[1],rm,['|b|₁','First path','Path sum','Order cond.','Weighted disk','Stage gain','Stage peak'],['All 46','Moderate 33'],'One-step increment roundoff · 26 ODEs, 3 step scales, 2 precisions')]:
    im=ax.imshow(m,vmin=-1,vmax=1,cmap='RdBu',aspect='auto')
    ax.set_xticks(range(len(labels)),labels,fontsize=10);ax.set_yticks(range(len(groups)),groups,fontsize=11)
    for i in range(m.shape[0]):
        for j in range(m.shape[1]):
            a=m[i,j];ax.text(j,i,f'{a:.2f}',ha='center',va='center',color='white' if abs(a)>.60 else '#222',fontsize=12,fontweight='bold')
    ax.set_title(title,fontsize=13,loc='left',pad=12)
fig.colorbar(im,ax=axes,shrink=.8,label='Median Spearman rank correlation')
fig.suptitle('How well do intrinsic RK measures predict observed accuracy?',fontsize=16,fontweight='bold')
fig.savefig(B/'accuracy-comparison.png',dpi=180)
print('truncation',tm.tolist());print('roundoff',rm.tolist())
