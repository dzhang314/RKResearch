"""Within-order rank-based, block-balanced dimensional analysis of observed accuracy."""
import json,statistics,math
from collections import defaultdict
from pathlib import Path
import numpy as np
from scipy.stats import rankdata
B=Path(__file__).resolve().parent
S=json.loads((B/'refined-scores.json').read_text())
H=json.loads((B/'holdout.json').read_text())
I=json.loads((B/'increment.json').read_text())
M=[m for m in S if S[m]['order']>1]
order=np.array([S[m]['order'] for m in M]);N=len(M)
rng=np.random.default_rng(20261205)
def ranks(v):
    v=np.array(v,float);result=np.zeros(len(M))
    for p in (2,3,4,5):
        j=order==p
        if not np.all(np.isfinite(v[j])):raise ValueError('missing method')
        x=rankdata(v[j]);sd=x.std()
        result[j]=(x-x.mean())/sd if sd else 0
    return result
def build(data,idx,block,keyfunc,filterfunc=lambda r:True,zero=0):
    values=defaultdict(list)
    for r in data:
        if r[0] not in M or r[idx] is None or not filterfunc(r):continue
        v=r[idx];v=0 if abs(v)<zero else float(f'{v:.12g}')
        values[(r[0],r[1],keyfunc(r))].append(v)
    systems=sorted({k[1] for k in values});ans=[]
    for n in systems:
        cols=[]
        for k in sorted({k[2] for k in values if k[1]==n}):
            if not all((m,n,k) in values for m in M):continue
            v=ranks([statistics.median(values[m,n,k]) for m in M])
            if np.std(v)>0:cols.append(v)
        if cols:
            v=np.mean(cols,axis=0)
            if np.std(v)>0:ans.append((block,n,v/np.std(v)))
    return ans
F=build(H,4,'local truncation',lambda r:r[3],zero=1e-35)+build(H,6,'global truncation',lambda r:r[3],zero=1e-35)
F+=build(I,7,'arithmetic increment',lambda r:(r[3],r[4]),lambda r:r[4] in (24,53),zero=1e-20)
F+=build(I,6,'coefficient quantization',lambda r:(r[3],r[4]),lambda r:r[4] in (24,53),zero=1e-20)
# trajectory roundoff (same-tableau, not true-flow)
F+=build(H,14,'trajectory roundoff',lambda r:r[3],zero=1e-35)
F=F+[]; blocks=list(dict.fromkeys(a[0] for a in F))
def matrix(fs):
    ns={b:sum(a[0]==b for a in fs) for b in blocks}
    return np.column_stack([v/np.sqrt(ns[b]) for b,n,v in fs])
def pca(fs):
    x=matrix(fs);u,s,v=np.linalg.svd(x,full_matrices=False)
    return u,s*s/sum(s*s),v
def cor(a,b):return float(np.dot(a,b)/(np.linalg.norm(a)*np.linalg.norm(b))) if np.linalg.norm(a)*np.linalg.norm(b)>0 else 0
u,e,v=pca(F)
# orient PC1 positively with arithmetic, PC2 positively with truncation, PC3 coefficient
orient=['arithmetic increment','global truncation','coefficient quantization']
for i,b in enumerate(orient):
    z=cor(u[:,i],np.mean([w for a,n,w in F if a==b],axis=0))
    if z<0:u[:,i]*=-1;v[i]*=-1
print('methods',N,'systems per block',[(b,sum(a[0]==b for a in F)) for b in blocks])
print('variance fractions',np.round(e[:10],4))
print('block loading signed correlations with PCs 1..5; absolute variance shares')
for b in blocks:
    idx=[i for i,a in enumerate(F) if a[0]==b]
    w=np.mean([F[i][2] for i in idx],axis=0)
    print(b, np.round([cor(w,u[:,k]) for k in range(5)],3),np.round(np.sum(v[:5,idx]**2,axis=1),3))
# group-preserving parallel analysis: preserve local/global and multiple error blocks per system
# correlations, shuffle method labels within each order independently for each system.
null=[]
for _ in range(200):
    per={}
    for b,n,w in F:
        if n in per:continue
        q=np.arange(N)
        for p in (2,3,4,5):
            j=np.flatnonzero(order==p);q[j]=rng.permutation(j)
        per[n]=q
    _,ev,_=pca([(b,n,w[per[n]]) for b,n,w in F])
    null.append(ev)
null=np.array(null)
print('parallel analysis 95% null',np.round(np.quantile(null,.95,axis=0)[:10],4))
# robustness: split systems randomly into disjoint held-out sets, paired blocks move together
# compare singular-value cosines of method-space subspaces; no assertion of independent sampling.
systems=sorted({n for b,n,w in F});cors=[]
for _ in range(100):
    perm=rng.permutation(systems);a=set(perm[:len(perm)//2]);left=[x for x in F if x[1] in a];right=[x for x in F if x[1] not in a]
    if set(x[0] for x in left)!=set(blocks) or set(x[0] for x in right)!=set(blocks):continue
    l,_,_=pca(left);r,_,_=pca(right)
    cors.append([abs(cor(l[:,0],r[:,0])),*np.linalg.svd(l[:,:2].T@r[:,:2],compute_uv=False),*np.linalg.svd(l[:,:3].T@r[:,:3],compute_uv=False)])
print('split reproducibility medians PC1; top2 cosines; top3 cosines',np.round(np.median(cors,axis=0),3),'splits',len(cors))
keys=['treeL1','treeL2','treeLinf','relativeTreeLinf','scalarJetL1','sumB','firstPathMoment','absolutePathMajorant','orderCond','degreeNormalizedCond','monomialCancellationRoot','monomialCancellation','weightedResidual','stageGain','stagePeak']
R=np.array([ranks([float(f'{S[m][k]:.12g}') for m in M]) for k in keys])
print('candidate correlations with PCs 1..5')
for k,x in zip(keys,R):print(k,np.round([cor(x,u[:,j]) for j in range(5)],3))
# sequential residual prediction in method-space cross-validation, grouped by problem
# predict one system's within-order rank response from candidate measures, holding method out.
# Report leave-one-method-out crossvalidated R2, equal weighting across system blocks.
def loo_r2(x,y):
    # small fixed ridge to avoid singular design; standardized rank columns
    # intercept encoded by centering within order; y centered by construction.
    x=x.T;h=x@np.linalg.pinv(x.T@x+1e-8*np.eye(x.shape[1]))@x.T
    residual=(y-h@y)/np.maximum(1-np.diag(h),1e-10)
    return 1-np.dot(residual,residual)/np.dot(y,y)
# fixed shortlist, then see marginal gain for each candidate
short=['treeL1','treeLinf','sumB','absolutePathMajorant','orderCond']
def score(keys_):
    X=R[[keys.index(k) for k in keys_]]
    by={}
    for b in blocks:by[b]=np.mean([loo_r2(X,w) for a,n,w in F if a==b])
    return by
print('leave-one-method-out mean R2 by block',blocks)
for k in short:print('single',k, np.round(list(score([k]).values()),3))
print('shortlist',np.round(list(score(short).values()),3))
for k in short:print('without',k,np.round(list(score([x for x in short if x!=k]).values()),3))
# save for plot / subsequent held-out analysis
out={'methods':M,'blocks':blocks,'variance':e.tolist(),'null95':np.quantile(null,.95,axis=0).tolist(),'splitCosineMedian':np.median(cors,axis=0).tolist(),'blockCorr':{b:[cor(np.mean([w for a,n,w in F if a==b],axis=0),u[:,i]) for i in range(5)] for b in blocks},'candidateCorr':{k:[cor(x,u[:,j]) for j in range(5)] for k,x in zip(keys,R)},'shortlistLOO':score(short),'ablationLOO':{k:score([x for x in short if x!=k]) for k in short},'scores':{m:u[i,:5].tolist() for i,m in enumerate(M)}}
(B/'factor-results.json').write_text(json.dumps(out,indent=2))
