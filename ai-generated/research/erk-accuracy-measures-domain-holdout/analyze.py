import json,statistics,math,os
from pathlib import Path
from collections import defaultdict,Counter
import numpy as np
from scipy.stats import rankdata,spearmanr
B=Path(__file__).resolve().parent
S=json.loads((B/'broad-scores.json').read_text())
d=json.loads((B/'broad-results.json').read_text());R=d['data']
if os.environ.get('RK_NEW_ONLY'):
    old={'Heun','Midpoint','RK2 a=2/3','RK2 a=0.01','RK4','RK4 3/8','RK4 a32=1/3','ERK5 u=0.3','ERK5 u=10','ERK5 u=3/10,alpha=1/1500','RK3 a=1/2,b=1','RK3 a=1/3,b=2/3'}
    S={k:v for k,v in S.items() if k not in old};R=[r for r in R if r[0] not in old]
M=[m for m in S if S[m]['order'] in (2,3,4,5)]
order=np.array([S[m]['order'] for m in M]);N=len(M)
domain={r[1]:r[2] for r in R};names=sorted(domain)
blocknames=['local truncation','global truncation','arithmetic increment','coefficient quantization','trajectory roundoff']
metrics=['treeL1','treeLinf','treeL2','relativeTreeLinf','sumB','absolutePathMajorant','firstPathMoment','orderCond','quantConsistencyRMSsample','quantConsistencyRMS']
def rank(v,oo):
    v=np.array(v);out=np.zeros(len(v))
    for p in set(oo):
        j=oo==p;x=rankdata(v[j]);out[j]=(x-x.mean())/x.std() if x.std()>0 else 0
    return out
def build(data,idx,block):
    d=defaultdict(list)
    for r in data:
        if r[0] not in M:continue
        v=r[idx];d[(r[0],r[1],r[4],r[5])].append(0 if v<1e-35 else float(f'{v:.12g}'))
    out=[]
    for n in names:
        cols=[]
        for div in (1,2):
            for bits in (24,53):
                if not all((m,n,div,bits) in d for m in M):continue
                v=rank([statistics.median(d[m,n,div,bits]) for m in M],order)
                if v.std()>0:cols.append(v)
        if cols:
            v=np.mean(cols,axis=0)
            if v.std()>0:out.append((block,n,v/v.std()))
    return out
F=sum([build(R,idx,b) for idx,b in zip((6,8,14,13,10),blocknames)],[])
def mat(fs,balance='domain'):
    cnt=Counter((b,domain[n]) for b,n,w in fs);bd=Counter(b for b,_ in cnt);bs=Counter(b for b,n,w in fs)
    return np.column_stack([w/math.sqrt(bs[b] if balance=='system' else bd[b]*cnt[b,domain[n]]) for b,n,w in fs])
def pca(fs,balance='domain'):
    u,s,v=np.linalg.svd(mat(fs,balance),full_matrices=False);return u,s*s/sum(s*s),v
def cor(a,b):return float(np.dot(a,b)/(np.linalg.norm(a)*np.linalg.norm(b))) if np.linalg.norm(a)*np.linalg.norm(b)>0 else 0
def rotate(u,fs):
    P=np.array([[cor(np.mean([w for a,n,w in fs if a==b],axis=0),u[:,i]) for i in range(3)] for b in blocknames])
    rot=np.eye(3);last=0
    for _ in range(100):
        lam=P@rot;U,s,V=np.linalg.svd(P.T@(lam**3-lam@np.diag(np.sum(lam**2,axis=0))/len(P)));rot=U@V
        d=sum(s)
        if d<=last*(1+1e-7):break
        last=d
    axes=u[:,:3]@rot;P=P@rot
    # orient and permute by maximizing matching absolute anchor correlation
    import itertools
    anchor=[2,1,3]
    perm=max(itertools.permutations(range(3)),key=lambda p:sum(abs(P[a,j]) for a,j in zip(anchor,p)))
    axes=axes[:,perm];P=P[:,perm]
    for j,a in enumerate(anchor):
        if P[a,j]<0:axes[:,j]*=-1;P[:,j]*=-1
    return axes,P
u,e,v=pca(F);axes,p=rotate(u,F)
print('Methods',len(S),'PCA methods',N,'order counts',Counter(order),'systems',len(names),'domains',Counter(domain.values()),'rows',len(R),'failures',len(d['failures']))
print('Block columns',Counter(b for b,n,w in F))
print('Domain-balanced variance',np.round(e[:7],4),'top 3',sum(e[:3]))
for b,row in zip(blocknames,p):print('block',b,np.round(row,3))
for k in metrics:
    x=rank([float(f'{S[m][k]:.12g}') for m in M],order)
    print('proxy',k,np.round([cor(x,axes[:,j]) for j in range(3)],3))
rng=np.random.default_rng(20261205);null=[]
for _ in range(200):
    per={}
    for b,n,w in F:
        if n not in per:
            q=np.arange(N)
            for po in set(order):
                j=np.flatnonzero(order==po);q[j]=rng.permutation(j)
            per[n]=q
    _,ee,_=pca([(b,n,w[per[n]]) for b,n,w in F]);null.append(ee)
print('null 95th percentile',np.round(np.quantile(null,.95,axis=0)[:7],4))
# Compare independent problem split by domain, not random duplicate systems.
domains=sorted(set(domain.values()));cos=[]
for _ in range(100):
    perm=rng.permutation(domains);sel=set(perm[:len(perm)//2])
    l,_,_=pca([x for x in F if domain[x[1]] in sel]);r,_,_=pca([x for x in F if domain[x[1]] not in sel])
    cos.append(np.linalg.svd(l[:,:3].T@r[:,:3],compute_uv=False))
print('domain split median top3 cosines',np.round(np.median(cos,axis=0),3))
# Rank-correlation aggregated with equal domain weight within fixed order; skip ties.
data=defaultdict(list)
for r in R:
    for idx in (8,13,14):data[(r[0],r[1],r[4],r[5],idx)].append(r[idx])
agg={k:statistics.median(v) for k,v in data.items()}
def bydomain(ms,idx,k):
    D=defaultdict(list)
    for n in names:
        for div in (1,2):
            for bits in (24,53):
                sel=[m for m in ms if (m,n,div,bits,idx) in agg]
                if len(sel)<3:continue
                a=[float(f'{S[m][k]:.12g}') for m in sel];b=[float(f'{agg[m,n,div,bits,idx]:.12g}') for m in sel]
                if len(set(a))<2 or len(set(b))<2:continue
                D[domain[n]].append(spearmanr(a,b).statistic)
    return {k:statistics.median(v) for k,v in D.items()}
print('Truncation final per-order (median of domain medians)')
for p0 in (2,3,4,5):
    ms=[m for m in S if S[m]['order']==p0]
    print(p0,{k:round(statistics.median(v.values()),3) if v else None for k in metrics[:4] if (v:=bydomain(ms,8,k))})
print('Arithmetic and quantization per domain (all methods within original orders 2..5; report within-order median by domain)')
for idx,keys in [(14,metrics[4:8]),(13,metrics[8:])]:
    for k in keys:
        dd=defaultdict(list)
        for po in (2,3,4,5):
            for dom,x in bydomain([m for m in S if S[m]['order']==po],idx,k).items():dd[dom].append(x)
        print(k,{dom:round(statistics.median(values),3) for dom,values in sorted(dd.items())},'balanced',round(statistics.median([statistics.median(x) for x in dd.values()]),3))
