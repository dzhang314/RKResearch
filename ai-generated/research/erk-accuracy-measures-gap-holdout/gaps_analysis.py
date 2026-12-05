"""Domain/subtype balanced test; nested states/grids/precision are not new workloads."""
from pathlib import Path
import argparse,json,gzip,math,statistics
from collections import defaultdict
from scipy.stats import rankdata
import numpy as np
B=Path(__file__).resolve().parent
p=argparse.ArgumentParser();p.add_argument('--tables',type=Path);p.add_argument('--atlas',type=Path);a=p.parse_args()
tp=a.tables or (B.parent if (B.parent/'tables.py').exists() else B.parent/'erk-accuracy-measures-high-order-trajectory');ap=a.atlas or (B.parent/'structure_atlas' if (B.parent/'structure_atlas').exists() else B.parent/'erk-accuracy-measures-application-atlas')
def read(z):
    b=z.read_bytes();return json.loads(gzip.decompress(b) if b[:2]==b'\x1f\x8b' else b)
K=read(tp/'scores.json');S={s['id']:s for s in read(B/'catalog.json')};M=read(B/'matched-local.json.gz');C=read(ap/'matched-polynomials.json.gz')['scores']
def valid(a,b):
    if len(set(a))<2 or max(b)-min(b)<=max(1e-52,1e-11*max(b)):return None
    return float(np.corrcoef(rankdata(a),rankdata(b))[0,1])
def med(z):
    zz=[n for n in z if n is not None];return statistics.median(zz) if zz else None
def agg(xs):
    k=defaultdict(lambda:defaultdict(list))
    for n,v in xs.items():
        if v is not None:k[S[n]['broad_domain']][S[n]['subtype']].append(v)
    per={d:statistics.mean(statistics.mean(vals) for vals in row.values()) for d,row in k.items()}
    return {'n_systems':sum(t is not None for t in xs.values()),'n_domains':len(per),'equal_domain_subtype_mean':statistics.mean(per.values()) if per else None,'domains':per}
Q={}
intended=[n for n in S if n not in ('logistic-second-sensitivity','noncommuting-matrix-square-root','noncommuting-linear-time')]
def summar(zz):return {'mechanism_holdout':agg({n:zz[n] for n in intended}),'all_21':agg(zz),'by_system':zz}
R={n:read(B/'cache'/(n+'.json.gz')) for n in S}
for pan in ('p5','published-p5','p6','p7','p8'):
    ns=[n for n,z in K.items() if z['order']==int(pan[-1]) and ('published' not in pan or z['group']=='published')]
    for source,metric in [('trunc','treeL2'),('trunc','relativeTreeLinf'),('trunc','chainError'),('coeff','roundedConsistency'),('coeff','sumB'),('arith','sumB'),('arith','absolutePathMajorant')]:
        idx={'trunc':5,'coeff':6,'arith':8}[source]; zz={}
        for n,s in S.items():
            dd={(r[1],r[2],r[3],r[4]):r[idx] for r in R[n][0]}
            val=[]
            for k in (0,1):
                for h in (1,2):
                    for b in ([53] if source=='trunc' else (11,24,53)):
                        x=[K[m][metric+str(b) if metric=='roundedConsistency' else metric] for m in ns]
                        val.append(valid(x,[dd[m,k,h,b] for m in ns]))
            zz[n]=med(val)
        Q[pan+'/'+source+'/'+metric]=summar(zz)
for j,alpha in enumerate(('1/720','1/1000')):
    for metric in ('treeL2','treeLinf','relativeTreeLinf','branchedL2','chainError'):
        z={}
        for n,s in S.items():
            x=[C[alpha+'@'+u][metric] for u in M['u']]
            z[n]=med(valid(x,row[2][j]) for row in M['cases'][n]['matched'])
        Q['matched/'+alpha+'/'+metric]=summar(z)
    spread={n:statistics.median(max(r[2][j])/min(r[2][j]) for r in M['cases'][n]['matched']) for n in S}
    Q['spread/'+alpha]={'min':min(spread[n] for n in intended),'median':statistics.median(spread[n] for n in intended),'max':max(spread[n] for n in intended),'details':spread}
validate={'count':sum(len(v[0]) for v in R.values()),'below_floor':sum(len(v[2]) for v in R.values()),'failed':sum(len(v[3]) for v in R.values()),'max_ref_pair_difference':max(z[2] for v in R.values() for z in v[1]),'max_DOP853':max(z[3] for v in R.values() for z in v[1]),'max_exact_ref_difference':max(z[2] for v in M['cases'].values() for z in v['exact_reference']),'regular_polygon_exact':M['cases']['polygon-curvature-flow']['regular_polygon_exact']}
out={'holdout':intended,'validation':validate,'comparisons':Q};gzip.GzipFile(B/'validation.json.gz','wb',mtime=0).write(json.dumps(out,separators=(',',':')).encode())
print(validate)
for z in Q:
    if z.startswith(('p5','published-p5','matched','spread')): print(z, Q[z].get('mechanism_holdout',{}).get('equal_domain_subtype_mean'),[Q[z].get(k) for k in ('min','median','max')] if z.startswith('spread') else '')
