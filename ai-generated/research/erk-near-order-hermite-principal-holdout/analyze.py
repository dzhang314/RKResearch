#!/usr/bin/env python3
"""Paired held-out error and signed-prediction comparisons, with no fitted weights."""
from holdout import *
from statistics import median
from itertools import combinations,product
from pathlib import Path
C=gzread(HERE/'holdout-cells.json.gz')
assert len(C)==37 and all(len(c['rows'])==180 and not c['failures']for c in C)
P=gzread(PRO/'profiles.json.gz')
profiles={(r['p'],r['variant']):r for r in P}
R=[dict(r,id=c['id'],index=c['index'],source=c['source'],domain=c['domain'],affine=c['affineControl'])
   for c in C for r in c['rows']]
assert len(R)==6660 and all(r['guard']is None and r['actualResolved']and r['predictionResolved'] for r in R)
K=('id','state','p','div','bits')
groups={}
for r in R:
    k=tuple(r[a]for a in K);m=r['mode'];assert m not in groups.setdefault(k,{})
    groups[k][m]=r
assert all(set(d)==set(METHODS)for d in groups.values())
def desc(v):
    if not v:return None
    return dict(n=len(v),minimum=min(v),median=median(v),maximum=max(v))
def pairs(x,y):return (x>y)-(x<y)
def rank_group(g):
    # Exclude the three deliberate affine controls: their exact maps coincide.
    S={k:{'correct':0,'wrong':0,'tie':0}for k in ('signed','relative L1','relative L2','relative Linf','conventional L1','conventional L2','conventional Linf','chain')}
    actualTie=0
    for d in g:
        p=d['taylor']['p']
        for m,l in combinations(METHODS,2):
            a,b=d[m],d[l]
            s=pairs(a['error'],b['error'])
            if not s:actualTie+=1;continue
            sp=pairs(a['predicted'],b['predicted'])
            for k in S:
                if k=='signed':s0=sp
                elif k=='chain':s0=0
                else:
                    group,y=k.split()
                    v=lambda m:1. if m=='taylor'else profiles[(p,m)][group][y]
                    s0=pairs(v(m),v(l))
                S[k]['correct'if s0==s else 'wrong'if s0 else 'tie']+=1
    return dict(actualTie=actualTie,groups=len(g),scores=S)
def differences(g,a,b):
    # positive: method b has smaller error than method a
    z=[d[a]['error']-d[b]['error']for d in g]
    return dict(desc(z),wins=sum(x>0 for x in z),ties=sum(x==0 for x in z),wins1bit=sum(x>=1 for x in z),losses1bit=sum(x<=-1 for x in z))
def calibration(r):
    z=[x['vectorDiscrepancy']for x in r];xx=[x['cosine']for x in r]
    return dict(vector=desc(z),within1percent=sum(x<.01 for x in z),within10percent=sum(x<.1 for x in z),
             cosine=desc(xx),magnitudeBits=desc([abs(x['predicted']-x['error'])for x in r]),
             worst=[{a:x[a]for a in ('id','state','p','mode','div','error','predicted','vectorDiscrepancy','cosine')} for x in sorted(r,key=lambda x:x['vectorDiscrepancy'],reverse=True)[:3]])
def complete(ds,pp=None,qq=576,dd=None,ss=None):
    return [v for v in groups.values() if not v['taylor']['affine'] and
           (pp is None or v['taylor']['p']==pp)and
           (dd is None or v['taylor']['div']==dd)and
           v['taylor']['bits']==qq and (ss is None or v['taylor']['source']==ss)]
a=[r for r in R if r['affine']and r['bits']==576]
Affine=[]
for v in groups.values():
    if v['taylor']['affine']and v['taylor']['bits']==576:
        Affine.append((max(x['predicted']for x in v.values())-min(x['predicted']for x in v.values()),
                       max(x['error']for x in v.values())-min(x['error']for x in v.values())))
assert max(max(x)for x in Affine)<1e-12
refs=[r for c in C for r in c['references']]
audits=[r['independent']for r in refs if r['independent']]
assert len(audits)==37
summary=dict(counts=dict(models=len(C),states=74,nonControlModels=34,affineModels=3,rows=len(R),
    casesBySuite=dict(collections.Counter(c['source']for c in C)),
    casesByDomain=dict(collections.Counter(c['domain']for c in C)),refs=len(refs),predictions=sum(len(c['predictions'])for c in C),
    affineHighGroups=len(Affine),affineMaxLog2MagnitudeDifferences=str(max(max(x)for x in Affine))),
    reference=dict(audits=len(audits),worstIndependentLog2=max(x['log2']for x in audits),
        worstFinalAgreementLog2=max(r['attempts'][-1]['log2']for r in refs),refinements=dict(collections.Counter(r['attempts'][-1]['sub'][1]for r in refs)),
        smallestHighActualMargin=min(r['error']-r['errorFloor']for r in R if r['bits']==576),
        smallestPredictionMargin=min(r['predicted']-r['predictionFloor']for r in R)),
    cells={},rank={},bySuite={},byModel={},transformedCoefficientCap={})
for p in ORDERS:
    summary['transformedCoefficientCap'][str(p)]={}
    for m in ('original','centered'):
        A,b,ix,cc=table(p,m)
        v=max(Q(1),*(abs(x)for row in A for j,x in row),*(abs(x)for j,x in b))
        summary['transformedCoefficientCap'][str(p)][m]={'exact':str(v),'decimal':float(v)}
for q,d in ((576,2),(576,32),(576,512),(53,2),(113,2)):
    for p in (None,*ORDERS):
        g=complete(groups,p,q,d)
        key=f'q{q} div{d}'+(''if p is None else f' p{p}')
        z=[r for v in g for r in v.values()]
        summary['cells'][key]=dict(calibration=calibration(z),
             methodCalibration={m:calibration([r for r in z if r['mode']==m])for m in METHODS},
             comparisons={f'{a}->{b}':differences(g,a,b)for a,b in (('taylor','original'),('taylor','centered'),('original','centered'))})
        summary['rank'][key]=rank_group(g)
    for suite in ('earth','gap'):
        key=f'{suite} q{q} div{d}';g=complete(groups,None,q,d,suite)
        summary['bySuite'][key]=dict(comparison={f'{a}->{b}':differences(g,a,b)for a,b in (('taylor','original'),('taylor','centered'),('original','centered'))},rank=rank_group(g))
for c in C:
    if c['affineControl']:continue
    g=[v for v in groups.values()if v['taylor']['id']==c['id']and v['taylor']['bits']==576 and v['taylor']['div']==512]
    summary['byModel'][c['id']]=dict(centeredVsOriginal=differences(g,'original','centered'),centeredVsTaylor=differences(g,'taylor','centered'))
gzwrite(HERE/'summary.json.gz',summary)
print('COUNTS',json.dumps(summary['counts'],sort_keys=True))
print('REFERENCE',json.dumps(summary['reference'],sort_keys=True))
for k,v in summary['cells'].items():
    ca=v['calibration'];z=v['comparisons'];print(k,'vector median',f'{ca["vector"]["median"]:.6g}', 'max',f'{ca["vector"]["maximum"]:.6g}', 'within 1pct',ca['within1percent'],'/',ca['vector']['n'])
    print('  pairs',' '.join(f"{f}: {x['median']:+.4f} bits {x['wins']}/{x['n']} wins"for f,x in z.items()))
    if ' p' not in k:print('  rank',json.dumps(summary['rank'][k],sort_keys=True))
print('WORST FINE',json.dumps(summary['cells']['q576 div512']['calibration']['worst']))
print('MODEL COMPARISONS high fine:')
for k,v in summary['byModel'].items():
    a,b=v['centeredVsOriginal'],v['centeredVsTaylor'];print(k,f"{a['median']:+.3f} [{a['wins']}/{a['n']}] relative old; {b['median']:+.3f} [{b['wins']}/{b['n']}] relative Taylor")
