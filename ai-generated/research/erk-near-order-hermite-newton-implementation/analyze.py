#!/usr/bin/env python3
"""Deterministic aggregate tables; guards never count as accurate outcomes."""
from pathlib import Path
import json,gzip,math,statistics as S,collections as C
HERE=Path(__file__).resolve().parent
R=json.load(gzip.open(HERE/'cells.json.gz','rt'));T=json.loads((HERE/'tables.json').read_text())
K=json.loads((HERE/'checks.json').read_text());REF=json.load(gzip.open(HERE/'reference.json.gz','rt'))
MODES=('raw','sample','algebra');P=sorted({r['p']for r in R});Q=sorted({r['q']for r in R});G=sorted({r['k']for r in R})
assert len(R)==len(P)*len(Q)*len(G)*48*3
assert len({(r['p'],r['k'],r['q'],r['model'],r['state'],r['step'],r['mode'])for r in R})==len(R)
def quant(x,q):
    z=sorted(v for v in x if v is not None)
    return z[math.floor(q*(len(z)-1))]if z else None
def med(x):
    z=[v for v in x if v is not None];return S.median(z)if z else None
def stats(rows):
    ok=[r for r in rows if r['actual_status']=='ok']
    by=lambda c:[r.get(c)for r in ok]
    # Zero errors are absent in the frozen panel; None otherwise means
    # an unavailable channel, not a positive numerical floor.
    assert all(r.get('implemented')is not None for r in ok)
    return dict(n=len(rows),actualOk=len(ok),storedOk=sum(r['stored_status']=='ok'for r in rows),
        underOnePercent=sum(r.get('implemented',math.inf)<math.log2(.01)for r in ok),
        reachesTruncation=sum(r['implemented']<=r['trunc']for r in ok),
        truncationResolved=sum(r['trunc_resolved']for r in rows),
        totalResolved=sum(r.get('total_resolved',False)for r in rows),
        **{name:dict(median=med(by(name)),q10=quant(by(name),.1),q90=quant(by(name),.9),
                    n=sum(v is not None for v in by(name)))for name in ('implemented','storage','arithmetic','total')})
summary=dict(orders=P,coalescencePowers=G,precision=Q,rows=len(R),
    references=dict(count=len(REF),reused=sum(r['reused']for r in REF),
                    new=sum(not r['reused']for r in REF)),
    mapChecks=dict(exact=sum(r['type']=='rational-equality'for r in K),
                   high=sum(r['type']=='intended-high-equality'for r in K),
                   worstHighLog2=max(r['log2']for r in K if r.get('log2')is not None)),
    storedChecks=dict(**C.Counter(r['stored_status']for r in R),
                      maxLog2ReplayRelativeTrueIncrement=max(r['stored_replay']for r in R if r.get('stored_replay')is not None),
                      maxLog2ReplayScaled=max(r['stored_replay_relative_scale']for r in R if r.get('stored_replay_relative_scale')is not None)),
    modes={m:stats([r for r in R if r['mode']==m])for m in MODES})
summary['precisionByMode']={str(q):{m:stats([r for r in R if r['q']==q and r['mode']==m])for m in MODES}for q in Q}
summary['cells']=[]
for p in P:
 for k in G:
  for q in Q:
   groups={m:[r for r in R if r['p']==p and r['k']==k and r['q']==q and r['mode']==m]for m in MODES}
   assert all(len(x)==48 for x in groups.values())
   a=groups['algebra'];tr=med(r['trunc']for r in a)
   summary['cells'].append(dict(p=p,k=k,q=q,trunc=tr,modes={m:stats(v)for m,v in groups.items()}))
summary['operationRatio']={}
for p in P:
    raw={(r['k'],r['model']):r['ops']for r in R if r['p']==p and r['mode']=='raw'}
    z={}
    for m in MODES:
        rr={(r['k'],r['model']):r['ops']for r in R if r['p']==p and r['mode']==m}
        z[m]=dict(median=med(rr[k]/raw[k]for k in raw),minimum=min(rr[k]/raw[k]for k in raw),
                  maximum=max(rr[k]/raw[k]for k in raw))
    summary['operationRatio'][str(p)]=z
# Oracle grid minimum at fixed p/q/problem: guards incur failure, no fabricated floor.
summary['oracleGridMinimum']=[]
for p in P:
 for q in Q:
    z={}
    for m in MODES:
        groups=C.defaultdict(list)
        for r in R:
            if (r['p'],r['q'],r['mode'])!=(p,q,m):continue
            groups[(r['model'],r['state'],r['step'])].append(r)
        assert len(groups)==48 and all(len(x)==len(G)for x in groups.values())
        best=[min((r for r in g if r['actual_status']=='ok'),key=lambda r:r['total'],default=None)for g in groups.values()]
        v=[r for r in best if r is not None]
        z[m]=dict(n=len(v),medianLog2Total=med(r['total']for r in v),
                  chosenK=dict(sorted(C.Counter(r['k']for r in v).items())))
    summary['oracleGridMinimum'].append(dict(p=p,q=q,modes=z))
summary['coefficientScales']=[]
for p in P:
    t=[x for x in T if x['p']==p];a,b=t[0],t[-1]
    summary['coefficientScales'].append(dict(p=p,pole=a['pole'],kFirst=a['k'],kLast=b['k'],
       rawLog2MSlope=(b['log2M']-a['log2M'])/(b['k']-a['k']),
       rawLog2MLast=b['log2M'],hatLog2MMin=min(x['log2Mhat']for x in t),
       hatLog2MMax=max(x['log2Mhat']for x in t),maxMultLog2=max(x['log2Mult']for x in t),
       deltaLog2Slope=None if a['log2delta']is None else (b['log2delta']-a['log2delta'])/(b['k']-a['k'])))
(HERE/'summary.json').write_text(json.dumps(summary,indent=1,sort_keys=True,allow_nan=False)+'\n')
print('total rows',len(R),'reference cases',len(REF),'map checks',summary['mapChecks'])
print('statuses',summary['storedChecks'])
for m in MODES:
 x=summary['modes'][m];print(m,'actual ok',x['actualOk'],'/',x['n'],'stored ok',x['storedOk'])
print('\nAt q=53, k=48 (log2 estimated relative increment map error, median among completed runs; guards excluded from median):')
for z in summary['cells']:
 if z['q']==53 and z['k']==48:
    print(z['p'],'ideal',round(z['trunc'],2),*[f"{m}: {z['modes'][m]['actualOk']}/48, {round(z['modes'][m]['implemented']['median'],2)}" for m in MODES])
print('\nAll grid points, median log2 implemented/storage/arithmetic at each precision:')
for q,s in summary['precisionByMode'].items():
 print(q,*[f"{m} {tuple(round(s[m][x]['median'],2)if s[m][x]['median']is not None else None for x in ('implemented','storage','arithmetic'))}"for m in MODES])
print('\nStructural scalar operation count ratios versus raw:')
for p,z in summary['operationRatio'].items():print(p,*[(m,round(v['median'],3),round(v['minimum'],3),round(v['maximum'],3))for m,v in z.items()])
print('\nOracle grid minima at q=53 and q=113, median log2 true-flow error:')
for z in summary['oracleGridMinimum']:
 if z['q']in(53,113):print(z['p'],z['q'],*[f"{m}:{round(z['modes'][m]['medianLog2Total'],2)}"for m in MODES])
print('\nCoefficient scales:')
for t in summary['coefficientScales']:print(t)
