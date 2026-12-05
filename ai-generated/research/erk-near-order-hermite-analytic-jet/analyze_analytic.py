#!/usr/bin/env python3
"""Balanced aggregate summaries for the analytic limit and comparisons."""
from pathlib import Path
import gzip,json,statistics as S,collections as C,math
HERE=Path(__file__).resolve().parent
read=lambda n:json.load(gzip.open(HERE/n,'rt'))
L=read('limit-cells.json.gz');F=read('finite-cells.json.gz');H=read('map-checks.json.gz');refs=read('cases.json.gz')
T=read('taylor-cells.json.gz')
P=sorted({r['p']for r in L});Q=sorted({r['q']for r in L});K=sorted({r['k']for r in F})
assert len(refs)==88 and len(L)==len(P)*len(Q)*88 and len(F)==len(P)*len(Q)*len(K)*88*2
assert len(H)==len(P)*len(K)*88*2 and len(T)==len(L)
med=lambda x:S.median(v for v in x if v is not None)
def stats(rows):
    z=[r for r in rows if r['status']=='ok']
    return dict(n=len(rows),ok=len(z),reasons=dict(C.Counter(r['status']for r in rows)),
        **{f:med(r.get(f)for r in z)if any(r.get(f)is not None for r in z)else None
          for f in ('implemented','total','storage','arithmetic','limitDifference','trunc')})
out=dict(orders=P,precisions=Q,coalescencePowers=K,records=dict(limit=len(L),finite=len(F),intended=len(H),taylor=len(T),workloads=len(refs)),
    reference=dict(coarseFineMaxLog2=max(r['reference']['a_b_log2']for r in refs if r['reference']['a_b_log2']is not None),
                   fineFinerMaxLog2=max(r['reference']['b_c_log2']for r in refs if r['reference']['b_c_log2']is not None),
                   priorIndependentMaxLog2=max(r['independent']['log2']for r in refs if r.get('independent')and r['independent']['log2']is not None),
                   substepCounts=dict(C.Counter(str(r['reference']['substeps'])for r in refs))),
    highMaps=dict(ok=sum(r['idealStatus']=='ok'for r in H),
                  rawSampleEqualityMaxLog2=max(r['rawSampleDifference']for r in H if r.get('rawSampleDifference')is not None)),
    limitStats={str(q):stats([r for r in L if r['q']==q])for q in Q},
    finiteStats={m:stats([r for r in F if r['mode']==m])for m in ('raw','sample')},
    unresolved=dict(limitIdeal=sum(not r['truncResolved']for r in L),
                    limitActual=sum(not r.get('totalResolved',False)for r in L),
                    taylorIdeal=sum(not r['truncResolved']for r in T),
                    taylorActual=sum(not r.get('totalResolved',False)for r in T),
                    finiteCompletedTotal=sum(r['status']=='ok'and (r.get('total')is None or r['total']<=r['ref_floor']+4)for r in F)))
out['perOrder']=[]
for p in P:
    lq=[r for r in L if r['p']==p and r['q']==53]
    h=[r for r in H if r['p']==p and r['mode']=='raw'and r['k']==48]
    idx={(r['model'],r['state'],r['step']):r for r in h}
    sr=[r['ops']/idx[(r['model'],r['state'],r['step'])]['ops']for r in lq]
    tr=[r['trans']/idx[(r['model'],r['state'],r['step'])]['trans']for r in lq if idx[(r['model'],r['state'],r['step'])]['trans']]
    out['perOrder'].append(dict(p=p,idealTrunc=med(r['trunc']for r in lq),
        limitPrecision={str(q):stats([r for r in L if (r['p'],r['q'])==(p,q)])for q in Q},
        highLimitDifference={str(k):med(r.get('limitDifference')for r in H if r['p']==p and r['mode']=='raw'and r['k']==k)for k in K},
        opsRatio=dict(median=med(sr),min=min(sr),max=max(sr)),
        transRatio=dict(median=med(tr),n=len(tr)),
        finestQ53={m:dict(**stats(z:=[r for r in F if (r['p'],r['k'],r['q'],r['mode'])==(p,48,53,m)]),
                 underOnePercentLimit=sum(r['status']=='ok'and r.get('limitDifference')is not None and r['limitDifference']<math.log2(.01)for r in z))
                     for m in ('raw','sample')}))
out['storedReplay']=json.loads((HERE/'stored-replay.json').read_text())
out['polynomialStreamingControl']=json.loads((HERE/'poly-stream-control.json').read_text())
out['taylor']=json.loads((HERE/'taylor-summary.json').read_text())
out['principal']=json.loads((HERE/'principal-profiles.json').read_text())
(HERE/'summary.json').write_text(json.dumps(out,sort_keys=True,indent=1,allow_nan=False)+'\n')
print('counts',out['records'],'refs',out['reference'],'map equality',out['highMaps'],'unresolved',out['unresolved'])
print('limit medians',[(q,round(v['implemented'],2),v['ok'])for q,v in out['limitStats'].items()])
print('finite statuses',[(m,v['ok'],v['n'],v['reasons'])for m,v in out['finiteStats'].items()])
print('\nOrder summaries (log2 errors):')
for r in out['perOrder']:
    print(r['p'],'ideal',round(r['idealTrunc'],2),'finite-to-limit', {k:round(v,2)for k,v in r['highLimitDifference'].items()},
          'scalar cost',round(r['opsRatio']['median'],3),'trans',round(r['transRatio']['median'],3),
          'limit q113 total',round(r['limitPrecision']['113']['total'],2),
          'finest q53',[(m,v['ok'],v['underOnePercentLimit'],round(v['limitDifference'],2)if v['limitDifference']is not None else None)for m,v in r['finestQ53'].items()])
print('\nStored-map replays',out['storedReplay'])
print('\nTaylor q113 paired comparisons:')
for r in out['taylor']['summary']:
    if r['q']==113:print(r['p'],r['hermiteIdealBetter'],'/',r['n'],'ideal log2 ratio',round(r['hermiteOverTaylorIdealLog2Median'],3),
        'total log2 ratio',round(r['hermiteOverTaylorTotalLog2Median'],3),'scalar ops ratio',round(r['scalarCostHermiteOverTaylor'],3),'trans ratio',r['transCostHermiteOverTaylor'])
print('\nPrincipal norm ratios vs Taylor:')
for r in out['principal']:print(r['p'],r['n'],r['relative'],r['conventional'])
