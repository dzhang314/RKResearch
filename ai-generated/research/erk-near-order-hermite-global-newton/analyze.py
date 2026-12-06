#!/usr/bin/env python3
"""Exact-equivalent implementation comparison, separate arithmetic and true-flow errors."""
from fast_benchmark import *
from statistics import median
C=gzread(HERE/'newton-cells.json.gz')
assert len(C)==26
R=[dict(r,id=c['id'],sqrt=c['sqrt'],affine=c['affineControl'],domain=c['domain'])for c in C for r in c['rows']]
assert len(R)==2496
kinds=('old','tensor','fast')
assert all(r[k+'Guard']is None and r[k+'Resolved']for k in kinds for r in R)
assert all(x['equal']for c in C for key in ('tensorScaleChecks','fastScaleChecks')for x in c[key])
def desc(x):return dict(n=len(x),minimum=min(x),median=median(x),maximum=max(x))
def gains(x,a,b,field):
    z=[r[a+field]-r[b+field]for r in x];return dict(desc(z),wins=sum(v>0 for v in z),ties=sum(v==0 for v in z))
def stats(x):
    d={}
    for a,b in (('old','tensor'),('old','fast'),('tensor','fast')):
        d[a+'->'+b]=dict(arithmetic=gains(x,a,b,'Arithmetic'),total=gains(x,a,b,'Total'),
          scalarRatio=desc([r[b+'Work'][0]/r[a+'Work'][0]for r in x]),
          primitiveRatio=desc([r[b+'Work'][1]/r[a+'Work'][1]for r in x if r[a+'Work'][1]])if any(r[a+'Work'][1]for r in x)else None)
    return d
D=dict(counts=dict(models=26,sqrtModels=sum(c['sqrt']for c in C),nonSqrtModels=sum(not c['sqrt']for c in C),
    domains=dict(collections.Counter(c['domain']for c in C)),rows=len(R),intendedMapPairs=sum(len(c['tensorHigh'])for c in C),
    tensorScaleEqual=sum(x['equal']for c in C for x in c['tensorScaleChecks']),
    fastScaleEqual=sum(x['equal']for c in C for x in c['fastScaleChecks']),
    tensorFastDiagnosticsEqual=sum(r['tensorArithmetic']==r['fastArithmetic']and r['tensorTotal']==r['fastTotal']for r in R)),
    maxHighMapLog2={k:max(x['log2Difference']for c in C for x in c[k+'High']if x['log2Difference']is not None)for k in ('tensor','fast')},
    coefficientCaps={},cells={},pooled={},byDomain={})
for p in ORDERS:
    for q in (p//2,p-1):
        z=global_table(p,q);D['coefficientCaps'][f'p{p} q{q}']=dict(old=str(z['capOld']),globalNewton=str(z['capNew']),ratio=float(z['capOld']/z['capNew']))
        for b in PREC:
            for div in DIVS:
                x=[r for r in R if (r['p'],r['q'],r['bits'],r['div'])==(p,q,b,div)]
                assert len(x)==52
                D['cells'][f'p{p} q{q} bits{b} div{div}']=stats(x)
for b in PREC:
    for div in DIVS:
        for k in ('balanced','noTail'):
            x=[r for r in R if r['bits']==b and r['div']==div and r['q']==(r['p']//2 if k=='balanced'else r['p']-1)]
            D['pooled'][f'{k} bits{b} div{div}']=stats(x)
for dom in sorted(set(r['domain']for r in R)):
    x=[r for r in R if r['domain']==dom and r['bits']==53 and r['q']==r['p']//2]
    D['byDomain'][dom]=stats(x)
print('COUNTS',D['counts'])
print('High equivalent maps',D['maxHighMapLog2'])
for key,v in D['cells'].items():
    w=v['old->fast'];t=v['old->tensor']
    print(key,'arithmetic gain',f"{w['arithmetic']['median']:+.4f}",w['arithmetic']['wins'],'/',w['arithmetic']['n'],'total gain',f"{w['total']['median']:+.4f}",
          'scalar tensor/old',f"{t['scalarRatio']['median']:.3f}",'fast/old',f"{w['scalarRatio']['median']:.3f}")
for key,v in D['pooled'].items():
    x=v['old->fast'];print(key,'arith median',x['arithmetic']['median'],'wins',x['arithmetic']['wins'],'ties',x['arithmetic']['ties'],'of',x['arithmetic']['n'])
gzwrite(HERE/'summary.json.gz',D)
