#!/usr/bin/env python3
"""Paired horizon errors; no weighting between arithmetic and analytic primitives."""
from trajectory import *
import itertools
from statistics import median
from run_analytic import ATLAS,IDS

K=('model','state','p','div','bits','horizon')
spec={i:s for i,s in enumerate(json.loads((ATLAS/'catalog.json').read_text())) if i in IDS}
R=gzread(HERE/'reference-trajectories.json.gz')
rows=gzread(HERE/'trajectory-cells.json.gz')
refs={(x['model'],x['state']):x for x in R}
assert len(refs)==44==len(R)
# The admissibility floor is evaluated for every common checkpoint so that a
# peak comparison cannot accidentally use only the smaller endpoint floor.
refpeak={}
normfloors=[]
with G.context(precision=256):
    for r in R:
        mx=-math.inf
        for j,c in enumerate(r['checkpoints'],1):
            d=norm(tuple(map(Q,c['y'])))
            ff=lg(G.mpfr(Q(c['floor']))/d)
            assert ff is not None
            normfloors.append(ff);mx=max(mx,ff)
            if j in (8,32,128):refpeak[(r['model'],r['state'],j)]=mx

pairs={}
for r in rows:
    key=tuple(r[x]for x in K);m=r['mode']
    assert m not in pairs.setdefault(key,{})
    pairs[key][m]=r
assert all(set(v)=={'hermite','taylor'}for v in pairs.values())
matched={}
for k,v in pairs.items():
    a,b=v['hermite'],v['taylor']
    if a['status']!='ok'or b['status']!='ok':continue
    f=refpeak[(k[0],k[1],k[-1])]
    assert a['resolved'] and b['resolved']
    assert a['peak']>f+4 and b['peak']>f+4
    assert a['scalar']>0 and b['scalar']>0
    assert bool(a['primitive'])==bool(b['primitive'])
    matched[k]=dict(zip(K,k),H=a['endpoint'],T=b['endpoint'],
        endpoint=b['endpoint']-a['endpoint'],peak=b['peak']-a['peak'],
        Hpeak=a['peak'],Tpeak=b['peak'],
        scalar=a['scalar']/b['scalar'],primitive=(a['primitive']/b['primitive'] if b['primitive']else None),
        domain=spec[k[0]]['domain'],
        minFloorMargin=min(a['endpoint']-a['floor'],b['endpoint']-b['floor'],a['peak']-f,b['peak']-f))
assert len(rows)==6624 and len(pairs)==3312
assert len(matched)==3312 and all(r['status']=='ok'for r in rows)

def describe(xs):
    if not xs:return None
    return dict(n=len(xs),minimum=min(xs),median=median(xs),maximum=max(xs))
def metrics(a):
    if not a:return None
    q={}
    for f in ('endpoint','peak'):
        x=[r[f]for r in a]
        grouped={}
        for r in a:grouped.setdefault(r['model'],[]).append(r[f])
        q[f]=dict(describe(x),wins=sum(v>0 for v in x),ties=sum(v==0 for v in x),
                   gains1bit=sum(v>=1 for v in x),losses1bit=sum(v<=-1 for v in x),
                   medianOfModelMedians=median([median(w)for w in grouped.values()]))
    q['scalar']=describe([r['scalar']for r in a])
    q['primitive']=describe([r['primitive']for r in a if r['primitive']is not None])
    q['rationalOnlyPairs']=sum(r['primitive']is None for r in a)
    q['strictEndpointDominance']=sum(r['endpoint']>0 and r['scalar']<=1 and (r['primitive']or 0)<=1 for r in a)
    return q
def filt(**kw):
    return [r for r in matched.values()if all(r[f]==v for f,v in kw.items())]
# Base grid only when comparing all orders and precisions, to preserve balance.
base=[r for r in matched.values()if r['div'] in (1,2)and r['horizon']in (8,32)]
long=[r for r in matched.values()if r['horizon']==128]
assert len(base)==2816 and len(long)==144
summary=dict(counts=dict(references=len(R),models=len(spec),states=len(refs),rows=len(rows),
    statuses=dict(collections.Counter(r['status']for r in rows)),pairs=len(pairs),resolvedPairs=len(matched),
    basePairs=len(base),finePairs=sum(r['div']==4 for r in matched.values()),longPairs=len(long),
    validCheckpoints=sum(r['valid']for r in R),requestedCheckpoints=sum(r['nMax']for r in R),
    domains=dict(collections.Counter(s['domain']for s in spec.values())),
    rationalOnlyModels=len({r['model']for r in matched.values()if r['primitive']is None})),
    reference=dict(normalizedFloor=describe(normfloors),
       smallestResolutionMargin=min(r['minFloorMargin']for r in matched.values()),
       substepCounts=dict(collections.Counter(r['fineSub']for r in R)),
       incomplete=[{k:r[k]for k in ('model','state','valid','nMax','coarseSub','fineSub','coarseCompleted','fineCompleted','coarseGuard','fineGuard')}for r in R if r['valid']<r['nMax']],
       multirefinements=[dict(model=r['model'],state=r['state'],attempts=r['attempts'])for r in R if len(r['attempts'])>1]),
    base={},long={},fine={},models={},domain={},refinement={},finitePrecision={})
for n in (8,32,128):
 for q in BASE_PREC:
    a=[r for r in (long if n==128 else base) if r['horizon']==n and r['bits']==q]
    if a:summary['long'if n==128 else 'base'][f'{n}H q{q}']=metrics(a)
    for p in BASE_ORDERS:
        b=[r for r in a if r['p']==p]
        if b:summary['long'if n==128 else 'base'][f'{n}H q{q} p{p}']=metrics(b)
        for d in (1,2,4):
            if n!=128:
                x=filt(horizon=n,bits=q,p=p,div=d)
                if x:summary['fine'][f'{n}H q{q} p{p} div{d}']=metrics(x)
for i,s in spec.items():
    summary['models'][s['id']]={f'{n}H q{q}':metrics([r for r in (long if n==128 else base)
          if r['model']==i and r['horizon']==n and r['bits']==q])
          for n in (8,32,128)for q in (53,113,320)
          if any(r['model']==i and r['horizon']==n and r['bits']==q for r in (long if n==128 else base))}
for d in sorted(set(r['domain']for r in base)):
    summary['domain'][d]={f'{n}H q{q}':metrics([r for r in base
      if r['domain']==d and r['horizon']==n and r['bits']==q])for n in (8,32)for q in (53,113,320)}

# Same-step precision comparisons; differences of error magnitudes are not an
# estimate of signed arithmetic errors or coefficient-quantization components.
for n,q,p in itertools.product((8,32,128),(24,53,113),BASE_ORDERS):
    a=[r for r in (long if n==128 else base)
       if r['horizon']==n and r['bits']==q and r['p']==p]
    z=[]
    for r in a:
        k=tuple(320 if x=='bits'else r[x]for x in K)
        if k in matched:z.append((r,matched[k]))
    if z:
        key=f'{n}H q{q} p{p}'
        summary['finitePrecision'][key]=dict(n=len(z),
             hermiteLog2TotalVsHigh=describe([r['H']-h['H']for r,h in z]),
             taylorLog2TotalVsHigh=describe([r['T']-h['T']for r,h in z]),
             highWinActualLoss=sum(h['endpoint']>0 and r['endpoint']<0 for r,h in z),
             highLossActualWin=sum(h['endpoint']<0 and r['endpoint']>0 for r,h in z))

# Global order estimates over exactly same grids, durations, ODE and starting
# states; report distributions, including rounding-limited and nonasymptotic.
for n,q,p,d,m in itertools.product((8,32,128),(53,113,320),BASE_ORDERS,(1,2),('H','T')):
    a=filt(horizon=n,bits=q,p=p,div=d);x=[]
    for r in a:
        k=tuple(2*d if y=='div'else r[y]for y in K)
        if k in matched:
            fine=matched[k];x.append((r[m]-fine[m],r[m+'peak']-fine[m+'peak']))
    if x:
        summary['refinement'][f'{n}H q{q} p{p} div{d}->{2*d} {m}']=dict(
          endpoint=describe([y[0]for y in x]),peak=describe([y[1]for y in x]),
          endpointWithinOne=sum(abs(y[0]-p)<=1 for y in x))

# A separate exact comparison of the finite work grids: no weights between
# scalar arithmetic, analytic primitive calls and state error.
front={}
for r in rows:
    if r['status']=='ok':
        key=(r['model'],r['state'],r['horizon'],r['bits'])
        front.setdefault(key,[]).append(r)
def dominates(a,b):
    x=(a['endpoint'],a['scalar'],a['primitive'])
    y=(b['endpoint'],b['scalar'],b['primitive'])
    return all(xx<=yy for xx,yy in zip(x,y)) and any(xx<yy for xx,yy in zip(x,y))
summary['workPareto']={}
for (n,q) in itertools.product((8,32,128),BASE_PREC):
    groups=[v for (i,s,nn,qq),v in front.items()if (nn,qq)==(n,q)]
    if not groups:continue
    count=collections.Counter()
    for v in groups:
        modes={z['mode']for z in v}
        if modes!={'hermite','taylor'}:continue
        f=[z for z in v if not any(dominates(w,z)for w in v if w is not z)]
        count['groups']+=1
        count['hermiteOnFront']+=any(z['mode']=='hermite'for z in f)
        count['taylorOnFront']+=any(z['mode']=='taylor'for z in f)
        for z in v:
            count[z['mode']+'Total']+=1
            count[z['mode']+'DominatedByOther']+=any(dominates(w,z)for w in v if w['mode']!=z['mode'])
    summary['workPareto'][f'{n}H q{q}']=dict(count)

# Keep concise human-readable receipt and full stratified aggregate.
def fmt(a):
    if a is None:return 'unavailable'
    return (f"{a['endpoint']['median']:.3f} bits ({a['endpoint']['wins']}/{a['endpoint']['n']} wins), "
       f"peak {a['peak']['median']:.3f} ({a['peak']['wins']}/{a['peak']['n']}), "
       f"scalar {a['scalar']['median']:.3f}, primitive {a['primitive']['median'] if a['primitive']else '-'}")
print('COUNTS',json.dumps(summary['counts'],sort_keys=True))
print('REFERENCE',json.dumps(summary['reference'],sort_keys=True))
for key,a in summary['base'].items():print(key,fmt(a))
for key,a in summary['long'].items():print(key,fmt(a))
print('HIGH PRECISION STEP REFINEMENT, endpoint/peak observed order (median; endpoint within one of p)')
for k,a in summary['refinement'].items():
    if 'q320 'in k:print(k,f"{a['endpoint']['median']:.3f}/{a['peak']['median']:.3f}",a['endpointWithinOne'],a['endpoint']['n'])
print('PER MODEL q320')
for k,a in summary['models'].items():
    print(k,'; '.join(f'{x}: {v["endpoint"]["median"]:.3f} ({v["endpoint"]["wins"]}/{v["endpoint"]["n"]})'for x,v in a.items()if 'q320'in x))
print('FINITE PRECISION VS q320')
for k,a in summary['finitePrecision'].items():
    print(k,f'H {a["hermiteLog2TotalVsHigh"]["median"]:.3f}, T {a["taylorLog2TotalVsHigh"]["median"]:.3f},',a['highWinActualLoss'],a['highLossActualWin'],'of',a['n'])
print('FINITE WORK GRID PARETO',json.dumps(summary['workPareto'],sort_keys=True))
print('DONE')
gzwrite(HERE/'summary.json.gz',summary)
