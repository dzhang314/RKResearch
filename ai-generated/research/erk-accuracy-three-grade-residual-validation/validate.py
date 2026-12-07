#!/usr/bin/env python3
"""No-fit transfer of first-three actual coefficient residuals to existing archived errors."""
import argparse,collections as C,hashlib,gzip,itertools,json,math,runpy,sys
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import gmpy2 as G
from flint import arb,fmpq,ctx
R=None;S=None;TM=None
A='erk-accuracy-measures-application-atlas/'
E='erk-accuracy-measures-earth-applications/'
H='erk-accuracy-measures-high-order-trajectory/'
F='erk-accuracy-fixed-rhs-work/'
M='erk-accuracy-memory-electrodiffusion-holdout/'
GEO='erk-accuracy-geometric-continuum-holdout/'
HD='erk-accuracy-high-dimensional-holdout/'
NAMES=('leading','max3','L1_3','L2_3')
FORMATS=(11,24,53)
def configure(repo):
    global R,S,TM
    R=Path(repo).resolve()
    sys.path.insert(0,str(R/'erk-accuracy-scorecard-revalidation'))
    import revalidate as S
    S.configure(R)
    TM={S.normalize_name(k):v for k,v in S.FMT.items() if S.normalize_name(k) not in S.EXACT_ALIAS}
    assert set(TM)==set(S.MS)
    S.source('erk-accuracy-scorecard-revalidation/revalidate.py')
    ctx.prec=320
def exact_table(t):
    return tuple(tuple(map(Q,r))for r in t[0]),tuple(map(Q,t[1]))
def tablev(A,x):
    return [sum(a*v for a,v in zip(r,x))for r in A]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def residual(T):
    A,b=T;c=list(map(sum,A))
    return (sum(b)-1,dot(b,c)-Q(1,2),dot(b,tablev(A,c))-Q(1,6),(dot(b,[x*x for x in c])-Q(1,3))/2)
def round_q(x,q):
    with G.context(precision=q,round=G.RoundToNearest):
        a=G.mpq(x.numerator,x.denominator);z=G.mpq(G.mpfr(a));return Q(int(z.numerator),int(z.denominator))
def round_table(T,q):
    A,b=T;return tuple(tuple(round_q(a,q)for a in row)for row in A),tuple(round_q(a,q)for a in b)
def source_table_check(methods):
    S.source(H+'published-tableaux.json')
    # Source module uses no main writes or numerical ODE evaluations.
    old=runpy.run_path(str(S.source(H+'tables.py')),run_name='exact_table_input')['load']()
    assert set(methods)<=set(old)
    n=0
    for k in sorted(methods):
        T=exact_table(old[k]['tab']);V=TM[k]
        assert T==exact_table(V['intervals'])
        assert old[k]['p']==S.MS[k]['order']
        assert residual(T)==(0,0,0,0)
        for q in FORMATS:
            assert round_table(T,q)==exact_table(V['rounded'][str(q)])
            n+=sum(len(r)for r in T[0])+len(T[1])
    return n
def profile(methods):
    out={};checks=0
    for k in sorted(methods):
        out[k]={}
        for q in FORMATS:
            r=residual(exact_table(TM[k]['rounded'][str(q)]))
            nonzero=[n for n,v in zip((1,2,3,3),r)if v]
            assert nonzero,(k,q)
            grade=min(nonzero);v=max(abs(x)for n,x in zip((1,2,3,3),r)if n==grade)
            assert grade==S.MS[k]['formats'][q]['grade']
            z=S.MS[k]['formats'][q]['Dq']
            assert abs(float(v*2**q)/z-1)<1e-13
            out[k][q]=dict(grade=grade,residual=r,leading=v)
            checks+=1
    return out,checks
def toarb(x):return arb(fmpq(x.numerator,x.denominator))
def endpoint(x):return Q(str(x.fmpq()))
def sqrt_bounds(x):
    a=toarb(x).sqrt()
    return endpoint(a.lower()),endpoint(a.upper())
def score(P,h,N=1):
    assert 0<h and N>=1
    v=[abs(r)*h**n*N for n,r in zip((1,2,3,3),P['residual'])]
    a=P['leading']*h**P['grade']*N
    b=max(v);ls=sum(v);sq=sum(x*x for x in v)
    assert 0<a<=b<=ls
    dom=tuple(sorted(set(n for n,x in zip((1,2,3,3),v)if x==b)))
    return dict(zip(NAMES,((a,a),(b,b),(ls,ls),sqrt_bounds(sq)))),dom
def median_two(P,H):
    a,da=score(P,H);b,db=score(P,H/2)
    return {k:tuple((x+y)/2 for x,y in zip(a[k],b[k]))for k in NAMES},(da,db)
def prediction(a,b):
    out=[];un=[]
    for k in NAMES:
        x,y=a[k],b[k]
        d=1 if x[0]>y[1]else -1 if x[1]<y[0]else 0
        unk=(d==0 and not(x[0]==x[1]==y[0]==y[1]))
        out.append((d,math.log2(float(sum(x)/2))-math.log2(float(sum(y)/2))))
        un.append(int(unk))
    return out,un
def steps():
    out={}
    for z in S.read(A+'catalog.json'):out[z['id']]=Q(z['h'])
    for z in S.read('erk-accuracy-measures-structure-census/earth-manifest.json.gz'):out[z['id']]=Q(z['h'])
    S.source(E+'earth_atlas.py')
    sys.path.insert(0,str(R/E))
    try:
        d=runpy.run_path(str(S.source(E+'spatial_atmosphere.py')),run_name='metadata')['S']
    finally:
        sys.path.pop(0)
    for z in d:out[z['id']]=Q(z['h'])
    return out
def pair_stats(meta,cases,sc,pr):
    allB=C.defaultdict(dict);support=C.Counter();unres=C.defaultdict(C.Counter)
    for key,data in sorted(cases.items()):
        mid,i,j,q=key;z=meta[mid]
        pkeys=C.defaultdict(list)
        for k in sorted(data):pkeys[S.MS[k]['order']].append(k)
        for p,ks in sorted(pkeys.items()):
            for k,l in itertools.combinations(ks,2):
                x,y=S.MS[k],S.MS[l]
                if x['family']==y['family']:continue
                a,b=data[k],data[l];v,w=sc[key,k],sc[key,l]
                if not(S.good(a)and S.good(b)):support['invalid']+=1;continue
                pred,unk=prediction(v,w)
                same=pr[k][q]['grade']==pr[l][q]['grade']
                groups=['all','q='+str(q),'p='+str(p),'source='+z['source']]
                if j not in (0,None):groups.append('budget='+str(j))
                if same:groups+=['same-grade','same-grade/q='+str(q),'same-grade/p='+str(p),'same-grade/source='+z['source']]
                g=S.weight_keys(z,x,y,p)
                support['pairs']+=1;support['sameGradePairs']+=int(same)
                support['targetTies']+=int(a==b);support['positivePairs']+=int(a>0 and b>0)
                for nm in groups:
                    if g not in allB[nm]:allB[nm][g]=S.Bucket(len(NAMES))
                    allB[nm][g].add((a,b),pred)
                    if a!=b:unres[nm].update({n:t for n,t in zip(NAMES,unk)})
    results={}
    for nm,B in sorted(allB.items()):
        T=S.Table(B,NAMES);z=T.metric(T.all);z['unresolvedRankComparisons']=dict(unres[nm])
        if nm in ('all','same-grade'):
            z['wholeGroupRobustness']={k:T.summarize_groups(k)for k in ('family','domain','source')}
        results[nm]=z
    return {'support':dict(support),'comparison':results}
def dominance(d,P,da,q):
    d['cells']+=1
    d['higherThanLeadingAtAnyStep']+=int(any(min(x)>P['grade']for x in da))
    d['higherThanLeadingAtEveryStep']+=int(all(min(x)>P['grade']for x in da))
    d['atLeastGrade'+str(P['grade'])]+=1
    for j,ds in enumerate(da):
        d['step'+str(j)+'_activeGrade'+str(max(ds))]+=1
        d['step'+str(j)+'_gradeTie']+=int(len(ds)>1)
def broad():
    meta,panel,ex=S.broad();H0=steps()
    methods={k for v in panel.values()for k in v}
    count=source_table_check(methods)
    P,ch=profile(methods);sc={};dom=C.defaultdict(C.Counter);cases={}
    for key,data in panel.items():
        mid,i,j,q=key;assert (i,j)==(0,0)
        # No pathogen-specific models occur in these archived benign studies.
        assert not any(s in mid.lower()for s in ('pathogen','seir','epidem','infection','viral'))
        cases[key]={k:v['coefficient']for k,v in data.items()}
        for k in sorted(data):
            a,da=median_two(P[k][q],H0[mid]);sc[key,k]=a
            dominance(dom['all'],P[k][q],da,q)
            dominance(dom['q='+str(q)],P[k][q],da,q)
            dominance(dom['source='+meta[mid]['source']],P[k][q],da,q)
    # Strict ID and declared structure disjointness from previous discovery.
    old={}
    S.add_meta(old,S.read(GEO+'models.json'),'geometric+external')
    S.add_meta(old,S.read(HD+'catalog.json'),'high-dimensional')
    S.add_meta(old,S.read(M+'catalog.json'),'memory-electrodiffusion')
    assert not set(meta)&set(old)
    assert not {x['structure']for x in meta.values()}&{x['structure']for x in old.values()}
    out=pair_stats(meta,cases,sc,P)
    return dict(models=len(meta),sourceCounts=dict(C.Counter(v['source']for v in meta.values())),
                methods=sorted(methods),methodCells=sum(map(len,cases.values())),metadataExclusions=dict(ex),
                exactRNEChecks=count,leadingChecks=ch,declaredModelAndStructureOverlapWithDiscovery=0,
                dominance={k:dict(v)for k,v in dom.items()},**out)
def fixed_work():
    D=S.read(F+'design.json');D0={z['method']:z for z in D['methods']}
    Z=S.read(F+'scores.json');L=S.read(F+'observations.json.gz')
    defs={m['id']:m for m in D['models']}
    methods=set(D0)&set(S.MS)
    excluded=sorted(set(D0)-methods)
    # Ensure these really are identical literal tableaux and all used formats
    # have the same leading defect as the fixed-work construction.
    P,ch=profile(methods)
    for k in sorted(methods):
        p=D0[k];assert p['literalTableauHash']==S.MS[k]['hash'],(k,p['literalTableauHash'],S.MS[k]['hash'])
        assert p['order']==S.MS[k]['order']
        for q in (24,53):
            v=Z[k]['formats'][str(q)]
            a=P[k][q]['leading']*2**q;lo,hi=map(Q,v['leadingConventionalBounds'])
            assert lo<=a<=hi and P[k][q]['grade']==v['leadingGrade'],(k,q,a,lo,hi)
    # Use exact interval endpoint conversion to re-check stored ordinary
    # tableau data; not needed to evaluate any stage of an ODE.
    checks=0
    for k in sorted(methods):
        A,b=TM[k]['intervals']
        for q in (24,53):
            T=TM[k]['rounded'][str(q)]
            for row,stored in zip(A+[b],T[0]+[T[1]]):
                for x,y in zip(row,stored):
                    y=Q(y)
                    if isinstance(x,str):assert round_q(Q(x),q)==y
                    else:assert len(x)==2 and round_q(Q(x[0]),q)==round_q(Q(x[1]),q)==y,(k,q,x,y)
                    checks+=1
    # Model meta stays nested within previous mechanisms, not new counts.
    meta={k:dict(id=k,domain=z['domain'],subtype=k,structure=k,source=z['sourceBlock'])
          for k,z in defs.items()}
    cases={};sc={};invalid=C.Counter();dom=C.Counter();counts=C.Counter()
    for block in L:
        mid=block['id']
        for r in block['rows']:
            k=r['method'];q=r['bits'];i=r['state'];j=r['budget'];key=(mid,i,j,q)
            if k not in methods:counts['outOfCatalogRows']+=1;continue
            if not r.get('telescopingExact') or not S.good(r.get('errors',{}).get('coefficient')):
                invalid[k]+=1;continue
            h=Q(r['storedStep']);N=r['steps']
            assert all(r['status'][m]['completedSteps']==N for m in ('I','C','G','S','F'))
            assert q in (24,53) and N>0 and Q(r['h'])*N==Q(defs[mid]['horizon'])
            d,da=score(P[k][q],h,N)
            c=cases.setdefault(key,{})
            assert k not in c
            c[k]=r['errors']['coefficient'];sc[key,k]=d;counts['methodCells']+=1
            dominance(dom,P[k][q],(da,),q)
    out=pair_stats(meta,cases,sc,P)
    return dict(models=len(meta),methods=sorted(methods),excluded=excluded,counts=dict(counts),
                invalid=dict(invalid),exactRNEEndpointChecks=checks,leadingChecks=ch,
                dominance=dict(dom),**out)
def main():
    p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);p.add_argument('--out',type=Path)
    p.add_argument('--expected',type=Path);p.add_argument('--verbose',action='store_true');a=p.parse_args()
    configure(a.repo)
    B=broad();F0=fixed_work()
    result={'scope':'Existing local median-aggregate holdout and separate fixed-work endpoint coefficient-conversion transfer, zero ODE solves.',
            'inputsSHA256':S.PIN,'broad':B,'fixedWork':F0}
    raw=S.canon(result);gz=gzip.compress(raw,mtime=0)
    receipt=dict(inputSHA256=S.PIN,rawSHA256=hashlib.sha256(raw).hexdigest(),rawBytes=len(raw),gzipBytes=len(gz))
    if a.expected:assert json.loads(a.expected.read_bytes())==receipt;print('EXPECTED PASS')
    if a.out:a.out.write_bytes(gz if a.out.suffix=='.gz'else raw)
    print('RECEIPT '+json.dumps(receipt,sort_keys=True,separators=(',',':')))
    print('RESULT '+raw.decode().strip() if a.verbose else 'SUMMARY '+json.dumps({k:{l:v[l]for l in v if l!='comparison'}|{'comparison':{l:v['comparison'][l]for l in v['comparison']if l.startswith(('all','same-grade','source','q=','budget='))}}for k,v in [('broad',B),('fixedWork',F0)]},sort_keys=True,separators=(',',':')))
    return result
if __name__=='__main__':main()
