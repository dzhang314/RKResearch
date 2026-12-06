"""No-fit arithmetic-only checks on existing independent source panels.

Truncation, initial representation, and coefficient storage errors are not
targets. Formats, stages, repeated flow states and policy choices are never
counted as additional problem mechanisms.
"""
import argparse,json,gzip,math,itertools,hashlib
from pathlib import Path
from collections import defaultdict,Counter
from statistics import mean
from catalog import load_file
from scalar_profile import Q
P=argparse.ArgumentParser();P.add_argument('--repo',type=Path,required=True);args=P.parse_args();R=args.repo
S=load_file('conditioning-scores.json.gz');I={}
def file(d,n):
    p=R/d/n;I[d+'/'+n]=hashlib.sha256(p.read_bytes()).hexdigest();return load_file(p)
BIO={'biology and physiology','ecology and compartment mathematics','ecology'}
SCORES=('rawW1','rawD1max','rawD1sum','canonicalW1','canonicalD1max','canonicalD1sum','sumAbsB','maxA','K0','stages')
def family(k):
    f=S[k]['family'];return {'Verner classical pairs':'Verner','Verner 78':'Verner','Verner 65':'Verner'}.get(f,f)
def named(k):return S[k]['group'] not in ('extrapolation','internal-exact')
def interval(v):return tuple(map(Q,v))
def mids(a):return (a[0]+a[1])/2
def sgn(a,b):return 1 if a[0]>b[1]else (-1 if b[0]>a[1]else 0)
def log_ratio(a,b,fac=1):
    return fac*(math.log2(float(a))-math.log2(float(b)))if a>0 and b>0 else None
def static(k,q):
    z=S[k];out={f:interval(z['raw'][f])for f in ('sumAbsB','maxA','stages')}
    for typ in ('raw','canonical'):
        for f in ('W1','D1max','D1sum'):out[typ+f]=interval(z[typ][f])
    x=Q(z['format'][str(q)]['K0Squared']);out['K0']=(x,x)
    return out

def atlas():
    d='erk-accuracy-measures-application-atlas';C={z['id']:z['broad_domain']for z in file(d,'catalog.json')if z['broad_domain']not in BIO and z['id']==z['duplicate_group']}
    Z=file(d,'aggregates.json.gz');ans={}
    for v in Z['data']:
        z=dict(zip(Z['columns'],v));k=z['method'];m=z['id'];q=z['bits']
        if m in C and k in S:
            assert z['n_successful_local']==4
            ans['increment',q,0,m,k,0]={'value':z['median_arithmetic']}
    return ans,C

def geometric():
    dirs=[('erk-accuracy-geometric-continuum-holdout','observations.json.gz'),
          ('erk-accuracy-external-exact-high-orders','observations.json.gz'),
          ('erk-accuracy-he-huang-qd-exact-reconstruction','qd-observations.json.gz'),
          ('erk-accuracy-feagin-exact-reconstruction','observations.json.gz'),
          ('erk-accuracy-hairer-ono-curtis-exact-reconstruction','observations.json.gz'),
          ('erk-accuracy-baker-exact-reconstruction','observations.json.gz'),
          ('erk11-min17-accuracy-stability','observations.json.gz'),
          ('erk12-current-upper20-accuracy-stability','observations.json.gz')]
    obs={};C={};dups=0
    for d,f in dirs:
        for z in file(d,f):
            m=z['id'];C[m]=m
            for r in z['observations']:
                k=r['method'];i=r['state'];j=r['step']
                if k not in S:continue
                for q in (11,24,53):
                    v=r['format'].get(str(q),None)
                    for typ,key,mask in (('increment','arithmeticNormalized',(1,2)),('oracleIncrement','oracleNormalized',(1,3))):
                        value=None if r['intendedInvalidStages'] or v is None or any(v['bad'][w]for w in mask)else v[key]
                        x=(typ,q,m,k,j,i)
                        v0=(value,z['contexts'][i][str(q)]['rho'])
                        if x in obs:assert obs[x]==v0;dups+=1
                        obs[x]=v0
    V=defaultdict(dict)
    for (typ,q,m,k,j,i),v in obs.items():V[typ,q,m,k,j][i]=v
    ans={}
    for (typ,q,m,k,j),v in V.items():
        assert set(v)==set(range(6))
        a=[v[i][0]for i in range(6)];r=mean(v[i][1]for i in range(6))
        K=S[k]['format'][str(q)]
        e=math.sqrt((float(Q(K['outputEnergySquared']))+r*float(Q(K['stageEnergySquared']))+float(Q(K['storeEnergySquared'])))/6)
        ans[typ,q,0,m,k,j]={'value':math.sqrt(mean(x*x for x in a))if all(x is not None for x in a)else None,'contextEnergy':e}
    return ans,C,dups

def native():
    d='erk-accuracy-ieee-hardware-roundoff'
    models=file(d,'models.json');C={z['id']:z['broad_domain']for z in models if z['broad_domain']not in BIO}
    methods=file(d,'methods.json')
    names={'Classical RK4':'RK4','Three-eighths RK4':'3/8','Explicit midpoint':'Midpoint2','Heun RK2':'Heun2'}
    # Native coefficients exactly match the intended rational catalog.
    from catalog import catalog
    T,_=catalog(R)
    for k,z in methods.items():
        name=names.get(k,k);A,b=T[name]['table'];assert T[name]['kind']=='rational'
        assert A==tuple(tuple(map(Q,r[:i]))for i,r in enumerate(z['A'])) and b==tuple(map(Q,z['b']))
    ans={}
    for bits,q in ((32,24),(64,53)):
        for r in file(d,'compact'+str(bits)+'-cells.json.gz')['cells']:
            k=names.get(r['method'],r['method']);m=r['model'];j=r['step']
            if m not in C:continue
            for p in (0,1,2,3):
                z=r['policies'][p]
                for c,typ in enumerate(('increment','storedState')):
                    v=z['channels'][c]
                    if v['unresolved']:continue
                    # Conditional finite-step binade expectation; not intrinsic.
                    a={'value':v['rms'],'contextEnergy':z['predictedRMS'][1][c]}
                    if c==0:a['implementationK0']=z['staticRMS']
                    ans[typ,q,p,m,k,j]=a
    return ans,C

def avg(L):
    return mean(L)if L else None
def aggregate(rows):
    # Tuple keys: domain, model, family pair, formula pair, step.
    # Every nested group has equal weight. Keep planned/nonzero coverage
    # separate from predictive skill on positive, resolved matched records.
    if not rows:return None
    V=rows
    for n in (4,3,2,1,0):
        G=defaultdict(list)
        for r in V:G[r[:n]].append(r[-5:])
        V=[(*k,*[avg([a[j]for a in z if a[j] is not None])for j in range(5)])for k,z in G.items()]
    base,err,rank,valid,positive=V[0]
    return {'skill':1-err/base if base and err is not None else None,'rank':rank,'validCoverage':valid,'finiteLogCoverage':positive}

def panel(obs,C,typ,q,policy,p,mode='all',diagnostics=False):
    V={(m,k,j):r for (t,b,l,m,k,j),r in obs.items()if(t,b,l)==(typ,q,policy)and S[k]['order']==p and(mode=='all'or named(k))}
    methods=sorted({k for m,k,j in V})
    ps=defaultdict(list)
    for a,b in itertools.combinations(methods,2):
        f=tuple(sorted((family(a),family(b))))
        if f[0]!=f[1]and S[a]['literalTableauHash']!=S[b]['literalTableauHash']:ps[f].append((a,b))
    if not ps:return None
    cell=defaultdict(set)
    for m,k,j in V:cell[m,k].add(j)
    ns=set(SCORES)
    if any('contextEnergy'in v for v in V.values()):ns.add('contextEnergy')
    if any('implementationK0'in v for v in V.values()):ns.add('implementationK0')
    rows={k:[]for k in sorted(ns)}
    stat={k:static(k,q)for k in methods}
    for fp,pairs in ps.items():
        for a,b in pairs:
            pred={k:(log_ratio(mids(stat[a][k]),mids(stat[b][k]),.5 if k=='K0'else 1),sgn(stat[a][k],stat[b][k]))for k in SCORES}
            for m,d in C.items():
                # Include missing counterpart cells as planned but invalid.
                steps=sorted(cell[m,a]|cell[m,b])
                for j in steps:
                    a0,b0=V.get((m,a,j),{}),V.get((m,b,j),{})
                    u,v=a0.get('value'),b0.get('value')
                    valid=u is not None and v is not None and math.isfinite(u)and math.isfinite(v)
                    y=log_ratio(u,v)if valid else None
                    yt=(u>v)-(u<v)if valid else 0
                    for k in sorted(ns):
                        if k in pred:x,xt=pred[k]
                        else:
                            w,z=a0.get(k),b0.get(k)
                            x=log_ratio(w,z)if w is not None and z is not None else None
                            xt=(w>z)-(w<z)if w is not None and z is not None else None
                        finite=y is not None and x is not None
                        row=(d,m,fp,(a,b),j,y*y if finite else None,(y-x)**2 if finite else None,
                             (1+yt*xt)*.5 if valid and yt and xt is not None and(y is None or abs(y)>1e-12)else None,
                             float(valid),float(finite))
                        rows[k].append(row)
    summary={k:aggregate(v)for k,v in rows.items()}
    if diagnostics:
        fs=sorted(set(map(family,methods)));ds=sorted(set(C.values()))
        def range_for(k,axis,ex):
            out=[]
            for l in ex:
                r=aggregate([z for z in rows[k]if(l not in z[axis] if axis==2 else z[axis]!=l)])
                if r:out.append(r)
            return {m:[min(v),max(v)]if(v:=[z[m]for z in out if z[m]is not None])else None for m in ('skill','rank')}
        for k,s in summary.items():
            s['leaveFamilyOut']=range_for(k,2,fs)if len(fs)>2 else None
            s['leaveDomainOut']=range_for(k,0,ds)if len(ds)>1 else None
    return {'methods':len(methods),'pedigrees':len(set(map(family,methods))),'formulaPairs':sum(map(len,ps.values())),
            'pedigreePairs':len(ps),'models':len(C),'domains':len(set(C.values())),'plannedCellComparisons':len(next(iter(rows.values()))),
            'scores':summary}

def run(obs,C):
    ans={}
    for typ,q,pol in sorted({(t,q,l)for t,q,l,m,k,j in obs}):
        for p in sorted({S[k]['order']for t,r,l,m,k,j in obs if(t,r,l)==(typ,q,pol)}):
            for mode in ('all','named'):
                # Leave-family/domain diagnostics on exact intended-catalog
                # q53, ordinary separate policy; no fitted parameters.
                z=panel(obs,C,typ,q,pol,p,mode,diagnostics=(q==53 and pol==0 and mode=='all'))
                if z:
                    key='/'.join(map(str,(typ,q,pol,p,mode)));ans[key]=z
    return ans
if __name__=='__main__':
    A,C=atlas();B,D,dups=geometric();N,E=native()
    out={'atlas':run(A,C),'geometric':run(B,D),'nativeIEEE':run(N,E),
         'modelIDs':{'atlas':sorted(C),'geometric':sorted(D),'nativeIEEE':sorted(E)},
         'repeatedGeometryCellsCollapsed':dups,'inputHashes':I,
         'scope':'Arithmetic after coefficient/input storage only. No-fit same-order distinct-family log ratios, baseline equal error, nested domain/model/family/formula/step weights. Source panels separate; no new ODE census. Canonical scores apply to equivalent exact tableau series, not actual operation tape.'}
    with gzip.GzipFile('comparison.json.gz','wb',mtime=0)as f:f.write((json.dumps(out,sort_keys=True,indent=1,allow_nan=False)+'\n').encode())
    for panel in ('atlas','geometric','nativeIEEE'):
        for key,z in out[panel].items():
            t,q,p,order,mode=key.split('/')
            if q=='53' and p=='0'and mode=='all':
                print(panel,key,z['methods'],z['models'],{k:[round(v['skill'],3)if v['skill']is not None else None,round(v['rank'],3)if v['rank']is not None else None]for k,v in z['scores'].items()},flush=True)
