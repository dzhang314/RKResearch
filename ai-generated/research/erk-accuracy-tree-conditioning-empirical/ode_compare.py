"""Reuse the exact prior comparison design for coefficient storage and arithmetic."""
import argparse,json,gzip,math,sys,os,itertools,hashlib,importlib.util
from collections import defaultdict
from pathlib import Path
from scalar_profile import Q
P=argparse.ArgumentParser();P.add_argument('--repo',type=Path,required=True);P.add_argument('--conditioning-source',type=Path,required=True)
a=P.parse_args();R=a.repo.resolve();S=a.conditioning_source.resolve()
# Import the already audited paired comparison functions without rerunning
# its original main or copying its observation archives.
cwd=Path.cwd();argv=sys.argv[:];sys.argv=[str(S/'compare.py'),'--repo',str(R)]
sys.path.insert(0,str(S));os.chdir(S)
try:
    spec=importlib.util.spec_from_file_location('prior_conditioning_comparison',S/'compare.py')
    W=importlib.util.module_from_spec(spec);spec.loader.exec_module(W)
finally:os.chdir(cwd);sys.argv=argv
C=json.load(gzip.open('cq-scores.json.gz','rt'));BASE=W.static
# Numerical summary weights only; use compensated float sums for repeated
# data aggregation, while every coefficient and rank interval stays exact.
def _mean(v):
    z=list(v);return math.fsum(z)/len(z)
W.mean=_mean
assert set(C)==set(W.S)
CQS=('rawCp','canonicalCp','rawSpineCp','canonicalSpineCp','rawCp1','rawC3')
BASELINES=('rawW1','rawD1max','sumAbsB','K0')
ACTUAL=('realizedAllGradeMax','realizedGrade1')
def static(k,q):
    z=C[k];r=z['raw'];v=z['canonical'];fmt=z['rounding'][str(q)]
    out=BASE(k,q)
    for key,value in [('rawCp',r['fullCp']),('canonicalCp',v['fullCp']),
                      ('rawSpineCp',r['spineCp']),('canonicalSpineCp',v['spineCp']),
                      ('rawCp1',r['fullCp1']),('rawC3',r['fullC3']),
                      ('realizedAllGradeMax',fmt['maxRelativeLeakageThroughP']),
                      ('realizedGrade1',fmt['relativeLeakageGrade1'])]:
        out[key]=tuple(map(Q,value))
    return out
W.static=static

def coefficient_atlas(C0):
    z=W.file('erk-accuracy-measures-application-atlas','aggregates.json.gz');X={}
    for v in z['data']:
        w=dict(zip(z['columns'],v));k=w['method'];m=w['id'];q=w['bits']
        if k in C and m in C0:X['coefficient',q,0,m,k,0]={'value':w['median_coeff']}
    return X

def coefficient_geo(C0):
    dirs=[('erk-accuracy-geometric-continuum-holdout','observations.json.gz','predictions.json.gz'),
          ('erk-accuracy-external-exact-high-orders','observations.json.gz','predictions.json.gz'),
          ('erk-accuracy-he-huang-qd-exact-reconstruction','qd-observations.json.gz','qd-predictions.json.gz'),
          ('erk-accuracy-feagin-exact-reconstruction','observations.json.gz','predictions.json.gz'),
          ('erk-accuracy-hairer-ono-curtis-exact-reconstruction','observations.json.gz','predictions.json.gz'),
          ('erk-accuracy-baker-exact-reconstruction','observations.json.gz','predictions.json.gz'),
          ('erk11-min17-accuracy-stability','observations.json.gz','predictions.json.gz'),
          ('erk12-current-upper20-accuracy-stability','observations.json.gz','predictions.json.gz')]
    V={};X={}
    for d,o,p in dirs:
        for z in W.file(d,p):
            m=z['id']
            for i,r in enumerate(z['states']):
                for k,v in r['predictions'].items():
                    if k not in C:continue
                    for j,u in enumerate(v):
                        for q in (11,24,53):
                            key=(m,k,i,j,q);value=u.get('signedLeak3/'+str(q))
                            if key in V:assert V[key]==value
                            V[key]=value
        for z in W.file(d,o):
            m=z['id'];assert m in C0
            for r in z['observations']:
                k=r['method'];i=r['state'];j=r['step']
                if k not in C:continue
                for q in (11,24,53):
                    f=r['format'].get(str(q))
                    value=None if r['intendedInvalidStages']or f is None or f['bad'][0]else f['coefficient']
                    X['coefficient',q,0,m,k,(i,j)]={'value':value,'contextEnergy':V[m,k,i,j,q]}
    return X

def coefficient_native(C0):
    d='erk-accuracy-ieee-hardware-roundoff'
    A={'Classical RK4':'RK4','Three-eighths RK4':'3/8','Explicit midpoint':'Midpoint2','Heun RK2':'Heun2'}
    X={}
    for bits,q in ((32,24),(64,53)):
        for r in W.file(d,'compact'+str(bits)+'-cells.json.gz')['cells']:
            k=A.get(r['method'],r['method']);m=r['model']
            if m not in C0 or k not in C:continue
            c=r['coefficient'][0]
            X['coefficient',q,0,m,k,r['step']]={'value':c['rms']if not c['unresolved']else None}
    return X

def leading_sign(a,b,q):
    A,B=(C[k]['rounding'][str(q)]for k in (a,b))
    x,y=A['firstPossibleGrade'],B['firstPossibleGrade']
    if x!=A['firstDefiniteGrade']or y!=B['firstDefiniteGrade']:return None
    if x==y:
        if x is None:return 0
        return W.sgn(tuple(map(Q,A['leadingConventionalMax'])),tuple(map(Q,B['leadingConventionalMax'])))
    if x is None:return -1
    if y is None:return 1
    return (y>x)-(y<x)
def leading_rank(obs,C0,typ,q,policy,p,mode):
    V={(m,k,j):r for (t,b,l,m,k,j),r in obs.items()if(t,b,l)==(typ,q,policy)and C[k]['order']==p and(mode=='all'or W.named(k))}
    methods=sorted({k for m,k,j in V});rows=[]
    cell=defaultdict(set)
    for m,k,j in V:cell[m,k].add(j)
    for a,b in itertools.combinations(methods,2):
        f=tuple(sorted((W.family(a),W.family(b))))
        if f[0]==f[1]or C[a]['literalTableauHash']==C[b]['literalTableauHash']:continue
        s=leading_sign(a,b,q)
        for m,d in C0.items():
            for j in sorted(cell[m,a]|cell[m,b]):
                u,v=V.get((m,a,j),{}).get('value'),V.get((m,b,j),{}).get('value')
                valid=u is not None and v is not None and math.isfinite(u)and math.isfinite(v)
                y=(u>v)-(u<v)if valid else 0
                if valid and u>0 and v>0 and abs(math.log2(u)-math.log2(v))<=1e-12:y=0
                rank=(1+y*s)/2 if y and s is not None else None
                rows.append((d,m,f,(a,b),j,None,None,rank,float(valid),0.))
    return W.aggregate(rows)

def run(obs,C0,tag,coeff=False):
    ans={};W.SCORES=CQS+BASELINES+(ACTUAL if coeff else())
    for typ,q,pol in sorted({(t,q,l)for t,q,l,m,k,j in obs}):
        # The earlier study already tests every native operation policy.
        # Here focus on separate/fused-sum increment arithmetic and one
        # separate stored-state check, not more independent samples.
        if not coeff and (pol>1 or(typ=='storedState'and pol!=0)):continue
        for p in sorted({C[k]['order']for t,r,l,m,k,j in obs if(t,r,l)==(typ,q,pol)}):
            for mode in ('all','named'):
                z=W.panel(obs,C0,typ,q,pol,p,mode,diagnostics=(q==53 and pol==0 and mode=='all'and p in (5,6,10,11,12)))
                if not z:continue
                if coeff:
                    if 'contextEnergy'in z['scores']:z['scores']['signedLeak3']=z['scores'].pop('contextEnergy')
                    z['scores']['leadingGradeMagnitude']=leading_rank(obs,C0,typ,q,pol,p,mode)
                ans['/'.join(map(str,(typ,q,pol,p,mode)))]=z
        print(tag,typ,q,pol,'complete',flush=True)
    return ans
if __name__=='__main__':
    A,D=W.atlas();B,E,_=W.geometric();N,F=W.native()
    out={'arithmetic':{'atlas':run(A,D,'atlas arithmetic'),'geometric':run(B,E,'geometric arithmetic'),'nativeIEEE':run(N,F,'native arithmetic')},
         'coefficient':{'atlas':run(coefficient_atlas(D),D,'atlas coefficient',True),
                        'geometric':run(coefficient_geo(E),E,'geometric coefficient',True),
                        'nativeIEEE':run(coefficient_native(F),F,'native coefficient',True)}}
    W.I['erk-accuracy-canonical-conditioning-empirical/compare.py']=hashlib.sha256((S/'compare.py').read_bytes()).hexdigest()
    out.update(inputHashes=W.I,scope='Separate arithmetic and coefficient storage channels. No fit; same-order distinct-family nested comparisons. Intrinsic Cq and spinal lower estimates distinguished from realized format leakage and contextual signed tree contraction. No new numerical ODE solves or counts.')
    with gzip.GzipFile('ode-comparison.json.gz','wb',mtime=0)as f:f.write(json.dumps(out,sort_keys=True,separators=(',',':'),allow_nan=False).encode())
    for typ,Y in out.items():
        if typ not in ('arithmetic','coefficient'):continue
        for pan,Z in Y.items():
            for key,z in Z.items():
                t,q,l,p,mode=key.split('/')
                if q=='53'and l=='0'and mode=='all'and t in ('increment','coefficient'):
                    print(typ,pan,key,{m:[round(v['skill'],4)if v['skill']is not None else None,round(v['rank'],4)if v['rank']is not None else None]for m,v in z['scores'].items()})
