#!/usr/bin/env python3
"""Collect elementary differentials on existing IVP initial states.
No new RK tableau or trajectory solves: actual local errors come from sealed caches."""
from pathlib import Path
import os,sys,json,gzip,math,hashlib,argparse
from concurrent.futures import ProcessPoolExecutor
from collections import defaultdict,Counter
import numpy as np
import gmpy2 as G
B=Path(__file__).resolve().parent;W=Path(os.environ.get('RK_WORKSPACE',str(B.parents[1]))).resolve()
BR=Path(os.environ.get('RK_BENCHMARK',str(W/'rk-accuracy-benchmark-lane'))).resolve()
AT=Path(os.environ.get('RK_ATLAS',str(BR/'structure_atlas'))).resolve()
TH=Path(os.environ.get('RK_THEORY',str(W/'rk-accuracy-theory-lane'))).resolve()
CV=Path(os.environ.get('RK_COVERAGE',str(TH/'coverage'))).resolve()
F=Path(os.environ.get('RK_FACTOR',str(B.parent))).resolve()
GAP=Path(os.environ.get('RK_GAPS',str(BR/'gaps'))).resolve()
SPAT=Path(os.environ.get('RK_SPATIAL',str(F/'spatial-runs'))).resolve()
ERTH=Path(os.environ.get('RK_EARTH',str(F/'earth-runs'))).resolve()
NEW=Path(os.environ.get('RK_NEW',str(F/'signed-new-holdout'))).resolve()
CEN=Path(os.environ.get('RK_CENSUS',str(BR/'census'))).resolve()
AC=Path(os.environ.get('RK_ANALYTIC',str(BR/'analytic_census'))).resolve()
INC=Path(os.environ.get('RK_CENSUS_INCREMENT',str(GAP/'census-increment.json'))).resolve()
sys.path[:0]=list(map(str,(BR,AT,CV,TH/'finite-step',F)))
from tables import load
from hierarchy import trees,fac,sym,weights
import jet,multijet
from earth_atlas import S as EARTH
from spatial_atmosphere import S as SPATIAL
def loadg(p):return json.loads(gzip.decompress(p.read_bytes()))
def read(p):return loadg(p)if p.suffix=='.gz' else json.loads(p.read_text())
def logtime(x):
    if not isinstance(x,jet.J):return G.log(x)
    a=x.a;p=len(a)-1
    if not p:return jet.J([G.log(a[0])])
    d=jet.J([(k+1)*a[k+1]for k in range(p)]);q=(d/jet.J(a[:-1])).a
    return jet.J([G.log(a[0])]+[q[k-1]/k for k in range(1,p+1)])
def logmixed(x):
    if not isinstance(x,multijet.Jet):return math.log(x)
    a=x.a[0];return x.compose([math.log(a)]+[(-1)**(k-1)/(k*a**k)for k in range(1,x.n+1)])
jet.fun['log']=logtime;multijet.FUNC['log']=logmixed
INV=load()
ORDERS=(5,6,7,8)
METHODS={p:[m for m,d in INV.items()if d['p']==p]for p in ORDERS}
TR={p:trees(p+1) for p in ORDERS}
RR={}
for p in ORDERS:
    rr=[]
    for m in METHODS[p]:
        wt=weights(INV[m]['tab'])
        rr.append([fac(t)*wt(t)-1 for t in TR[p]])
    RR[p]=rr
def catalogue():
    prior={z['id']:z for z in read(AT/'catalog.json') if z['id']not in ('goodwin-wage-employment','ramanless-lossy-dimer')}
    old=read(CEN/'census-results.json.gz')['rows']+list(read(INC)['additional'].values())
    sig={z['id']:'support:'+z['signature']for z in old if 'signature'in z}
    for group,rows in read(AC/'analytic-census.json.gz')['attempts'].items():
        r=rows[-1]
        if r[2]=='accepted':sig[r[1]]='analytic:'+r[3]
    for z in read(NEW/'structural-audit.json')['rows']:
        if 'signature'in z:sig[z['id']]=('analytic:'if z['kind']=='analytic'else 'support:')+z['signature']
    def code(s):return sig.get(s['id'],'lineage:'+s['duplicate_group'])
    groups={s['duplicate_group']for s in prior.values()};seen={code(s)for s in prior.values()}
    models=[];excluded=[]
    # Old application atlas is exclusively the training source. Preserve true
    # external checks by dropping explicit alias and exact support collisions.
    for source,cat,cache in [('earth',EARTH,ERTH/'cache'),('spatial',SPATIAL,SPAT/'cache'),
                             ('gap',read(GAP/'catalog.json'),GAP/'cache'),
                             ('new-principal-only',read(NEW/'catalog.json'),None)]:
        for sp in cat:
            code0=code(sp)
            if code0 in seen or sp['duplicate_group']in groups:
                excluded.append({'source':source,'id':sp['id'],'reason':'earlier structural-lineage or exact support collision','key':code0});continue
            seen.add(code0);groups.add(sp['duplicate_group']);z=dict(sp,study=source,structural_key=code0)
            if cache is not None:
                p=cache/(sp['id']+'.json.gz');assert p.is_file(),p
                a,b,h,f=loadg(p);assert not f
                r=[x for x in a if x[2]==0 and x[4]==53]
                assert len(r)==2*len(INV)
                z['actual']={str(div):{x[1]:[x[5],bool(x[-1])] for x in r if x[3]==div}for div in (1,2)}
            else:z['actual']=None
            models.append(z)
    # Exact local comparison does not include pathogen modelling, targets or
    # disease-control models; the source inventory is benign scientific IVPs.
    return list(prior.values()),models,excluded
def grade(f,t,y,n):
    with G.context(precision=192):
        z=[[G.mpfr(x)]for x in y];tt=G.mpfr(t)
        for k in range(n):
            tj=jet.J([tt]+([1]+[0]*(k-1)if k else []));q=f(tj,[jet.J(a)for a in z])
            for i,p in enumerate(q):z[i].append((p.a[k]if isinstance(p,jet.J)else p if k==0 else 0)/(k+1))
        return np.array(z,float).T
def run(sp):
    f=jet.compile_model(sp);ff,clock=multijet.compile_case(sp)
    with G.context(precision=192):
        y=[jet.num(x)for x in sp['x0']];t=G.mpfr(0);yy=np.array(y+([t]if clock else []),float)
        co=grade(f,t,y,9);D=multijet.derivatives(ff,yy);d=len(y);out={}
        for p in ORDERS:
            L=np.stack([D(t0)[:d]/(fac(t0)*sym(t0))for t0 in TR[p]],axis=1)
            compare=float(np.linalg.norm(L.sum(axis=1)-co[p+1])/(np.linalg.norm(L,axis=0).sum()+np.linalg.norm(co[p+1])+1e-300))
            assert compare<3e-10,(sp['id'],p,compare)
            a=np.array([[float(x)for x in row]for row in RR[p]])
            pr=np.linalg.norm(L@a.T,axis=0)/math.sqrt(d)
            cond=pr/np.maximum(np.linalg.norm(L,axis=0)@abs(a.T)/math.sqrt(d),1e-300)
            out[str(p)]=dict(relativeMap=L.tolist(),derivativeTaylorCheck=compare,principal=pr.tolist(),cancellationRatio=cond.tolist())
    return sp['id'],out
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--workers',type=int,default=3);p.add_argument('--output',type=Path,default=B/'holdout-jets.json.gz');a=p.parse_args()
    multijet.sanity();prior,cat,ex=catalogue();print('training forms',len(prior),'holdout',Counter(z['study']for z in cat),'excluded',ex,flush=True)
    out={}
    with ProcessPoolExecutor(max_workers=a.workers)as pool:
        for n,z in pool.map(run,cat):
            out[n]=z
            print(n,max(x['derivativeTaylorCheck']for x in z.values()),flush=True)
    res=dict(methods=METHODS,trees={p:[repr(t)for t in TR[p]]for p in ORDERS},relative={p:[[str(z)for z in row]for row in RR[p]]for p in ORDERS},
             training=prior,holdout=cat,excluded=ex,jets=out)
    with gzip.GzipFile(a.output,'wb',mtime=0)as h:h.write(json.dumps(res,separators=(',',':'),allow_nan=False).encode())
    print('Complete',len(cat),'holdouts, maximum tree differential check',max(z['derivativeTaylorCheck']for v in out.values()for z in v.values()),flush=True)
