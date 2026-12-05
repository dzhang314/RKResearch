#!/usr/bin/env python3
"""Low-degree elementary differentials and prior coefficient/RNE point magnitudes.
Reuses existing initial states and previously computed numerical RK errors."""
from pathlib import Path
import os,sys,json,gzip,math
from concurrent.futures import ProcessPoolExecutor
import argparse,numpy as np,gmpy2 as G
HERE=Path(__file__).resolve().parent
PREV=Path(os.environ.get('RK_PREV_TRANSFER',str(HERE.parent/'higher-signed-transfer'))).resolve()
sys.path.insert(0,str(PREV))
from collect import INV,METHODS,ORDERS,jet,multijet,grade,read,GAP,SPAT,ERTH,trees,fac,sym
Q=G.mpq
def run(sp):
    n=sp['id'];src={'earth':ERTH,'spatial':SPAT,'gap':GAP}[sp['study']]
    a,b,h,f=read(src/'cache'/(n+'.json.gz'));assert not f
    rr=[v for v in a if v[2]==0 and v[4]in (11,24,53)]
    assert len(rr)==26*3*2
    actual={str(q):{str(m):{x[1]:x[5:]for x in rr if x[3]==m and x[4]==q}for m in (1,2)}for q in (11,24,53)}
    f0=jet.compile_model(sp);ff,clock=multijet.compile_case(sp)
    with G.context(precision=192):
        y=[jet.num(z)for z in sp['x0']];t=G.mpfr(0);xy=np.array(y+([t]if clock else []),float)
        co=grade(f0,t,y,5);D=multijet.derivatives(ff,xy);d=len(y)
        L={};err={}
        for k in range(1,6):
            ts=trees(k);a=np.stack([D(t0)[:d]for t0 in ts],axis=1)
            w=a/np.array([fac(t0)*sym(t0)for t0 in ts])[None,:]
            z=float(np.linalg.norm(w.sum(axis=1)-co[k])/(np.linalg.norm(w,axis=0).sum()+np.linalg.norm(co[k])+1e-300))
            assert z<3e-10,(n,k,z)
            L[str(k)]=a.tolist();err[str(k)]=z
        fscale=float(np.linalg.norm(np.array(L['1']))/math.sqrt(d));assert fscale>0
    return n,dict(actualColumns=['trunc','coefficient','initial','arithmetic','total','referenceFloor'],actual=actual,conventionalMaps=L,checks=err,fscale=fscale)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--workers',type=int,default=3);p.add_argument('--output',type=Path,default=HERE/'low-grade.json.gz');a=p.parse_args()
    z=read(PREV/'holdout-jets.json.gz');models=[s for s in z['holdout']if s['actual']is not None];assert len(models)==45
    out={}
    with ProcessPoolExecutor(max_workers=a.workers)as p:
        for n,x in p.map(run,models):out[n]=x;print(n,max(x['checks'].values()),flush=True)
    with gzip.GzipFile(a.output,'wb',mtime=0)as f:f.write(json.dumps({'treeOrder':{k:list(map(repr,trees(k)))for k in range(1,6)},'models':models,'data':out},separators=(',',':'),allow_nan=False).encode())
    print(len(out),'cached initial states, max Taylor check',max(s for x in out.values()for s in x['checks'].values()),flush=True)
