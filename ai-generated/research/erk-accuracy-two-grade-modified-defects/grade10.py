#!/usr/bin/env python3
"""Missing grade-ten elementary differentials at existing initial states.
No RK or flow integrations. p=8 order-nine maps are reused unchanged."""
from pathlib import Path
import os,sys,argparse,json,gzip,math
from concurrent.futures import ProcessPoolExecutor
HERE=Path(__file__).resolve().parent
PREV=Path(os.environ.get('RK_PREV_TRANSFER',str(HERE.parent/'higher-signed-transfer'))).resolve()
sys.path.insert(0,str(PREV))
from collect import *
TS=trees(10)
def run(sp):
    f=jet.compile_model(sp);ff,clock=multijet.compile_case(sp)
    with G.context(precision=192):
        y=[jet.num(v)for v in sp['x0']];tt=G.mpfr(0)
        yy=np.array(y+([tt]if clock else []),float)
        ref=grade(f,tt,y,10)[10];D=multijet.derivatives(ff,yy);d=len(y)
        L=np.stack([D(t)[:d]/(fac(t)*sym(t))for t in TS],axis=1)
        err=float(np.linalg.norm(L.sum(axis=1)-ref)/(np.linalg.norm(L,axis=0).sum()+np.linalg.norm(ref)+1e-300))
        assert err<3e-10,(sp['id'],err)
        return sp['id'],dict(relativeMap=L.tolist(),derivativeTaylorCheck=err)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--workers',type=int,default=3);p.add_argument('--output',type=Path,default=HERE/'grade10.json.gz');op=p.parse_args()
    D=read(PREV/'holdout-jets.json.gz');out={}
    multijet.sanity()
    with ProcessPoolExecutor(max_workers=op.workers)as pool:
        for n,z in pool.map(run,D['holdout']):
            out[n]=z;print(n,z['derivativeTaylorCheck'],flush=True)
    assert len(out)==len(D['holdout'])
    with gzip.GzipFile(op.output,'wb',mtime=0)as f:f.write(json.dumps({'treeOrder':list(map(repr,TS)),'maps':out},separators=(',',':'),allow_nan=False).encode())
    print('Reconstructed',len(out),'grade-ten maps (',len(TS),'trees); max Taylor check',max(z['derivativeTaylorCheck']for z in out.values()),flush=True)
