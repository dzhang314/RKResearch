#!/usr/bin/env python3
"""The prior atlas saved full Gram maps only for p5 and p8.
Compute missing p6,p7 derivative maps at the already stored atlas states.
No new RK or flow integrations."""
from collect import *
import argparse
from concurrent.futures import ProcessPoolExecutor
ST=read(AT/'states.json')
P=(6,7)
def run(sp):
    f=jet.compile_model(sp);f0,clock=multijet.compile_case(sp);out={}
    with G.context(precision=192):
        rec=ST[sp['id']]
        # Original atlas shared the exact stored states. Parse decimal MPFR receipts.
        for i,(t,x) in enumerate(zip(rec['t'],rec['x'])):
            tt=G.mpfr(t);y=[G.mpfr(v)for v in x];yy=np.array(y+([tt]if clock else []),float)
            d=len(y);D=multijet.derivatives(f0,yy);ref=grade(f,tt,y,8)
            reg=''if i==0 else '/'+str(i)
            for p in P:
                L=np.stack([D(t0)[:d]/(fac(t0)*sym(t0))for t0 in TR[p]],axis=1)
                err=float(np.linalg.norm(L.sum(axis=1)-ref[p+1])/(np.linalg.norm(L,axis=0).sum()+np.linalg.norm(ref[p+1])+1e-300))
                assert err<3e-10,(sp['id'],p,err)
                out[f'p{p}/{sp["id"]}{reg}']=dict(relativeMap=L.tolist(),check=err)
    return sp['id'],out
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--workers',type=int,default=3);p.add_argument('--output',type=Path,default=B/'training-missing-jets.json.gz');a=p.parse_args()
    tr,_,_=catalogue();o={}
    with ProcessPoolExecutor(max_workers=a.workers)as pool:
        for n,z in pool.map(run,tr):
            o.update(z);print(n,max(q['check']for q in z.values()),flush=True)
    with gzip.GzipFile(a.output,'wb',mtime=0)as f:f.write(json.dumps(o,allow_nan=False,separators=(',',':')).encode())
    print(len(o),'missing saved maps reconstructed; maximum independent Taylor check',max(v['check']for v in o.values()),flush=True)
