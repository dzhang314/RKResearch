"""Compare native accepted-step embedded estimates with fully solved estimates."""
import json, subprocess, sys
from itertools import product
import numpy as np
from adaptive_panel import reference, residual

def run(args):
    meth,ded,adv,k,profile,tol,pc,ncoef=args
    lines=iter(subprocess.check_output([sys.argv[1],*map(str,args)],text=True,timeout=30).splitlines())
    s,n=map(int,next(lines).split())
    v=lambda:np.fromstring(next(lines),sep=' ')
    A=np.stack([v() for _ in range(s)])
    b,c,bhat,y=v(),v(),v(),v()
    stats=[]
    for line in lines:
        _,t,h,*cnt=line.split();t,h=float(t),float(h)
        end,est,ew=v(),v(),v()
        bank=np.stack([v() for _ in range(s)])
        ts,st=bank[:,0],bank[:,1:]
        _,out,ks=residual(A,b,h,y,ts,st,adv,k,ded,True)
        ref,kstar=reference(A,b,h,y,ts,adv,k,True)
        rec=h*(b-bhat)@ks
        ideal=h*(b-bhat)@kstar
        wrms=lambda x:float(np.linalg.norm(ew*x)/np.sqrt(n))
        actual=wrms(est); perfect=wrms(ideal)
        assert np.allclose(ew,1/(tol*np.abs(y)+tol*.01),rtol=1e-12,atol=0)
        mismatch=wrms(rec-est)
        assert mismatch<1e-7,(args,t,mismatch)
        assert actual<=1+1e-8,(args,t,actual)
        e=wrms(end-ref)
        de=wrms(est-ideal)
        cos=float(np.dot(ew*ideal,ew*(est-ideal))/(n*perfect*de)) if min(perfect,de)>1e-12 else None
        stats.append(dict(t=t,h=h,actual=actual,ideal=perfect,output_error=e,
                          estimator_error=de,cos=cos,mismatch=mismatch))
        y=end
    mx=lambda key:max(r[key] for r in stats)
    reliable=[r for r in stats if r['output_error']>1e-7]
    flips=[r for r in stats if r['ideal']>1+1e-7]
    ratios=[r['estimator_error']/r['output_error'] for r in reliable]
    # Cosine of signed estimator perturbation against ideally solved estimate.
    neg=[r for r in stats if r['cos'] is not None and r['cos']<0]
    return dict(args=args,steps=len(stats),max_native_mismatch=mx('mismatch'),
                max_native_estimate=mx('actual'),max_ideal_estimate=mx('ideal'),
                flips=len(flips),flip_example=max(flips,key=lambda r:r['ideal']) if flips else None,
                reliable=len(reliable),hidden_small=sum(x<.1 for x in ratios),
                hidden_smaller=sum(x<1 for x in ratios),
                ratio_median=float(np.median(ratios)) if ratios else None,
                ratio_min=min(ratios) if ratios else None,
                weakest_estimator_signal=min(reliable,key=lambda r:r['estimator_error']/r['output_error']) if reliable else None,
                negative_cos=len(neg),cos_count=sum(r['cos'] is not None for r in stats),
                max_estimator_perturbation=mx('estimator_error'),max_output_error=mx('output_error'))
if __name__=='__main__':
    for meth,ded,kind,profile,tol,pc in product(range(3),range(2),range(2),range(2),(1e-3,1e-5),range(2)):
        adv,k=((0,1),(20,5))[kind]
        print(json.dumps(run((meth,ded,adv,k,profile,tol,pc,.1))),flush=True)
