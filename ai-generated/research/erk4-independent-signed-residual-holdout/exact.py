#!/usr/bin/env python3
"""Unseen application formulations, exact-arithmetic local truncation; 14 p4 tableaux."""
from common import *
import argparse,gzip,hashlib
from concurrent.futures import ProcessPoolExecutor
DEGREE=(1,2,4)
def run(sp):
    f=field(sp);out=[];refs=[];maxagree=0.;rows=0
    tt=0
    with G.context(precision=352):
        H=jet.num(sp['h']);y0=tuple(map(jet.num,sp['x0']));t0=G.mpfr(0)
        y1,diff,sub=L.ref(f,t0,y0,2*H)
        p={'hi':{m:R.prepared(a,352,352)for m,a in TABS.items()},'low':{m:R.prepared(a,256,256)for m,a in TABS.items()}}
        for reg,t,y in ((0,t0,y0),(1,2*H,y1)):
            pr,jerr,condition,linear=principal(sp,f,t,y)
            for div in DEGREE:
                h=H/div;v,dd,sub=L.ref(f,t,y,h);nd=L.check(f,t,y,h,v)
                assert nd<1e-10*(1+float(L.norm(v))),(sp['id'],nd)
                iv=[z-w for z,w in zip(v,y)]
                tr=[];floors=[]
                for m in NAMES:
                    hi,_=R.step(f,t,y,h,p['hi'][m],352)
                    lo,_=R.step(f,t,y,h,p['low'][m],256)
                    delta=L.dif(hi,lo)/(1+L.norm(hi))
                    assert delta<G.mpfr(2)**-238,(sp['id'],m,str(delta))
                    maxagree=max(maxagree,float(delta));er=L.dif(hi,iv);tr.append(float(er))
                    floors.append(bool(er<64*(dd+G.mpfr(2)**-238*(1+L.norm(v)))));rows+=1
                refs.append(dict(regime=reg,divisor=div,refDifference=dd,DOP853Difference=nd,subdivisions=sub))
                out.append(dict(regime=reg,divisor=div,h=float(h),truncation=tr,principalCoefficient=pr.tolist(),
                                cancellationRatio=condition.tolist(),principalLinearized=linear,derivativeTaylorCheck=jerr,refFloors=floors))
    return sp['id'],dict(comparisons=out,references=refs,precisionDifference=maxagree,rows=rows)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--workers',type=int,default=3);p.add_argument('--ids',nargs='*');p.add_argument('--output',type=Path,default=B/'exact.json.gz');op=p.parse_args()
    multijet.sanity()
    out={};n=0
    with ProcessPoolExecutor(max_workers=op.workers)as pool:
        for i,z in pool.map(run,[s for s in S if not op.ids or s['id']in op.ids]):
            out[i]=z;n+=z['rows']
            print(i,z['rows'],max(r['refDifference']for r in z['references']),max(r['derivativeTaylorCheck']for r in z['comparisons']),flush=True)
            with gzip.GzipFile(op.output,'wb',mtime=0)as f:f.write(json.dumps({'names':NAMES,'methods':META,'signedCoordinates':X.tolist(),'clocks':C.tolist(),'models':S,'data':out},separators=(',',':'),allow_nan=False).encode())
    print('Total',n,'true one-step errors, zero fail assertions',flush=True)
