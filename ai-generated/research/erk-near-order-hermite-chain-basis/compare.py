#!/usr/bin/env python3
"""Same-map global Newton versus canonical chain coordinates (no new flow references)."""
from chain import *
from benchmark import REF,separated,separate_work,gzread,gzwrite
from statistics import median
from concurrent.futures import ProcessPoolExecutor,as_completed
from collections import defaultdict
import argparse,math
OUT=Path(__file__).resolve().parent
ORDERS=(8,16);PREC=(11,24,53,113);MODES=('global','native','hybrid')

def safe(P,sp,t,y,h,p,q,bits,mode):
    try:
        if mode=='global':v,w=analytic_evaluate(P,sp,t,y,h,p,q,bits)
        else:v,w=chain_evaluate(P,sp,t,y,h,p,q,bits,mode)
        return v,w,None
    except (DomainGuard,ZeroDivisionError,OverflowError,ArithmeticError,ValueError)as e:return None,None,str(e)

def group(P,sp,t,y,h,p,truth=None):
    q=p//2;ideal,g0=separated(P,sp,t,y,h,p,f'head-{q}',576)
    H={};rows=[]
    if ideal is None:return dict(oldGuard=g0,high={},rows=[])
    den=norm(truth)if truth is not None else norm(ideal)
    assert den
    with G.context(precision=256):floor=(1+norm(ideal))*G.mpfr(2)**-500/den
    for m in MODES:
        v,w,g=safe(P,sp,t,y,h,p,q,576,m)
        H[m]=dict(guard=g,work=w)
        if v is not None:
            with G.context(precision=256):
                e=norm(dif(v,ideal))/den;H[m]['log2Difference']=lg(e);floor=max(floor,64*e)
                assert e<G.mpfr(2)**-400,(sp['id'],p,m,float(lg(e)))
    for bits in PREC:
        R={};V={}
        for m in MODES:
            v,w,g=safe(P,sp,t,y,h,p,q,bits,m);V[m]=v;x=dict(guard=g,work=w)
            if v is not None:
                with G.context(precision=256):
                    e=norm(dif(v,ideal))/den;x['arithmetic']=lg(e);x['resolved']=bool(e>16*floor)
                    if truth is not None:x['total']=lg(norm(dif(v,truth))/den)
            R[m]=x
        rows.append(dict(bits=bits,modes=R,equals={f'{i}/{j}':V[i]is not None and V[i]==V[j]for i,j in (('native','hybrid'),('global','hybrid'),('global','native'))}))
    return dict(oldGuard=g0,high=H,rows=rows)

def run_case(i,fresh=False):
    cp=OUT/f'case-{i:02d}.json.gz'
    if cp.exists()and not fresh:return i,len(gzread(cp)['groups'])
    sp=S[i];P=AnalyticProgram(sp);c=REF[i];assert sp['id']==c['id'];groups=[]
    for r in c['references']:
        if r['div']not in (2,512):continue
        t=Q(r['t']);y=tuple(map(Q,r['y']));h=Q(r['h']);truth=dif(tuple(map(Q,r['endpoint'])),y)
        for p in ORDERS:groups.append(dict(state=r['state'],kind='flow',scale=f"1/{r['div']}",p=p,**group(P,sp,t,y,h,p,truth)))
        if r['div']==2:
            for mul in (1,2):groups.append(dict(state=r['state'],kind='stress',scale=str(mul),p=16,**group(P,sp,t,y,2*mul*h,16)))
    d=dict(index=i,id=c['id'],domain=c['domain'],groups=groups)
    if fresh:return d
    gzwrite(cp,d);return i,len(groups)

def main():
    pa=argparse.ArgumentParser();pa.add_argument('--workers',type=int,default=2);pa.add_argument('--ids',nargs='*',type=int);a=pa.parse_args();ids=a.ids or list(range(len(S)))
    for p in ORDERS:chain_table(p,p//2)
    if a.workers==1:
        for i in ids:print(*run_case(i),flush=True)
    else:
        with ProcessPoolExecutor(max_workers=a.workers)as ex:
            for f in as_completed([ex.submit(run_case,i)for i in ids]):print(*f.result(),flush=True)
    d=[gzread(OUT/f'case-{i:02d}.json.gz')for i in ids if (OUT/f'case-{i:02d}.json.gz').exists()]
    if len(ids)==len(S):gzwrite(OUT/'chain-cells.json.gz',d)
    print('complete',len(d),sum(len(x['groups'])for x in d),flush=True)
if __name__=='__main__':main()
