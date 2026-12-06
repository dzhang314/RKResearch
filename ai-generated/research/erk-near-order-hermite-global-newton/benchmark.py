#!/usr/bin/env python3
"""Held-out rational/algebraic RHS roundoff comparison in exact-equivalent bases."""
from global_newton import *
import collections,json,gzip,argparse,math
from concurrent.futures import ProcessPoolExecutor,as_completed
from statistics import median
SPL=HERE.parent/'erk-near-order-hermite-split-holdout'
if not SPL.exists():SPL=HERE.parent/'hermite-split-holdout'
sys.path.insert(0,str(SPL))
from split_holdout import increment as separated,work as separate_work
from core import gzwrite,gzread
REF=gzread(HOLD/'holdout-cells.json.gz')
ORDERS=(6,8,12,16);PREC=(24,53,113);DIVS=(2,512)
IDS=tuple(i for i,sp in enumerate(S)if not {v[0]for v in AnalyticProgram(sp).ops}&{'exp','sincos','log'})
assert len(IDS)==26

def safe(P,sp,t,y,h,p,q,bits,scale=True):
    try:
        v,w=evaluate(P,sp,t,y,h,p,q,bits,scale);return v,w,None
    except (DomainGuard,OverflowError,ZeroDivisionError,ValueError)as e:return None,None,str(e)

def run_case(i,fresh=False):
    f=HERE/f'case-{i:02d}.json.gz'
    if f.exists()and not fresh:return i,len(gzread(f)['rows'])
    sp=S[i];P=AnalyticProgram(sp);c=REF[i];assert c['id']==sp['id']
    rows=[];checks=[];pairs=[]
    for r in c['references']:
        if r['div']not in DIVS:continue
        t=Q(r['t']);y=tuple(map(Q,r['y']));h=Q(r['h']);truth=dif(tuple(map(Q,r['endpoint'])),y);den=norm(truth)
        for p in ORDERS:
            for q in (p//2,p-1):
                mode=f'head-{q}';ideal,guard0=separated(P,sp,t,y,h,p,mode,576)
                high,wh,guard1=safe(P,sp,t,y,h,p,q,576)
                assert ideal is not None and high is not None,(i,r['state'],p,q,guard0,guard1)
                with G.context(precision=256):
                    hd=norm(dif(ideal,high));rat=hd/den
                    assert rat<G.mpfr(2)**-450,(i,p,q,lg(rat))
                    floor=(64*hd+(1+norm(ideal))*G.mpfr(2)**-500)/den
                checks.append(dict(state=r['state'],div=r['div'],p=p,q=q,log2Difference=lg(rat)))
                wo=separate_work(P,p,mode)
                for bits in PREC:
                    old,go=separated(P,sp,t,y,h,p,mode,bits)
                    new,wn,gn=safe(P,sp,t,y,h,p,q,bits)
                    if bits==53:
                        u,wu,gu=safe(P,sp,t,y,h,p,q,bits,False)
                        pairs.append(dict(state=r['state'],div=r['div'],p=p,q=q,scaledGuard=gn,unscaledGuard=gu,
                                     equal=(new==u),workEqual=(wn==wu),
                                     differences=lg(norm(dif(new,u))/den)if new is not None and u is not None else None))
                    rr=dict(state=r['state'],div=r['div'],p=p,q=q,bits=bits,oldGuard=go,newGuard=gn,
                            oldWork=wo,newWork=wn,comparisonFloor=lg(floor))
                    with G.context(precision=256):
                        for k,v in (('old',old),('new',new)):
                            if v is not None:
                                err=norm(dif(v,ideal))/den;tot=norm(dif(v,truth))/den
                                rr[k+'Arithmetic']=lg(err);rr[k+'Total']=lg(tot);rr[k+'Resolved']=bool(err>16*floor)
                    rows.append(rr)
    d=dict(index=i,id=c['id'],domain=c['domain'],affineControl=c['affineControl'],sqrt=any(op[0]=='sqrt'for op in P.ops),rows=rows,high=checks,scaleChecks=pairs)
    if fresh:return d
    gzwrite(f,d);return i,len(rows)
def main():
    pa=argparse.ArgumentParser();pa.add_argument('--workers',type=int,default=2);pa.add_argument('--ids',nargs='*',type=int);a=pa.parse_args()
    ids=a.ids or IDS
    for p in ORDERS:
        for q in (p//2,p-1):global_table(p,q)
    if a.workers==1:
        for i in ids:print(*run_case(i),flush=True)
    else:
        with ProcessPoolExecutor(max_workers=a.workers)as ex:
            for f in as_completed([ex.submit(run_case,i)for i in ids]):print(*f.result(),flush=True)
    d=[gzread(HERE/f'case-{i:02d}.json.gz')for i in IDS if (HERE/f'case-{i:02d}.json.gz').exists()]
    gzwrite(HERE/'global-newton-cells.json.gz',d);print('complete',len(d),sum(len(x['rows'])for x in d))
if __name__=='__main__':main()
