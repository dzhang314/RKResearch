#!/usr/bin/env python3
"""Refine the tensor pilot with the streamed global Newton algorithm."""
from benchmark import *
from fast_newton import fast_evaluate

def safe_fast(P,sp,t,y,h,p,q,bits,scale=True):
    try:
        v,w=fast_evaluate(P,sp,t,y,h,p,q,bits,scale);return v,w,None
    except (DomainGuard,OverflowError,ZeroDivisionError,ValueError)as e:return None,None,str(e)

def extend_case(i,previous=None,fresh=False):
    f=HERE/f'fast-case-{i:02d}.json.gz'
    if f.exists()and not fresh:return i,len(gzread(f)['rows'])
    old=previous if previous is not None else gzread(HERE/f'case-{i:02d}.json.gz')
    sp=S[i];P=AnalyticProgram(sp);c=REF[i];assert old['id']==sp['id']==c['id']
    rows=[];checks=[];pairs=[]
    prev={(x['state'],x['div'],x['p'],x['q'],x['bits']):x for x in old['rows']}
    for r in c['references']:
        if r['div']not in DIVS:continue
        t=Q(r['t']);y=tuple(map(Q,r['y']));h=Q(r['h']);truth=dif(tuple(map(Q,r['endpoint'])),y);den=norm(truth)
        for p in ORDERS:
            for q in (p//2,p-1):
                mode=f'head-{q}';ideal,guard0=separated(P,sp,t,y,h,p,mode,576)
                high,wh,guard1=safe_fast(P,sp,t,y,h,p,q,576)
                assert ideal is not None and high is not None,(i,r['state'],p,q,guard0,guard1)
                with G.context(precision=256):
                    hd=norm(dif(ideal,high));rat=hd/den;assert rat<G.mpfr(2)**-450,(i,p,q,lg(rat))
                    floor=(64*hd+(1+norm(ideal))*G.mpfr(2)**-500)/den
                checks.append(dict(state=r['state'],div=r['div'],p=p,q=q,log2Difference=lg(rat)))
                for bits in PREC:
                    a=prev[r['state'],r['div'],p,q,bits]
                    rr={(('tensor'+k[3:])if k.startswith('new')else k):v for k,v in a.items()}
                    new,wn,gn=safe_fast(P,sp,t,y,h,p,q,bits)
                    if bits==53:
                        u,wu,gu=safe_fast(P,sp,t,y,h,p,q,bits,False)
                        pairs.append(dict(state=r['state'],div=r['div'],p=p,q=q,scaledGuard=gn,unscaledGuard=gu,
                                     equal=(new==u),workEqual=(wn==wu),
                                     differences=lg(norm(dif(new,u))/den)if new is not None and u is not None else None))
                    rr.update(fastGuard=gn,fastWork=wn,fastComparisonFloor=lg(floor))
                    with G.context(precision=256):
                        if new is not None:
                            err=norm(dif(new,ideal))/den;tot=norm(dif(new,truth))/den
                            rr['fastArithmetic']=lg(err);rr['fastTotal']=lg(tot);rr['fastResolved']=bool(err>16*floor)
                    rows.append(rr)
    d=dict(index=i,id=c['id'],domain=c['domain'],affineControl=c['affineControl'],sqrt=old['sqrt'],
           rows=rows,tensorHigh=old['high'],tensorScaleChecks=old['scaleChecks'],fastHigh=checks,fastScaleChecks=pairs)
    if fresh:return d
    gzwrite(f,d);return i,len(rows)
def main():
    pa=argparse.ArgumentParser();pa.add_argument('--workers',type=int,default=2);pa.add_argument('--ids',nargs='*',type=int);a=pa.parse_args()
    ids=a.ids or IDS
    for p in ORDERS:
        for q in (p//2,p-1):global_table(p,q)
    if a.workers==1:
        for i in ids:print(*extend_case(i),flush=True)
    else:
        with ProcessPoolExecutor(max_workers=a.workers)as ex:
            for f in as_completed([ex.submit(extend_case,i)for i in ids]):print(*f.result(),flush=True)
    d=[gzread(HERE/f'fast-case-{i:02d}.json.gz')for i in IDS if (HERE/f'fast-case-{i:02d}.json.gz').exists()]
    gzwrite(HERE/'newton-cells.json.gz',d);print('complete',len(d),sum(len(x['rows'])for x in d))
if __name__=='__main__':main()
