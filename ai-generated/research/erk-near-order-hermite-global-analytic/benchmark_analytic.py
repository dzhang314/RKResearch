#!/usr/bin/env python3
"""Previously excluded transcendental RHSs: same derivative maps in two bases."""
from analytic_newton import *
from benchmark import REF,separated,separate_work,ORDERS,PREC,DIVS,gzread,gzwrite
from concurrent.futures import ProcessPoolExecutor,as_completed
import argparse,math
from statistics import median
OUT=Path(__file__).resolve().parent
IDS=tuple(i for i,sp in enumerate(S)if {v[0]for v in AnalyticProgram(sp).ops}&{'exp','sincos','log'})
assert len(IDS)==11
PREC=(11,24,53,113)

def safe(P,sp,t,y,h,p,q,bits,scale=True):
    try:v,w=analytic_evaluate(P,sp,t,y,h,p,q,bits,scale);return v,w,None
    except (DomainGuard,ArithmeticError,ValueError)as e:return None,None,str(e)

def run_case(i,fresh=False):
    fn=OUT/f'case-{i:02d}.json.gz'
    if fn.exists()and not fresh:
        old=gzread(fn)
        if set(r['bits']for r in old['rows'])==set(PREC):return i,len(old['rows'])
    sp=S[i];P=AnalyticProgram(sp);c=REF[i];assert c['id']==sp['id']
    rows=[];high=[];scale=[]
    for r in c['references']:
        if r['div']not in DIVS:continue
        t=Q(r['t']);y=tuple(map(Q,r['y']));h=Q(r['h']);truth=dif(tuple(map(Q,r['endpoint'])),y);den=norm(truth)
        for p in ORDERS:
            for q in (p//2,p-1):
                mode=f'head-{q}';ideal,g0=separated(P,sp,t,y,h,p,mode,576)
                v,gwork,g1=safe(P,sp,t,y,h,p,q,576)
                rec=dict(state=r['state'],div=r['div'],p=p,q=q,oldGuard=g0,newGuard=g1,highWork=gwork)
                if ideal is not None and v is not None:
                    with G.context(precision=256):
                        hd=norm(dif(ideal,v));rat=hd/den;rec['log2Difference']=lg(rat)
                        floor=(64*hd+(1+norm(ideal))*G.mpfr(2)**-500)/den
                    assert rat<G.mpfr(2)**-450,(i,rec)
                else:floor=None
                high.append(rec)
                for bits in PREC:
                    old,go=separated(P,sp,t,y,h,p,mode,bits);new,wn,gn=safe(P,sp,t,y,h,p,q,bits)
                    rr=dict(state=r['state'],div=r['div'],p=p,q=q,bits=bits,oldGuard=go,newGuard=gn,
                            oldWork=separate_work(P,p,mode),newWork=wn,comparisonFloor=lg(floor)if floor is not None else None)
                    if bits==53:
                        a,aw,ag=safe(P,sp,t,y,h,p,q,bits,False)
                        scale.append(dict(state=r['state'],div=r['div'],p=p,q=q,scaledGuard=gn,unscaledGuard=ag,
                                     equal=(new==a),workEqual=(wn==aw)))
                    with G.context(precision=256):
                        for k,x in (('old',old),('new',new)):
                            if x is not None:
                                rr[k+'Total']=lg(norm(dif(x,truth))/den)
                                if ideal is not None:
                                    err=norm(dif(x,ideal))/den;rr[k+'Arithmetic']=lg(err)
                                    rr[k+'Resolved']=bool(floor is not None and err>16*floor)
                    rows.append(rr)
    d=dict(index=i,id=c['id'],domain=c['domain'],ops=sorted({x[0]for x in P.ops}&{'exp','log','sincos','sqrt'}),rows=rows,high=high,scaleChecks=scale)
    if fresh:return d
    gzwrite(fn,d);return i,len(rows)

def main():
    pa=argparse.ArgumentParser();pa.add_argument('--workers',type=int,default=2);pa.add_argument('--ids',nargs='*',type=int);a=pa.parse_args();ids=a.ids or IDS
    for p in ORDERS:
        for q in (p//2,p-1):global_table(p,q)
    if a.workers==1:
        for i in ids:print(*run_case(i),flush=True)
    else:
        with ProcessPoolExecutor(max_workers=a.workers)as ex:
            for f in as_completed([ex.submit(run_case,i)for i in ids]):print(*f.result(),flush=True)
    d=[gzread(OUT/f'case-{i:02d}.json.gz')for i in IDS if (OUT/f'case-{i:02d}.json.gz').exists()]
    gzwrite(OUT/'transcendental-cells.json.gz',d);print('complete',len(d),sum(len(x['rows'])for x in d))
if __name__=='__main__':main()
