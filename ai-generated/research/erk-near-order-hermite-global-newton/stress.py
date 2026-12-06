#!/usr/bin/env python3
"""Larger-step same-map arithmetic controls; no exact-flow reference needed."""
from fast_benchmark import *
from statistics import median
def main():
    rows=[];eq=0;checked=0;unavailable=[]
    for i in IDS:
        sp=S[i];P=AnalyticProgram(sp);c=REF[i]
        for state in (0,1):
            r=next(x for x in c['references']if x['state']==state and x['div']==2)
            t=Q(r['t']);y=tuple(map(Q,r['y']));H=2*Q(r['h'])
            # Direct vector equality checks at the original dyadic grid as well.
            for p in (8,16):
                q=p//2
                for h in (H/2,H/512):
                    for bits in PREC:
                        a,_,ga=safe(P,sp,t,y,h,p,q,bits)
                        b,_,gb=safe_fast(P,sp,t,y,h,p,q,bits)
                        assert ga is None and gb is None
                        checked+=1;eq+=a==b
                for multiple in (1,2):
                    h=multiple*H;mode=f'head-{q}'
                    ideal,go=separated(P,sp,t,y,h,p,mode,576)
                    v,w,gf=safe_fast(P,sp,t,y,h,p,q,576)
                    if ideal is None or v is None:
                        unavailable.append(dict(id=c['id'],state=state,p=p,multiple=multiple,oldGuard=go,fastGuard=gf));continue
                    den=norm(ideal)
                    if not den:
                        unavailable.append(dict(id=c['id'],state=state,p=p,multiple=multiple,oldGuard='zero intended increment',fastGuard=None));continue
                    dd=norm(dif(ideal,v))/den
                    if dd>=G.mpfr(2)**-400:
                        unavailable.append(dict(id=c['id'],state=state,p=p,multiple=multiple,oldGuard='high maps differ',fastGuard=lg(dd)));continue
                    for bits in PREC:
                        a,ga=separated(P,sp,t,y,h,p,mode,bits)
                        b,wb,gb=safe_fast(P,sp,t,y,h,p,q,bits)
                        z=dict(id=c['id'],state=state,p=p,multiple=multiple,bits=bits,oldGuard=ga,fastGuard=gb,highDifference=lg(dd))
                        with G.context(precision=256):
                            if a is not None:z['oldArithmetic']=lg(norm(dif(a,ideal))/den)
                            if b is not None:z['fastArithmetic']=lg(norm(dif(b,ideal))/den)
                        rows.append(z)
    print('literal tensor/fast vectors equal on original grid selected orders',eq,'/',checked)
    print('large map groups unavailable',len(unavailable),'of',len(IDS)*2*2*2)
    print('reason groups',collections.Counter((r['oldGuard'],r['fastGuard'])for r in unavailable))
    for p in (8,16):
        for m in (1,2):
            for b in PREC:
                z=[r for r in rows if r['p']==p and r['multiple']==m and r['bits']==b and r.get('oldArithmetic')is not None and r.get('fastArithmetic')is not None]
                v=[r['oldArithmetic']-r['fastArithmetic']for r in z]
                print(p,m,b,'paired',len(v),'gain median',median(v),'wins',sum(x>0 for x in v),'range',min(v),max(v))
    gzwrite(HERE/'stress-cells.json.gz',dict(rows=rows,unavailable=unavailable,originalVectorEquality=[eq,checked]))
if __name__=='__main__':main()
