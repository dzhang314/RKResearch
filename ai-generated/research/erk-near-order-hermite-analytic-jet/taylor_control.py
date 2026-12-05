#!/usr/bin/env python3
"""Order-p Taylor control with the same analytic coefficient-access model."""
from run_analytic import *
from series_tape import Tape
import importlib.util

def taylor_inc(P,t,y,h,p,check=True):
    d=P.d;z=type(y[0])(0);tape=P.tape();inc=[z]*d;v=tuple(y)
    for n in range(p):
        f=tape.push(v,t if n==0 else h if n==1 else z,check)
        v=tuple(h*x/(n+1)for x in f)
        if check:stepcheck(v)
        inc=[x+a for x,a in zip(inc,v)]
    if check:stepcheck(inc)
    return tuple(inc),(tape.ops+3*d*p,tape.trans)

def eval_taylor(c,p,bits):
    try:
        with G.context(precision=bits):
            v,w=taylor_inc(c['P'],G.mpfr(c['t']),tuple(map(G.mpfr,c['y'])),G.mpfr(c['h']),p)
        return tuple(map(Q,v)),'ok',w
    except (DomainGuard,ZeroDivisionError,OverflowError)as e:return None,str(e),None

def main():
    _s,_r,cases=prep();L=gzread(HERE/'limit-cells.json.gz');lidx={(r['p'],r['q'],r['model'],r['state'],r['step']):r for r in L}
    R=[];exact=[]
    # Independently compare lifted Hermite and Taylor on the same affine
    # polynomial control, whose entire linear stability polynomial is P_p.
    spec=importlib.util.spec_from_file_location('old_limit_taylor_control',POLY/'limit_map.py')
    old=importlib.util.module_from_spec(spec);spec.loader.exec_module(old)
    from stream_poly_check import Wrap,exact_stream
    _m,pc=old.prep_cases();cc=pc[0];P=Wrap(cc['P'])
    for p in ORDERS:
        h=cc['dt'];y=cc['y'];tt=limit_table(p)
        a=exact_stream(tt,P,y,Q(0),h);b,_=taylor_inc(P,Q(0),y,h,p,False)
        assert a==b,p;exact.append(p)
        for c in cases:
            z,st,w=eval_taylor(c,p,512);assert st=='ok'
            z2,st2,_=eval_taylor(c,p,640);assert st2=='ok'
            e=rel(z,z2,c['den']);assert e is None or e<-340
            tr=rel(z2,c['truth'],c['den'])
            for q0 in PREC:
                a,st,_=eval_taylor(c,p,q0)
                lh=lidx[(p,q0,c['mi'],c['state'],c['step'])]
                row=dict(p=p,q=q0,model=c['mi'],state=c['state'],step=c['step'],status=st,
                         trunc=tr,ref_floor=c['floor'],truncResolved=tr is not None and tr>c['floor']+4,
                         ops=w[0],trans=w[1],hermiteOps=lh['ops'],hermiteTrans=lh['trans'],
                         hermiteTrunc=lh['trunc'],hermiteTotal=lh.get('total'))
                if a is not None:
                    row['implemented']=rel(a,z2,c['den']);row['total']=rel(a,c['truth'],c['den'])
                    row['totalResolved']=row['total']is not None and row['total']>c['floor']+4
                R.append(row)
        print('Taylor control',p,'rows',len(R),'guards',sum(r['status']!='ok'for r in R),flush=True)
    gzwrite(HERE/'taylor-cells.json.gz',R)
    summary=[]
    med=lambda x:statistics.median(x)
    for p in ORDERS:
        for q0 in PREC:
            A=[r for r in R if (r['p'],r['q'])==(p,q0)]
            Z=[r for r in A if r['status']=='ok'and r['truncResolved']]
            cost=med(r['hermiteOps']/r['ops']for r in A)
            tr=[r['hermiteTrunc']-r['trunc']for r in Z]
            total=[r['hermiteTotal']-r['total']for r in Z if r.get('totalResolved')]
            summary.append(dict(p=p,q=q0,n=len(A),completed=len(Z),taylorMedian=med(r['trunc']for r in Z),
                hermiteMedian=med(r['hermiteTrunc']for r in Z),hermiteOverTaylorIdealLog2Median=med(tr),
                hermiteIdealBetter=sum(x<0 for x in tr),taylorActualMedian=med(r['total']for r in Z),
                hermiteActualMedian=med(r['hermiteTotal']for r in Z),hermiteOverTaylorTotalLog2Median=med(total),
                scalarCostHermiteOverTaylor=cost,
                transCostHermiteOverTaylor=med(r['hermiteTrans']/r['trans']for r in A if r['trans'])))
    out=dict(exactAffineOrders=exact,rows=len(R),summary=summary)
    (HERE/'taylor-summary.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n')
    for r in summary:
        if r['q']in(53,113):print(r)
if __name__=='__main__':main()
