#!/usr/bin/env python3
"""Same IVPs and tableaux, different natural RHS arithmetic expressions."""
import argparse,time
from concurrent.futures import ProcessPoolExecutor
from run import *

def process(m,T,local):
    P=Program(m);H=Q(m['h']);out=[];fails=[];hiBound=0.;exactChecks=0;st0=time.monotonic()
    with G.context(precision=HI):
        # Exact direct physical formula and the expanded polynomial agree at
        # every input and a shifted-time control; this is an implementation comparison.
        from models import physical
        for i,ss in enumerate(m['states']):
            y=tuple(map(Q,ss));t=Q(i,16)
            assert tuple(physical(m['id'],t,y,Q))==P.evaluator(Q)(t,y);exactChecks+=P.d
        S={r['id']:r for r in read(BASE/'methods.json')}
        rows=local['observations'];groups={}
        for r in rows:groups.setdefault((r['method'],r['state']),[]).append(r)
        for (key,i),rs in groups.items():
            y=tuple(map(Q,m['states'][i]));Z=T[key]
            for q in BITS:
                yq=qstate(y,q);tab=qt(Z['rounded'][str(q)]);hi=stepper(P,tab,HI);hid=stepper(P,tab,HI,physical_mode=True);low=stepper(P,tab,q,physical_mode=True)
                rho,slope=context(P,yq)
                for r in rs:
                    if str(q)not in r['formats']:continue
                    h=H/r['div'];den=2.**(-q)*float(h)*slope
                    try:
                        a,_,ba=hi(0,yq,h);b,_,bb=hid(0,yq,h);c,stored,bc=low(0,yq,h)
                        if ba or bb or bc:fails.append([key,i,r['div'],q,'guard']);continue
                        bound=err(a,b);hiBound=max(hiBound,bound);assert bound<1e-75,(m['id'],key,q,bound)
                        e=err(c,a);e0=r['formats'][str(q)]['arithmetic'];s=err(stored,tuple(G.mpfr(v)+x for v,x in zip(yq,a)))
                        out.append(dict(method=key,state=i,div=r['div'],bits=q,physicalArithmetic=e,physicalNormalized=e/den,physicalStoredArithmetic=s,
                           expandedArithmetic=e0,Kcontext=r['formats'][str(q)]['Kcontext']))
                    except (ArithmeticError,ValueError,ZeroDivisionError)as e:fails.append([key,i,r['div'],q,str(e)])
    z=dict(id=m['id'],observations=out,failures=fails,maxHighPrecisionFormulaDifference=hiBound,exactInputChecks=exactChecks)
    dump(BASE/'cache'/f'physical-{m["id"]}.json.gz',z);print(m['id'],'physical',len(out),'fails',len(fails),'seconds',round(time.monotonic()-st0,2),flush=True);return z
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--workers',type=int,default=2);a.add_argument('--ids',nargs='*');args=a.parse_args()
    M=read(BASE/'catalog.json');T={r['id']:r for r in read(BASE/'format-tables.json.gz')};R={r['id']:r for r in read(BASE/'local-observations.json.gz')}
    with ProcessPoolExecutor(max_workers=args.workers)as po:
        fs=[po.submit(process,m,T,R[m['id']])for m in M if not args.ids or m['id'] in args.ids]
        out=[f.result()for f in fs]
    if not args.ids:dump(BASE/'physical-rhs-observations.json.gz',out)
