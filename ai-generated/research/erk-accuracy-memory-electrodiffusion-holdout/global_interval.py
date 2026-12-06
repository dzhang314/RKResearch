#!/usr/bin/env python3
"""Enclose exact-algebraic-coefficient global RK endpoints independently."""
from run import *
from concurrent.futures import ProcessPoolExecutor

def proc(m,T,Gobs,refs):
    P=Program(m);H=Q(m['h']);x=tuple(map(Q,m['states'][0]));truth=tuple(map(Q,refs['globalReference']['endpoint']));ctx.prec=448
    out=[];mx=0.;mr=0.
    with G.context(precision=HI):
        for r in Gobs['observations']:
            key=r['method'];Z=T[key];div=r['div'];h=H/div;n=8*div;step=stepper(P,qt(Z['rounded'][str(HI)]),HI)
            y,bad=traj(step,x,h,n);assert not bad and err(y,truth)==r['truncation']
            u=tuple(map(cv,x));A=bt(Z['intervals']);h0=cv(h)
            for j in range(n):d=ball_step(P,A,u,h0,cv(j*h));u=tuple(a+b for a,b in zip(u,d))
            bnd=max(float(abs(a-cv(Q(b))).upper())for a,b in zip(u,y));rel=bnd/r['truncation'];mx=max(mx,bnd);mr=max(mr,rel)
            assert rel<1e-10,(m['id'],key,div,bnd,rel)
            out.append(dict(method=key,div=div,absoluteEndpointDifferenceBound=bnd,relativeToTruncation=rel))
    z=dict(id=m['id'],checked=len(out),maxAbsoluteBound=mx,maxRelativeToTruncation=mr,records=out)
    print(m['id'],'global interval',len(out),'max',mx,'relative',mr,flush=True);return z
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--workers',type=int,default=2);args=a.parse_args()
    M=read(BASE/'catalog.json');T={r['id']:r for r in read(BASE/'format-tables.json.gz')};Gobs={r['id']:r for r in read(BASE/'global-observations.json.gz')};R={r['id']:r for r in read(BASE/'references.json.gz')}
    with ProcessPoolExecutor(max_workers=args.workers)as po:
        fs=[po.submit(proc,m,T,Gobs[m['id']],R[m['id']])for m in M];out=[f.result()for f in fs]
    dump(BASE/'global-interval-checks.json.gz',out)
