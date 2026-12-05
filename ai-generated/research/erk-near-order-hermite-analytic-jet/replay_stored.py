#!/usr/bin/env python3
"""Independent precision replay for analytic stored maps and limit maps."""
from run_analytic import *
def check(a,b,den):
    d=rel(a,b,den);scale=max(0,float(G.log2(norm(b)/den)))if norm(b)else 0
    return None if d is None else d-scale
def main():
    _s,_r,cases=prep();F=gzread(HERE/'finite-cells.json.gz');L=gzread(HERE/'limit-cells.json.gz')
    ids={(c['mi'],c['state'],c['step']):c for c in cases}
    fc=collections.Counter();lc=collections.Counter();worst=[];wl=[]
    for p in ORDERS:
        t=limit_table(p)
        for r in (r for r in L if r['p']==p):
            c=ids[(r['model'],r['state'],r['step'])];q=r['q']
            a,sa,_=eval_limit(t,c,640,q);b,sb,_=eval_limit(t,c,768,q)
            assert sa==sb=='ok';d=check(a,b,c['den'])
            if d is not None:assert d<-300;wl.append(d)
            lc['ok']+=1
        for k in GRID:
            t=table(p,k);hi=640+4*t['pole']*k
            for r in (r for r in F if r['p']==p and r['k']==k and r['q']in(53,113)):
                c=ids[(r['model'],r['state'],r['step'])];q=r['q'];m=r['mode']
                a,sa,_=eval_ordinary(t,m,c,hi,q);b,sb,_=eval_ordinary(t,m,c,hi+128,q)
                assert sa==r['storageStatus'],(p,k,m,q,sa,r['storageStatus'])
                assert (a is None)==(b is None),(p,k,m,q,sa,sb)
                if a is None:fc['guard']+=1
                else:
                    d=check(a,b,c['den'])
                    if d is not None:assert d< -180,(p,k,m,q,d);worst.append(d)
                    fc['ok']+=1
    out=dict(limit=dict(lc),finite=dict(fc),limitMaxScaledLog2=max(wl),finiteMaxScaledLog2=max(worst))
    (HERE/'stored-replay.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n');print(out)
if __name__=='__main__':main()
