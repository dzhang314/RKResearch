#!/usr/bin/env python3
from benchmark_analytic import *
from collections import defaultdict

def stats(z):
    x=sorted(z);return dict(count=len(x),median=median(x),minimum=x[0],maximum=x[-1],wins=sum(v>0 for v in x),ties=sum(v==0 for v in x),losses=sum(v<0 for v in x))if x else None

def main():
    D=gzread(OUT/'transcendental-cells.json.gz');R=[dict(index=x['index'],domain=x['domain'],id=x['id'],**r)for x in D for r in x['rows']]
    H=[r for x in D for r in x['high']];F=[r for x in D for r in x['scaleChecks']]
    print('models',len(D),'domain labels',len({x['domain']for x in D}),'rows',len(R),'guards',sum(r['oldGuard']is not None or r['newGuard']is not None for r in R),'unresolved',sum(not r.get('oldResolved')or not r.get('newResolved')for r in R),flush=True)
    print('high checks',len(H),'exact equal',sum(r.get('log2Difference')is None and r['oldGuard']is None and r['newGuard']is None for r in H),'max log2 difference',max(r['log2Difference']for r in H if r.get('log2Difference')is not None),'scaled outputs equal',sum(r['equal']for r in F),'of',len(F),'count-equal',sum(r['workEqual']for r in F),flush=True)
    S0=[]
    def table(a,label):
        r=[r for r in a if r.get('oldResolved')and r.get('newResolved')];good=stats([r['oldArithmetic']-r['newArithmetic']for r in r]);tot=stats([r['oldTotal']-r['newTotal']for r in r]);row=dict(label=label,total=len(a),arithmetic=good,totalLocal=tot)
        if r:row.update(scalarRatio=median(r['newWork'][0]/r['oldWork'][0]for r in r),primitiveRatio=median(r['newWork'][1]/r['oldWork'][1]for r in r),tailSelectionMedian=median(r['newWork'][2]for r in r),maxDegree=max(r['newWork'][3]for r in r))
        S0.append(row);print(label,good,'total median',tot['median']if tot else None,'work',row.get('scalarRatio'),row.get('primitiveRatio'),'tail',row.get('tailSelectionMedian'),row.get('maxDegree'),flush=True)
    for d in DIVS:
        for bits in PREC:
            for balanced in (True,False):
                a=[r for r in R if r['div']==d and r['bits']==bits and (r['q']==r['p']//2)==balanced];table(a,('all-orders',d,bits,balanced))
                for p in ORDERS:table([r for r in a if r['p']==p],('order',p,d,bits,balanced))
    for d in DIVS:
        for bits in PREC:
            for name in sorted({r['domain']for r in R}):table([r for r in R if (r['div'],r['bits'],r['domain'])==(d,bits,name)and r['q']==r['p']//2],('domain',name,d,bits))
    gzwrite(OUT/'summary.json.gz',S0)
if __name__=='__main__':main()
