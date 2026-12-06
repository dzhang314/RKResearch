#!/usr/bin/env python3
from compare import *
from collections import Counter

def stats(vals):
    z=sorted(vals)
    return dict(count=len(z),median=median(z),min=z[0],max=z[-1],wins=sum(x>0 for x in z),ties=sum(x==0 for x in z),losses=sum(x<0 for x in z))if z else None

def main():
    D=gzread(OUT/'chain-cells.json.gz');G0=[dict(index=x['index'],id=x['id'],domain=x['domain'],**g)for x in D for g in x['groups']]
    R=[dict(index=g['index'],domain=g['domain'],id=g['id'],kind=g['kind'],scale=g['scale'],p=g['p'],**r)for g in G0 for r in g['rows']]
    print('models',len(D),'domain labels',len({x['domain']for x in D}),'groups',len(G0),'precision cells',len(R),'old guards',sum(x['oldGuard']is not None for x in G0),'new guards',sum(r['modes'][m]['guard']is not None for r in R for m in MODES),'unresolved',sum(not r['modes'][m].get('resolved')for r in R for m in MODES))
    for m in MODES:print('high log2 discrepancy',m,max(g['high'][m]['log2Difference']for g in G0 if g['high'][m].get('log2Difference')is not None),'exact equal',sum(g['high'][m].get('log2Difference')is None and g['high'][m].get('guard')is None for g in G0))
    print('literal output equal counts:',{k:sum(r['equals'][k]for r in R)for k in R[0]['equals']},'primitive-count equal',sum(len({r['modes'][m]['work'][1]for m in MODES})==1 for r in R))
    print('native/hybrid exceptions',[dict(id=r['id'],p=r['p'],scale=r['scale'],bits=r['bits'],modes=r['modes'])for r in R if not r['equals']['native/hybrid']])
    rows=[]
    for p,scale in sorted({(r['p'],r['scale'])for r in R}):
        for bits in PREC:
            a=[r for r in R if (r['p'],r['scale'],r['bits'])==(p,scale,bits)];ok=[r for r in a if all(r['modes'][m].get('resolved')for m in MODES)];base='global'
            for m in ('native','hybrid'):
                z=stats([r['modes'][base]['arithmetic']-r['modes'][m]['arithmetic']for r in ok]);t=stats([r['modes'][base]['total']-r['modes'][m]['total']for r in ok if 'total'in r['modes'][m]])
                row=dict(p=p,scale=scale,bits=bits,mode=m,n=len(a),arithmetic=z,totalLocal=t,scalarRatio=median(r['modes'][m]['work'][0]/r['modes'][base]['work'][0]for r in ok));rows.append(row);print(p,scale,bits,m,z,'scalar ratio',row['scalarRatio'])
    gzwrite(OUT/'summary.json.gz',rows)
if __name__=='__main__':main()
