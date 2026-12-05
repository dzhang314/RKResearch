from pathlib import Path
import gzip,json, numpy as np
from scipy.stats import spearmanr
p=Path(__file__).resolve().parent
r=json.loads((p/'sweep-results.json').read_text() if (p/'sweep-results.json').exists() else gzip.decompress((p/'sweep-results.json.gz').read_bytes()).decode())
M=r['methods'];S=[s['name'] for s in r['systems']]
regular=[m for m in M if m['method'] in ('Euler','Heun','Midpoint','RK4','RK4 3/8','ERK5 u=0.3')]
def per_system_corr(methods,bits):
    vals=[]
    for s in S:
        x=[];y=[]
        for m in methods:
            a=m['systems'][s]['precisions'][str(bits)]['medianPeak']
            if a is not None:
                x.append(m['diskScore']);y.append(a)
        c=spearmanr(x,y).statistic
        if np.isfinite(c): vals.append(float(c))
    return vals
def med_error(m,bits):
    return float(np.median([m['systems'][s]['precisions'][str(bits)]['medianPeak'] for s in S
        if m['systems'][s]['precisions'][str(bits)]['medianPeak'] is not None]))
if __name__=="__main__":
    for b in r['bits']:
        rows=[m['systems'][s]['precisions'][str(b)] for m in M for s in S]
        print(f"bits {b:3}: failures {sum(x['fail'] for x in rows):3}, successes {sum(x['success'] for x in rows):4}, median rank r all {np.median(per_system_corr(M,b)):.3f}, regular {np.median(per_system_corr(regular,b)):.3f}, cells median error >0.1 {sum((x['medianPeak'] or 0)>.1 for x in rows):3}/{len(rows)}")
    for m in M:
        print(m['method'],f"score {m['diskScore']:.4g}",' '.join(f'{med_error(m,b):.3g}' for b in r['bits']))
