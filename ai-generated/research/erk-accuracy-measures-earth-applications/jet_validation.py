"""Independent B-series calculation vs finite local errors in the high-order trajectory experiment.
Reads separately written RK trajectories and polynomial derivative contractions. No fitted data.
"""
from pathlib import Path
import argparse,json,gzip,math,itertools,statistics as st
from fractions import Fraction
from collections import defaultdict,Counter
import numpy as np
p=argparse.ArgumentParser();p.add_argument('trajectory_dir',type=Path);p.add_argument('fingerprints',type=Path);args=p.parse_args()
T=args.trajectory_dir;cases={s['key']:s for s in json.loads((T/'cases.json').read_text())};scores=json.loads((T/'scores.json').read_text());j=json.loads(args.fingerprints.read_text());cache=json.load(gzip.open(T/'trajectories.json.gz','rt'))
# First step is identical across precision and horizon; they are not independent data.
# Drop designated unresolved Kaps/HIRES and unit replica; retain distinct starting regimes
# as repeats nested in physical RHS, never as new RHS families.
d={}
for row in cache['data']:
    r=dict(zip(cache['columns'],row));key=r['problem'];s=cases[key]
    if s.get('stress') or key=='HIRES early transient' or 'unit-scaled' in key:continue
    m=r['method'];a=d.setdefault((key,m,r['grid']),r['trunc_first']);assert a==r['trunc_first']
def nested(rows,levels):
    if not rows:return float('nan')
    if not levels:return st.mean(r[-1] for r in rows)
    tmp=defaultdict(list)
    for r in rows:tmp[r[levels[0]]].append(r)
    return st.mean(nested(rs,levels[1:]) for rs in tmp.values())
def sign(x):return (x>0)-(x<0)
def rnd(x):return float(f'{x:.9g}')
def compare(order,div):
    pools=defaultdict(list);actual=defaultdict(dict);err=[]
    for (key,m,i),v in d.items():
        if i!=div or scores[m]['order']!=order or key not in j[str(order)]['cases']:continue
        u=j[str(order)]['cases'][key]['principalErrorSquaredPerCoord'][m]**.5*(float(Fraction(cases[key]['base_h']))/div)**(order+1)
        actual[key][m]=rnd(v),rnd(u)
        if min(u,v)>0:err.append((cases[key]['model'],key,scores[m]['family'],abs(math.log2(u/v))))
    for key,us in actual.items():
        for m,n in itertools.combinations(us,2):
            f=tuple(sorted((scores[m]['family'],scores[n]['family'])))
            if f[0]==f[1]:continue
            a,b=us[m];c,e=us[n];true=sign(a-c)
            if not true:continue
            for label,res in [('jet',sign(b-e)),('relativeTrees',sign(scores[m]['relativeTreeLinf']-scores[n]['relativeTreeLinf'])),('chain',sign(scores[m]['chainError']-scores[n]['chainError']))]:
                pools[label].append((cases[key]['model'],key,f,(1+true*res)/2))
    return dict(physical_families=len(set(v[0] for v in pools['jet'])),cases=len(actual),nCaseMethod=sum(map(len,actual.values())),zeroPred=sum(b==0 for z in actual.values() for a,b in z.values()),weighted_pair_concordance={k:nested(v,(0,1,2)) for k,v in pools.items()},median_abs_log2_ratio=st.median(e[-1] for e in err),mean_hierarchical_abs_log2_ratio=nested(err,(0,1,2)))
if __name__=='__main__':
    for p in (5,6,7,8):
        for d0 in (1,2):print(p,d0,json.dumps(compare(p,d0),sort_keys=True))
