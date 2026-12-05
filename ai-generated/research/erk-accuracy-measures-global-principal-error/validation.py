#!/usr/bin/env python3
"""Global principal coefficient vs independently computed exact-arithmetic RK trajectory error."""
from pathlib import Path
from fractions import Fraction
from collections import defaultdict
import sys,json,gzip,math,itertools,statistics
import numpy as np
HERE=Path(__file__).resolve().parent
def nested(rows,depth):
    if not rows:return None
    if depth==0:return statistics.mean(r[-1] for r in rows)
    d=defaultdict(list)
    for r in rows:d[r[0]].append(r[1:])
    return statistics.mean(nested(v,depth-1) for v in d.values())
def sign(x):return (x>0)-(x<0)
def main(base):
    ref=json.loads((HERE/'global-results.json').read_text())
    cases={s['key']:s for s in json.loads((base/'cases.json').read_text())};sm=json.loads((base/'scores.json').read_text())
    jetpath=next((B/'jet-fingerprints.json' for B in [HERE.parent/'finite-step',HERE.parent/'erk-accuracy-measures-linear-remainder-and-branch-geometry'] if (B/'jet-fingerprints.json').exists()),None)
    local=json.loads(jetpath.read_text()) if jetpath else None
    tr=json.load(gzip.open(base/'trajectories.json.gz','rt'));seen={};out={}
    for row in tr['data']:
        x=dict(zip(tr['columns'],row));key=x['problem'];s=cases[key]
        if s.get('stress') or key=='HIRES early transient' or 'unit-scaled' in key or key not in ref:continue
        u=(key,x['method'],x['grid'],x['horizon']);v=x['trunc_final']
        assert seen.setdefault(u,v)==v
    for p in (5,6,7,8):
        for div in (1,2):
            rows=defaultdict(dict);errors=[];unresolved=zero=0
            for (key,m,d,T),a in seen.items():
                if d!=div or sm[m]['order']!=p:continue
                sp=cases[key];h=float(Fraction(sp['base_h']))/div
                horizon='short' if T==sp['times'][0] else 'long';rec=ref[key][horizon]['orders'][str(p)]
                v,u,c=rec['principal_global_per_method'][m];e=v*h**p
                if v==0:zero+=1
                # For magnitude accuracy, do not pretend a result below the
                # independent interpolation disagreement is well resolved.
                if v>8*u and min(e,a)>0:errors.append((sp['model'],key,horizon,sm[m]['family'],abs(math.log2(e/a))))
                else:unresolved+=1
                lp=local[str(p)]['cases'][key]['principalErrorSquaredPerCoord'][m]**.5 if local and key in local[str(p)]['cases'] else None
                rows[key,horizon][m]=(a,e,lp)
            pools=defaultdict(list)
            for (key,hor),d in rows.items():
                for m,n in itertools.combinations(d,2):
                    fm,fn=sm[m]['family'],sm[n]['family']
                    if fm==fn:continue
                    u,v,l=d[m];a,b,x=d[n];s=sign(float(f'{u:.10g}')-float(f'{a:.10g}'))
                    if not s:continue
                    preds={'globalJet':sign(float(f'{v:.10g}')-float(f'{b:.10g}')),
                           'relativeTrees':sign(sm[m]['relativeTreeLinf']-sm[n]['relativeTreeLinf']),
                           'chain':sign(sm[m]['chainError']-sm[n]['chainError'])}
                    if l is not None and x is not None:preds['initialJet']=sign(float(f'{l:.10g}')-float(f'{x:.10g}'))
                    for q,z in preds.items():pools[q].append((cases[key]['model'],key,hor,tuple(sorted((fm,fn))),(1+s*z)/2))
            rec={'physical_families':len(set(x[0]for x in pools['globalJet'])),'case_horizons':len(rows),
                 'eligible_magnitudes':len(errors),'zeroPred':zero,'unresolved_magnitudes':unresolved,
                 'median_abs_log2_ratio':statistics.median(x[-1]for x in errors),
                 'hierarchical_mean_abs_log2':nested(errors,4),'pair_counts':{k:len(v)for k,v in pools.items()},
                 'weighted_pair_concordance':{q:nested(v,4)for q,v in pools.items()}}
            out[f'{p}|{div}']=rec;print(p,div,json.dumps(rec,sort_keys=True),flush=True)
    (HERE/'comparison.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n')
if __name__=='__main__':main(Path(sys.argv[1]).resolve())
