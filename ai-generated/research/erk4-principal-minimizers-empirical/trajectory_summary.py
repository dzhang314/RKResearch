#!/usr/bin/env python3
"""Nested equal-model trajectory comparison; old grids and horizons only."""
from pathlib import Path
import json,gzip,math,statistics as st
from collections import defaultdict,Counter
from itertools import combinations
from summarize import NAMES,metric_scores,sign
H=Path(__file__).resolve().parent
D=json.load(gzip.open(H/'trajectory-results.json.gz','rt'))
def summarize(key,precision=None,horizon=None,div=None,invariance=False):
    values=defaultdict(list);modelDomain={};counts=0;ties=0;om=0;winners=Counter();rs=defaultdict(list);scores=metric_scores()
    for reg,z in D.items():
        model=z['model'];modelDomain[model]=z['domain'];hh=sorted({r['horizon']for r in z['rows']});by=defaultdict(dict)
        for r in z['rows']:
            if div is not None and r['div']!=div:continue
            if horizon=='short' and r['horizon']!=hh[0]:continue
            if horizon=='long' and r['horizon']!=hh[-1]:continue
            if invariance:
                inv=r['invariants'];v=math.sqrt(st.mean(x*x for x in inv))if inv else None
            elif precision is None:v=r.get(key)
            else:v=r['rounded'].get(str(precision),{}).get(key)
            if v is None or v<=0:om+=1;continue
            by[(r['div'],r['horizon'])][r['method']]=v
        cells=[p for p in by.values()if len(p)==len(NAMES)]
        if not cells:continue
        counts+=len(cells)
        values[model].append({n:st.mean(math.log(p[n]/p['classical'])for p in cells)for n in NAMES})
        if precision is None and not invariance:
            for p in cells:
                for a,b in combinations(p,2):
                    v=sign(p[a],p[b],1e-9*max(p[a],p[b]))
                    if not v:ties+=1;continue
                    for t in scores[a]:
                        z1=sign(scores[a][t],scores[b][t]);rs[(model,t)].append((1+v*z1)/2)
    vals={m:{n:st.mean(z[n]for z in a)for n in NAMES}for m,a in values.items()}
    informative=0
    for m,z in vals.items():
        if max(z.values())-min(z.values())<=1e-9:continue
        informative+=1;opt=min(z.values());win=[n for n in NAMES if z[n]-opt<=1e-9]
        for n in win:winners[n]+=1/len(win)
    out={}
    for n in NAMES:
        vs=[z[n]for z in vals.values()];g=defaultdict(list)
        for m,z in vals.items():g[modelDomain[m]].append(z[n])
        out[n]={'geoModel':math.exp(st.mean(vs)),'geoDomain':math.exp(st.mean(st.mean(v)for v in g.values())),
                 'medianRatio':math.exp(st.median(vs)),'bestModels':winners[n],'betterThanClassical':sum(x<-1e-9 for x in vs),'worseThanClassical':sum(x>1e-9 for x in vs)}
    ranks={t:st.mean(st.mean(a)for (m,k),a in rs.items()if k==t)for t in next(iter(scores.values())) if any(k==t for m,k in rs)}
    return {'models':len(vals),'informative':informative,'pairedCells':counts,'omittedRows':om,'methods':out,'ranks':ranks,
            'ratiosByModel':{m:{n:math.exp(x)for n,x in z.items()}for m,z in vals.items()}}
def print_report(name,s):
    print(name,'models',s['models'],'informative',s['informative'],'cells',s['pairedCells'],'omitted',s['omittedRows'])
    for n,z in s['methods'].items():
        print(' ',n,'geo model/domain',round(z['geoModel'],6),round(z['geoDomain'],6),'median',round(z['medianRatio'],6),'better/worse',z['betterThanClassical'],z['worseThanClassical'],'best',z['bestModels'])
    if s['ranks']:print(' ranks',s['ranks'])
def main():
    out={}
    for h in ('short','long',None):
        for metric in ('truncFinal','truncPeak'):
            r=summarize(metric,horizon=h);key=metric+'_'+str(h);out[key]=r;print_report(key,r)
    for q in (11,24,53):
        for metric in ('coefficientFinal','arithmeticFinal','totalFinal'):
            r=summarize(metric,q,horizon='long');key=metric+'_'+str(q);out[key]=r;print_report(key,r)
    r=summarize('',horizon='long',invariance=True);out['invariance']=r;print_report('Kepler/rigid body invariant long endpoint',r)
    (H/'trajectory-summary.json').write_text(json.dumps(out,separators=(',',':'),sort_keys=True)+'\n')
if __name__=='__main__':main()
