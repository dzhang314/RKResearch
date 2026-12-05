#!/usr/bin/env python3
"""Balanced, paired comparison of the eight prior ERK4 optimizers."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict,Counter
from itertools import combinations
import math,statistics as st,json,gzip
B=Path(__file__).resolve().parent
NAMES=('classical','three-eighths','relative-lex','relative-L1','relative-L2','conventional-lex','conventional-L1','conventional-L2')
T=json.loads((B/'tables.json').read_text())['methods']
def mean(v):return st.mean(v) if v else None
def geo(v):return math.exp(st.mean(v))if v else None
def summarize_models(cases,metric,div=None,baseline='classical',invariants=False):
    # All methods share each model/state/mesh. Model-level log ratios then
    # equal models and equal domains (both, never count states as new ODEs).
    rr={};wins=Counter();informative=0;miss=0
    for name,z in cases.items():
        pool=defaultdict(dict)
        for r in z['rows']:
            if div is not None and r['div']!=div:continue
            val=metric(r)
            if val is None or not math.isfinite(val)or val<=0:
                miss+=1;continue
            pool[(r['state'],r['div'])][r['method']]=val
        # restrict to common complete paired cells; exact zero/floor kept in
        # separate counts, no arbitrary pseudo-positive error
        valid=[t for t in pool.values()if len(t)==len(NAMES)]
        if not valid:continue
        row={n:st.mean(math.log(t[n]/t[baseline])for t in valid)for n in NAMES}
        if max(row.values())-min(row.values())>1e-9:
            informative+=1
            best=min(row.values())
            winners=[n for n in NAMES if row[n]-best<=1e-9]
            for n in winners:wins[n]+=1/len(winners)
        rr[name]=(z['domain'],row)
    report={}
    for n in NAMES:
        v=[row[n]for k,(d,row)in rr.items()]
        dg=defaultdict(list)
        for d,row in rr.values():dg[d].append(row[n])
        report[n]=dict(geoModel=geo(v),geoDomain=geo([st.mean(x)for x in dg.values()]),medianRatio=math.exp(st.median(v)) if v else None,
                      betterThanClassical=sum(x<-1e-9 for x in v),worseThanClassical=sum(x>1e-9 for x in v),tied=sum(abs(x)<=1e-9 for x in v),bestModels=wins[n])
    return dict(models=len(rr),informativeModels=informative,omittedCells=miss,methods=report,modelRatios={n:{k:math.exp(v)for k,v in row.items()}for n,(_,row)in rr.items()})
def metric_scores():
    out={}
    for m,data in T.items():
        a=list(map(F,data['residuals']));e=list(map(F,data['errors']))
        out[m]={'relative-lex':tuple(sorted(map(abs,a),reverse=True)),
                'relative-L1':sum(map(abs,a)),'relative-L2':sum(x*x for x in a),
                'conventional-lex':tuple(sorted(map(abs,e),reverse=True)),
                'conventional-L1':sum(map(abs,e)),'conventional-L2':sum(x*x for x in e)}
    return out
def sign(x,y,tol=0.):
    if isinstance(x,tuple):return (x>y)-(x<y)
    if x>y+tol:return 1
    if y>x+tol:return -1
    return 0
def rank_prediction(cases,div):
    scores=metric_scores();allm={};mag=[];zeros=0;ties=0
    for n,z in cases.items():
        cases2=defaultdict(dict)
        for r in z['rows']:
            if r['div']==div and not r['ref_floor']:cases2[r['state']][r['method']]=r
        rs=defaultdict(list);logs=[];count=0
        for state,pool in cases2.items():
            for m,r in pool.items():
                if r['principal']>0 and r['trunc']>0:logs.append(abs(math.log2(r['principal']/r['trunc'])))
                else:zeros+=1
            for a,b in combinations(pool,2):
                p,q=pool[a],pool[b]
                s=sign(p['trunc'],q['trunc'],1e-9*max(p['trunc'],q['trunc']))
                if not s:ties+=1;continue
                for metric in scores[a]:
                    rs[metric].append((1+s*sign(scores[a][metric],scores[b][metric]))/2)
                rs['principal'].append((1+s*sign(p['principal'],q['principal'],1e-12*max(p['principal'],q['principal'])))/2)
                count+=1
        if logs:mag.append(st.median(logs))
        if count:allm[n]=(z['domain'],{k:st.mean(v)for k,v in rs.items()},count)
    out={}
    for metric in [*next(iter(scores.values())),'principal']:
        dg=defaultdict(list);v=[]
        for d,z,c in allm.values():v.append(z[metric]);dg[d].append(z[metric])
        out[metric]=[mean(v),mean([st.mean(x)for x in dg.values()])]
    return {'div':div,'informativeModels':len(allm),'pairs':sum(c for d,z,c in allm.values()),'ties':ties,'zeroPredictions':zeros,'medianModelMedianAbsoluteLog2PredActual':st.median(mag),'rankModelDomain':out}
def obsmetric(r):
    q=r['invariants']
    return math.sqrt(st.mean(x*x for x in q))if q else None
def print_report(tag,r):
    print(tag,'models',r['models'],'informative',r['informativeModels'],'omitted cells',r['omittedCells'])
    for n,q in r['methods'].items():
        print(' ',n,'geo model/domain',*(round(q[k],5)if q[k]is not None else None for k in ('geoModel','geoDomain')),'median',round(q['medianRatio'],5)if q['medianRatio']is not None else None,'better/worse/ties',q['betterThanClassical'],q['worseThanClassical'],q['tied'],'best',round(q['bestModels'],2))
def main():
    d=json.load(gzip.open(B/'local-results.json.gz','rt'));out={}
    print('Reference checks, max degree/mesh difference',max(x[2]for z in d.values()for x in z['refs']),'DOP853 agreement',max(x[3]for z in d.values()for x in z['refs']),'grade5 Taylor contraction gap',max(x[5]for z in d.values()for x in z['refs']),'high precision replay gap',max(z['max_precision_disagreement']for z in d.values()))
    for div in (1,2,None):
        r=summarize_models(d,lambda x:x['trunc']if not x['ref_floor']else None,div=div)
        out[f'trunc_{div}']=r;print_report('TRUNC /div '+str(div),r)
    for div in (1,2):
        k=rank_prediction(d,div);out[f'principal_{div}']=k;print('PRINCIPAL',k)
    for q in ('11','24','53'):
        for i,key in enumerate(('coefficient','initial','arithmetic','total')):
            metric=lambda x:x['rounded'][q][i]if x['rounded'][q]is not None else None
            r=summarize_models(d,metric);out[f'{key}_{q}']=r;print_report(key.upper()+' '+q,r)
    inv={n:z for n,z in d.items()if n!='rayleigh-gradient-sphere' and any(x['invariants']for x in z['rows'])}
    k=summarize_models(inv,obsmetric,div=2);out['quadratic_invariants']=k;print_report('GLOBAL QUADRATIC INVARIANT LOCAL DRIFT fine step',k)
    # Conditional sphere-only model separate.
    k=summarize_models({n:z for n,z in d.items()if n=='rayleigh-gradient-sphere'},obsmetric,div=2);out['sphere_constraint']=k;print_report('SPHERE CONSTRAINT local drift separate',k)
    (B/'local-summary.json').write_text(json.dumps(out,separators=(',',':'),sort_keys=True)+'\n')
if __name__=='__main__':main()
