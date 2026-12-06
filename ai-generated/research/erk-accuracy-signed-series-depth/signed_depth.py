#!/usr/bin/env python3
"""Frozen signed-series depth study: no new formulations, method or fit."""
from pathlib import Path
from itertools import combinations
from collections import defaultdict
import argparse,json,math,statistics,sys,importlib.util,time
# prior analytic holdout on PYTHONPATH
import analytic_program as AP
import analytic_run as AR
from analytic_program import Q,G,ctx,arb,arb_series,cv,ep,fc
DEPTH=6;MAXP=12;BASE=Path(__file__).resolve().parent

def load_module(name,path):
    s=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
class PolynomialProgram:
    def __init__(self,m,MP):
        self.p=MP.Program(m);self.key=m['id'];self.d=m['dimension'];self.ball=self.p.evaluator(cv)
    def true_series(self,t,y,h,n):
        return tuple(tuple(cv(v)for v in row)for row in self.p.series(t,y,h,n,Q))

def nrm2_bounds(v):
    # Exact rational squared RMS lower and upper bounds for a box.
    lo=Q(0);hi=Q(0)
    for z in v:
        a=abs(z);lo+=max(Q(0),ep(a.lower()))**2;hi+=ep(a.upper())**2
    return lo/len(v),hi/len(v)
def flsqrt(x):return float(G.sqrt(G.mpfr(x)))
def center(v):return flsqrt(sum(ep(x.mid())**2 for x in v)/len(v))
def interval(a,r):return cv(a-r).union(cv(a+r))
def radius(rec):return Q(rec['radiusUpper']if 'radiusUpper'in rec else rec['certificate']['radiusUpper'])

def observe(P,m,refs,S,T):
    ctx.prec=448;H=Q(m['h']);rr={(v['state'],v['div']):v for v in refs['local']}
    records=[];checks=0;minSep=math.inf;maxPredictionRadius=0.
    with G.context(precision=320):
        for i,ss in enumerate(m['states']):
            y=tuple(map(Q,ss));trueSeries=P.true_series(Q(0),y,Q(1),MAXP+DEPTH)
            for name,meta in S.items():
                p=meta['order'];N=p+DEPTH;ctx.cap=N+1;T0=AR.bt(T[name]['intervals'])
                Y=tuple(arb_series([cv(x)],prec=N+1)for x in y);h=arb_series([0,1],prec=N+1)
                Z=AR.ball_step(P,T0,Y,h,arb(0));R=[tuple(fc(z,n)-w[n]for z,w in zip(Z,trueSeries))for n in range(1,N+1)]
                ok=sum(a.contains(0)for row in R[:p]for a in row);assert ok==p*len(y);checks+=ok
                for div in (1,2,4):
                    hh=H/div;ref=rr[i,div];r=radius(ref);truth=tuple(Q(v)-a for v,a in zip(ref['endpoint'],y))
                    actual=tuple(a-interval(b,r)for a,b in zip(AR.ball_step(P,T0,tuple(map(cv,y)),cv(hh),arb(0)),truth))
                    tlo,thi=nrm2_bounds(actual);assert tlo>0
                    true=center(actual);minSep=min(minSep,flsqrt(tlo)/float(r))
                    terms=[tuple(cv(hh)**(p+d)*z for z in R[p+d-1])for d in range(1,DEPTH+1)]
                    tnorm=[center(v)for v in terms]
                    acc=tuple(arb(0)for _ in y);results=[]
                    for d,x in enumerate(terms,1):
                        acc=tuple(a+b for a,b in zip(acc,x));pred=center(acc);plo,phi=nrm2_bounds(acc)
                        assert plo>0,(P.key,name,i,div,d,'unresolved partial sum')
                        maxPredictionRadius=max(maxPredictionRadius,float((phi-plo)/plo))
                        a,b=nrm2_bounds(tuple(u-v for u,v in zip(actual,acc)))
                        item=dict(prediction=pred,relativeVectorError=center(tuple(u-v for u,v in zip(actual,acc)))/true,
                          relativeVectorLower=flsqrt(a/thi),relativeVectorUpper=flsqrt(b/tlo),cancellation=pred/sum(tnorm[:d]))
                        if d<DEPTH:
                            nlo,nhi=nrm2_bounds(terms[d])
                            item['nextRatio']=tnorm[d]/pred
                            # Check conservative ratio bounds, no assumption on unseen remainder.
                            item['nextRatioLower']=flsqrt(nlo/phi);item['nextRatioUpper']=flsqrt(nhi/plo)
                            item['certifiedSmallNextButLargeTail']=bool(10000*nhi<plo and 100*a>thi)
                        results.append(item)
                    records.append(dict(method=name,state=i,div=div,truth=true,depths=results))
            print(P.key,'state',i,'records',len(records),flush=True)
    return dict(id=P.key,observations=records,signedLowerComponentsChecked=checks,minTruthToReferenceRadius=minSep,maxRelativePredictionIntervalWidth=maxPredictionRadius)

def stats(xs):
    if not xs:return None
    v=sorted(xs)
    def q(p):
        k=(len(v)-1)*p;i=int(k);return v[i]+(k-i)*(v[min(i+1,len(v)-1)]-v[i])
    return dict(n=len(v),min=v[0],median=q(.5),p90=q(.9),p99=q(.99),max=v[-1])
def sign(x):return (x>0)-(x<0)
def ratio_scores(blocks,S,p,d):
    buckets=defaultdict(list)
    for b in blocks:
        cases=defaultdict(list)
        for r in b['observations']:
            if S[r['method']]['order']==p:cases[r['state'],r['div']].append(r)
        for z in cases.values():
            for r,s in combinations(z,2):
                f,g=S[r['method']]['family'],S[s['method']]['family']
                if f==g:continue
                a=math.log2(r['truth']/s['truth']);v=math.log2(r['depths'][d-1]['prediction']/s['depths'][d-1]['prediction'])
                truthSign=sign(r['truth']-s['truth']);predSign=sign(r['depths'][d-1]['prediction']-s['depths'][d-1]['prediction'])
                rk=(.5 if not predSign else float(predSign==truthSign))if truthSign else None
                buckets[b['id'],tuple(sorted((f,g)))].append((a,v,rk))
    by=defaultdict(list)
    for (b,_),v in buckets.items():
        by[b].append((statistics.mean((a-z)**2 for a,z,_ in v),statistics.mean(a*a for a,z,_ in v),
                      statistics.mean(r for a,z,r in v if r is not None)if any(r is not None for a,z,r in v)else None))
    model={}
    for k,v in by.items():
        s=statistics.mean(x[0]for x in v);q=statistics.mean(x[1]for x in v);r=[x[2]for x in v if x[2]is not None]
        model[k]=dict(sse=s,den=q,skill=1-s/q if q else None,rank=statistics.mean(r)if r else None)
    s=statistics.mean(v['sse']for v in model.values());q=statistics.mean(v['den']for v in model.values());rk=[v['rank']for v in model.values()if v['rank']is not None]
    return dict(skill=1-s/q if q else None,rank=statistics.mean(rk)if rk else None,perModel=model)
def summarize(blocks,S):
    orders=sorted({m['order']for m in S.values()});ans={}
    for p in orders:
        rows=[(b['id'],r)for b in blocks for r in b['observations']if S[r['method']]['order']==p];depths=[]
        for d in range(1,DEPTH+1):
            a=[(k,r,r['depths'][d-1])for k,r in rows];worst=max(a,key=lambda a:a[2]['relativeVectorUpper'])
            # Nested rows, not independent statistical samples.
            v=dict(depth=d,ratios=ratio_scores(blocks,S,p,d),relativeVectorError=stats([z['relativeVectorUpper']for k,r,z in a]),
              cancellation=stats([z['cancellation']for k,r,z in a]),worst=dict(model=worst[0],method=worst[1]['method'],state=worst[1]['state'],div=worst[1]['div'],**worst[2]))
            if d<DEPTH:
                # Next-term heuristic is not a rigorous upper bound. Quantify its failures.
                ratios=[z['relativeVectorUpper']/z['nextRatio']for k,r,z in a if z['nextRatio']>0]
                v['actualTailToNextTerm']=stats(ratios)
                v['certifiedSmallNextButLargeTail']=sum(z['certifiedSmallNextButLargeTail']for k,r,z in a)
            depths.append(v)
        ans[str(p)]=depths
    return dict(orders=ans,coverage=dict(formulations=len(blocks),observations=sum(len(b['observations'])for b in blocks),
      signedLowerComponents=sum(b['signedLowerComponentsChecked']for b in blocks),minTruthToReferenceRadius=min(b['minTruthToReferenceRadius']for b in blocks),
      maxRelativePredictionIntervalWidth=max(b['maxRelativePredictionIntervalWidth']for b in blocks),rawSHA256=AR.digest(blocks)))
def compact(s):
    out={}
    for p,rows in s['orders'].items():
        out[p]=[{**r,'ratios':{k:v for k,v in r['ratios'].items()if k!='perModel'}}for r in rows]
    return dict(orders=out,coverage=s['coverage'])
def main():
    a=argparse.ArgumentParser();a.add_argument('--source',required=True,type=Path);a.add_argument('--write',action='store_true');a.add_argument('--ids',nargs='*');args=a.parse_args()
    root=args.source.resolve();old=root/'erk-accuracy-memory-electrodiffusion-holdout';ana=root/'erk-accuracy-analytic-nonpolynomial-holdout';tr=root/'erk-accuracy-transport-chart-holdout'
    S={m['id']:m for m in AP.read(old/'methods.json')};T={m['id']:m for m in AP.read(old/'format-tables.json.gz')};MP=load_module('memory_polynomial_program',old/'program.py')
    TM=load_module('transport_models',tr/'transport_models.py');prev=AP.field
    tc=[m for m in TM.generate()if m['primary']];keys={m['id']for m in tc};AP.field=lambda k,t,y,o:TM.field(k,t,y,o)if k in keys else prev(k,t,y,o)
    groups=[(AP.read(old/'catalog.json'),AP.read(old/'references.json.gz'),lambda m:PolynomialProgram(m,MP)),
            (AP.read(ana/'catalog.json'),AP.read(ana/'references.json.gz'),AP.Program)]
    # Reconstruct actual certified transport references if not retained publicly.
    transportRefs=[AP.refs_one(m)for m in tc]
    groups.append((tc,transportRefs,AP.Program));blocks=[]
    for M,R,prog in groups:
        R={r['id']:r for r in R}
        for m in M:
            if args.ids and m['id']not in args.ids:continue
            start=time.monotonic();blocks.append(observe(prog(m),m,R[m['id']],S,T));print(m['id'],'seconds',round(time.monotonic()-start,2),flush=True)
    s=summarize(blocks,S)
    if args.write:AP.dump(BASE/'observations.json.gz',blocks);AP.dump(BASE/'summary.json.gz',s)
    print('RESULT',json.dumps(compact(s),separators=(',',':'),allow_nan=False),flush=True)
if __name__=='__main__':main()
