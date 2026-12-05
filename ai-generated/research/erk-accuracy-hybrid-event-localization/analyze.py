#!/usr/bin/env python3
"""Frozen event-gain and timing comparisons, no pooling unlike physical units."""
from pathlib import Path
from itertools import combinations
from collections import defaultdict,Counter
import json,gzip,math,statistics
from run import BASE,ALGS,FLOOR,trees,fac,sym,read,Q
M=json.loads((BASE/'frozen-methods.json').read_text())
D=read(BASE/'local.json.gz');GLOB=read(BASE/'global.json.gz')
L=[dict(zip(D['columns'],r))for r in D['rows']]
G=[dict(zip(GLOB['columns'],r))for r in GLOB['rows']]
def pub(r,minp=5):return M[r['method']]['group']=='published'and M[r['method']]['order']>=minp
def med(a):
    z=list(a);return statistics.median(z)if z else None
def extremes(z):
    z=list(z)
    return dict(count=len(z),median=med(z),min=min(z)if z else None,max=max(z)if z else None)
def sign(x,y):
    if abs(x-y)<=1e-10*max(abs(x),abs(y),1e-300):return 0
    return 1 if x>y else -1

def local_summary():
    out={}
    for s,e in sorted({(r['model'],r['event'])for r in L}):
        c=[r for r in L if r['model']==s and r['event']==e and pub(r)]
        q={}
        for pol in ALGS:
            z=[r for r in c if r['policy']==pol]
            D=defaultdict(dict)
            for r in z:D[(r['method'],r['phase'])][r['level']]=abs(r['timeError'])
            sl=[math.log2(v[2]/v[3])for v in D.values()if min(v[2],v[3])>FLOOR]
            z=[r for r in z if r['level']==3];w=[abs(r['timeError'])for r in z]
            q[pol]=dict(finestAbsoluteTimeError=extremes(w),finestFloorFraction=sum(v<=FLOOR for v in w)/len(w),
                lastTwoMeshTimingOrders=extremes(sl),rhsCalls=extremes(r['rhsCalls']for r in z),
                rootCalls=extremes(r['rootCalls']for r in z),
                finestPostResetError=extremes(r['postRMS']for r in z))
            if pol in ('linear','hermite'):
                key='linearLeading'if pol=='linear'else 'hermiteLeading'
                u=[r[key]/r['timeError']for r in z if abs(r['timeError'])>FLOOR and r[key]]
                q[pol]['leadingFormulaRelativeError']=extremes(abs(x-1)for x in u)
                q[pol]['leadingFormulaDirectionFraction']=sum(x>0 for x in u)/len(u)if u else None
            if pol=='re-step':
                q[pol]['timingPredictions']={}
                for p in (5,6,7,8):
                    w=[r for r in z if M[r['method']]['order']==p and abs(r['timeError'])>FLOOR]
                    aa={}
                    for key in ('principalTime','twoGradeTime'):
                        y=[r[key]/r['timeError']for r in w if r[key]]
                        aa[key]=dict(relativeError=extremes(abs(x-1)for x in y),
                                directionFraction=sum(x>0 for x in y)/len(y)if y else None,
                                coverage=len(y)/len(w)if w else None)
                    q[pol]['timingPredictions'][str(p)]=aa
                D=defaultdict(dict)
                for r in c:
                    if r['policy']==pol:D[(r['method'],r['phase'])][r['level']]=abs(r['timeError'])
                ords={}
                for p in (5,6,7,8):
                    ords[str(p)]=extremes(math.log2(v[2]/v[3])for (m,ph),v in D.items()
                               if M[m]['order']==p and min(v[2],v[3])>FLOOR)
                q[pol]['timingOrdersByMethodOrder']=ords
        out[s+'/'+e]=q
    a=[r for r in L if r['model']=='bouncing-ball'and r['policy']=='linear']
    exactBall=max(abs(r['timeError']-r['exactBallChord'])for r in a)
    return dict(transitions=out,exactBallChordMaximumDifference=exactBall)

def static(n,name):
    r=M[n];p=r['order'];a=list(map(Q,r['conventional'][0]))
    if name=='conventionalL2':return math.sqrt(float(sum(x*x for x in a)))
    w=[a0*fac(t)*sym(t)for a0,t in zip(a,trees(p+1))]
    if name=='relativeMax':return float(max(map(abs,w)))
    if name=='chain':
        j=next(i for i,t in enumerate(trees(p+1))if fac(t)==math.factorial(p+1))
        return float(abs(w[j]))
    raise KeyError(name)
def comparison(p,key,case=None,pair=None):
    # Use re-step only: linear/cubic local event interpolation intentionally
    # dominates the method's own high-order truncation on most transitions.
    D=defaultdict(dict)
    for r in L:
        n=r['method']
        if r['policy']!='re-step'or not pub(r,2)or M[n]['order']!=p:continue
        if case and r['model']!=case:continue
        if pair and n not in pair:continue
        if abs(r['timeError'])<=FLOOR:continue
        D[(r['model'],r['event'],r['level'],r['phase'])][n]=r
    C=Counter(k[0]for k,v in D.items()if len(v)>=2)
    # Within a model, additionally balance transition kind.
    Ce=Counter((k[0],k[1])for k,v in D.items()if len(v)>=2)
    ne=Counter(a for a,b in Ce)
    W=WR=R=SS=EE=WT=0.;logcount=rankcount=0;zcount=0
    for k,d in D.items():
        P=[(a,b)for a,b in combinations(sorted(d),2)if M[a]['family']!=M[b]['family']]
        if not P:continue
        f=Counter(tuple(sorted((M[a]['family'],M[b]['family'])))for a,b in P)
        for a,b in P:
            y,z=abs(d[a]['timeError']),abs(d[b]['timeError'])
            u,v=(abs(d[a][key]),abs(d[b][key]))if key in ('principalTime','twoGradeTime')else(static(a,key),static(b,key))
            w=1/(len(C)*ne[k[0]]*Ce[(k[0],k[1])]*len(f)*f[tuple(sorted((M[a]['family'],M[b]['family'])))])
            sg=sign(y,z);sv=sign(u,v)
            if sg:WR+=w;R+=w*(1+sg*sv)/2;rankcount+=1
            else:zcount+=1
            Y=math.log(y/z);WT+=w
            if u>0 and v>0:
                P0=math.log(u/v);SS+=w*Y*Y;EE+=w*(Y-P0)**2;W+=w;logcount+=1
    return dict(rank=R/WR if WR else None,logR2=1-EE/SS if SS else None,
                logCoverage=W/WT if WT else None,rankCells=rankcount,logCells=logcount,
                truthTies=zcount,baselineLogRMS=(SS/W)**.5 if W else None)
def matched_pair():
    z={}
    for a,b,p in [('Classical RK4','Three-eighths RK4',4),('Dormand-Prince 65 (6)','Verner 65 (6)',6)]:
        y=defaultdict(dict)
        for r in L:
            if r['model']=='conical-tank-refill'and r['policy']=='re-step'and r['method']in (a,b):
                y[(r['level'],r['phase'])][r['method']]=abs(r['timeError'])
        ratios=[v[a]/v[b]for v in y.values()if min(v.values())>FLOOR]
        z[a+' / '+b]=dict(ratio=extremes(ratios),fractionFirstBetter=sum(x<1 for x in ratios)/len(ratios),
             predictors={k:comparison(p,k,'conical-tank-refill',(a,b))for k in
                         ('relativeMax','conventionalL2','chain','principalTime','twoGradeTime')})
    return z

def global_summary():
    out={}
    for s in sorted({r['model']for r in G}):
        d={}
        for pol in ALGS:
            allr=[r for r in G if r['model']==s and r['policy']==pol]
            r=[r for r in allr if r['level']==3 and pub(r)]
            d[pol]=dict(count=len(allr),wrongEvents=sum(a['events']!=a['expectedEvents']for a in allr),
                         wrongFinalMode=sum(not a['modeCorrect']for a in allr),
                         unmatchedOrWrong=sum(a['events']!=a['expectedEvents']or not a['modeCorrect']for a in allr),
                         finestFinalError=extremes(a['finalRMS']for a in r),
                         finestTimingRMS=extremes(a['eventRMS']for a in r if a['eventRMS']is not None),
                         finestRHSCalls=extremes(a['rhsCalls']for a in r),
                         finestRootCalls=extremes(a['rootCalls']for a in r))
            d[pol]['representatives']={a['method']:{k:a[k]for k in ('finalRMS','eventRMS','rhsCalls','rootCalls')}for a in allr if a['level']==3 and a['method']in ('Classical RK4','Dormand-Prince 5','Dormand-Prince 65 (6)','Verner 8')}
        out[s]=d
    return dict(models=out,wrongEventsOrFinalMode=sum(r['events']!=r['expectedEvents']or not r['modeCorrect']for r in G),
                maximumPrecisionDifference=max(v[-1]for r in GLOB['receipts'].values()for v in r['precisionReplay']))

def main():
    keys=('relativeMax','conventionalL2','chain','principalTime','twoGradeTime')
    a=dict(local=local_summary(),globalResults=global_summary(),
           comparison={str(p):{k:comparison(p,k)for k in keys}for p in (4,5,6,7,8)},
           tankComparison={str(p):{k:comparison(p,k,'conical-tank-refill')for k in keys}for p in (4,5,6,7,8)},
           matched=matched_pair(),counts=dict(localRows=len(L),globalRows=len(G),
                 localFailures=sum(len(x['failures'])for x in D['receipts'].values()),
                 globalFailures=sum(len(x['failures'])for x in GLOB['receipts'].values())))
    (BASE/'summary.json').write_text(json.dumps(a,sort_keys=True,indent=1,allow_nan=False)+'\n')
    for n,z in a['local']['transitions'].items():
        print(n,[(k,v['finestAbsoluteTimeError']['median'],v['lastTwoMeshTimingOrders']['median'])for k,v in z.items()])
    print('exact chord max diff',a['local']['exactBallChordMaximumDifference'])
    for n,r in a['globalResults']['models'].items():
        print(n,[(k,z['unmatchedOrWrong'],z['finestFinalError']['median'],z['finestRHSCalls']['median'])for k,z in r.items()])
    print('signed predictions',a['comparison']);print('tank',a['tankComparison']);print('matched',a['matched'])
if __name__=='__main__':main()
