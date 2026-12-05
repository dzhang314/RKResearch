#!/usr/bin/env python3
"""No-fit pair comparisons, complete source/family units, no pseudo-counts."""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import combinations
import math,statistics,json,gzip
from reference import read,BASE
from models import load as cases,Q
CAT={s.id:s for s in cases()}
S=json.loads((BASE/'scores-frozen.json').read_text())
K={s.id:('kinetic physics' if s.id in ('planar-four-velocity-broadwell','driven-kinetic-fokker-planck')else s.domain)for s in CAT.values()}
PR=read(BASE/'principal.json.gz')['cases']
PRIORDOC=read(BASE/'principal.json.gz')
OBS={op:read(BASE/f'{op}-observations.json.gz')for op in ('local','global')}
ORDERS=(5,6,7,8)
PREC=(11,24,53)
TRUNCPRED=('relativeMax','relativeL2','conventionalL2','conventionalMax','chain')
def sign(x,y):
    if abs(x-y)<=1e-10*max(abs(x),abs(y),1e-300):return 0
    return 1 if x>y else -1

def pred(r,name):
    n=r['method'];s=S[n];q=r['bits'];fmt=s['formats'][str(q)]
    if name in s:return float(s[name])
    if name=='firstLeakage':
        # Compare grade first; at equal grade compare nonzero magnitude exactly.
        return (-fmt['grade'],float(Q(fmt['magnitude'])))
    if name=='K0':return fmt['K0']
    if 'regime'in r:
        z=PR[r['case']][str(r['regime'])]['methods'][n]['mesh'][str(r['divisor'])]
        if name in ('principal','twoGrade'):return z[name]
        return z['formats'][str(q)][name]
    raise KeyError(name)

def data(op,p,published,channel,case=None,q0=None,div=None,horizon=None):
    R=OBS[op];groups=defaultdict(dict)
    for rr in R['rows']:
        r=dict(zip(R['columns'],rr))
        n=r['method'];s=S[n]
        if p!=s['order']or(published and s['group']!='published'):continue
        if case and r['case']!=case:continue
        if q0 is not None and q0!=r['bits']:continue
        if div is not None and div!=r['divisor']:continue
        if horizon is not None and horizon!=r.get('horizon'):continue
        if channel=='trunc' and (r['bits']!=53 or r['floor']):continue
        key=(r['case'],r['bits'],r['divisor'],r.get('regime',r.get('horizon')))
        groups[key][n]=r
    return groups

def pair_rows(groups,channel,name):
    res=[]
    for key,g in groups.items():
        if len(g)<2:continue
        pairs=[(i,j)for i,j in combinations(sorted(g),2)if S[i]['family']!=S[j]['family']]
        fam=[tuple(sorted((S[i]['family'],S[j]['family'])))for i,j in pairs]
        cnt=Counter(fam)
        for (i,j),f in zip(pairs,fam):
            a,b=g[i][channel],g[j][channel];x,y=pred(g[i],name),pred(g[j],name)
            ab=sign(a,b);actualLog=math.log(a/b)if a>0 and b>0 else None
            if isinstance(x,tuple):
                pp=(1 if x[0]>y[0]else -1 if x[0]<y[0]else sign(x[1],y[1]))
                predictLog=math.log(x[1]/y[1])if x[0]==y[0] and x[1]>0 and y[1]>0 else None
            else:
                pp=sign(x,y)
                predictLog=math.log(x/y)if x>0 and y>0 else None
            res.append(dict(case=key[0],condition=key,pair=f,weight=1/(len(cnt)*cnt[f]),
                agreement=(1+ab*pp)/2 if ab else None,
                actualLog=actualLog,predictLog=predictLog))
    return res

def summarize(a,weighting='mechanism'):
    if not a:return {}
    cases={r['case']for r in a}
    cond=Counter({r['condition']:1 for r in a}.keys())
    bycase=Counter(x[0]for x in cond)
    bc=Counter(K[c]for c in cases)
    ber=lambda r:1/len(cases)if weighting=='mechanism'else 1/(len(bc)*bc[K[r['case']]])
    w=[ber(r)*r['weight']/bycase[r['case']]for r in a]
    z=[(a0,b)for a0,b in zip(a,w)if a0['agreement']is not None]
    rz=sum(b for a0,b in z);rank=sum(a0['agreement']*b for a0,b in z)/rz if rz else None
    valid=[(r,b)for r,b in zip(a,w)if r['actualLog']is not None]
    ev=[(r,b)for r,b in valid if r['predictLog']is not None]
    allw=sum(b for r,b in valid);cov=sum(b for r,b in ev)
    den=sum(b*r['actualLog']**2 for r,b in ev);err=sum(b*(r['actualLog']-r['predictLog'])**2 for r,b in ev)
    return dict(rank=rank,logR2=1-err/den if den else None,logCoverage=cov/allw if allw else None,
        pairs=len(a),rankCells=len(z),logCells=len(ev),baselineLogRMS=math.sqrt(den/cov)if cov else None)
def comparative(op,p,published,channel,names,div=None,horizon=None,q=None):
    d=data(op,p,published,channel,q0=q,div=div,horizon=horizon);ans={}
    for n in names:
        R=pair_rows(d,channel,n)
        a=summarize(R)
        a['domainBalanced']=summarize(R,'domain')
        by={}
        for z in sorted(CAT):by[z]=summarize([r for r in R if r['case']==z])
        a['perCase']=by
        a['leaveOneMechanismOut']={z:summarize([r for r in R if r['case']!=z])for z in sorted(CAT)}
        ans[n]=a
    return ans

def diagnostics():
    O={}
    for op in OBS:
        R=OBS[op];rows=[dict(zip(R['columns'],a))for a in R['rows']]
        O[op]=dict(rows=len(rows),referenceFloorHits=sum(a['floor']for a in rows),
                   failures=sum(len(r['failures'])for r in R['records'].values()),
                   physicalViolations=sum(len(r['physicalViolations'])for r in R['records'].values()),
                   truncMin=min(r['trunc']for r in rows),truncMax=max(r['trunc']for r in rows),
                   maximumHPRefinement=max(r['maxHighPrecisionRefinement']for r in R['records'].values()),
                   arithmeticDominance={})
        for p in ORDERS:
            for q in PREC:
                a=[r for r in rows if S[r['method']]['order']==p and r['bits']==q and S[r['method']]['group']=='published']
                co=[r['coeff']/r['arith']for r in a if r['arith']>0]
                O[op]['arithmeticDominance'][f'p{p}/{q}']=dict(
                  count=len(a),arithmeticExceedsTrunc=sum(r['arith']>r['trunc']for r in a)/len(a),
                  medianCoeffOverArithmetic=statistics.median(co)if co else None)
    O['global']['effectiveOrders']={}
    for p in ORDERS:
        R=OBS['global'];D=defaultdict(dict)
        for a in R['rows']:
            z=dict(zip(R['columns'],a));n=z['method']
            if S[n]['order']==p and z['bits']==53 and z['horizon']==8 and not z['floor']:
                D[(z['case'],n)][z['divisor']]=z['trunc']
        V={f'{k[0]}/{k[1]}':math.log2(x[1]/x[2])for k,x in D.items()if len(x)==2 and min(x.values())>0}
        O['global']['effectiveOrders'][str(p)]=dict(median=statistics.median(V.values()),min=min(V.values()),max=max(V.values()),rows=V)
    return O

def matched():
    names=('Dormand-Prince 65 (6)','Verner 65 (6)')
    out={}
    # Completely independent literature families; both have exact Taylor P7.
    for op in ('local','global'):
        R=OBS[op];r=[dict(zip(R['columns'],a))for a in R['rows']]
        b=[x for x in r if x['method']in names and x['bits']==53 and not x['floor']]
        grp=defaultdict(dict)
        for a in b:grp[(a['case'],a['divisor'],a.get('regime',a.get('horizon')))][a['method']]=a
        out[op]={}
        for name in (('relativeMax','conventionalL2','principal','twoGrade')if op=='local'else('relativeMax','conventionalL2')):
            Z=pair_rows(grp,'trunc',name);out[op][name]=summarize(Z)
            out[op][name]['perCase']={k:summarize([x for x in Z if x['case']==k])for k in CAT}
    return out
def context_check():
    R=OBS['local'];d={}
    for p in ORDERS:
        for q in PREC:
            a=[dict(zip(R['columns'],r))for r in R['rows']]
            a=[r for r in a if S[r['method']]['order']==p and S[r['method']]['group']=='published'and r['bits']==q]
            z=[r['arith']/pred(r,'contextArithmetic')for r in a if pred(r,'contextArithmetic')>0]
            d[f'{p}/{q}']=dict(median=statistics.median(z),meanSquare=math.sqrt(statistics.mean(x*x for x in z)))
    return d

def main():
    A={}
    for op in OBS:
        A[op]={}
        for p in ORDERS:
            A[op][str(p)]={}
            for pub in ((False,True)if op=='local'else(True,)):
                ts=TRUNCPRED+(('principal','twoGrade')if op=='local'else())
                ar=('K0','sumB')+(('contextArithmetic',)if op=='local'else())
                cf=('firstLeakage',)+ (('signedLeakageThroughThree',)if op=='local'else())
                opt=dict(trunc=comparative(op,p,pub,'trunc',ts),
                         coeff=comparative(op,p,pub,'coeff',cf),
                         arith=comparative(op,p,pub,'arith',ar))
                if op=='global':
                    opt['fineFinalTrunc']=comparative(op,p,pub,'trunc',ts,div=2,horizon=8)
                A[op][str(p)]['published'if pub else'all']=opt
    A['diagnostics']=diagnostics();A['matched']=matched();A['contextCalibration']=context_check()
    A['principalTaylorReplay']=PRIORDOC['maxTaylorCheck']
    A['geometry']={s:{reg:r['geometry']for reg,r in z.items()}for s,z in PR.items()}
    with gzip.GzipFile(BASE/'summary.json.gz','wb',mtime=0)as f:f.write(json.dumps(A,sort_keys=True,separators=(',',':'),allow_nan=False).encode())
    for op in ('local','global'):
        print('\n',op,'published')
        for p in ORDERS:
            d=A[op][str(p)]['published']
            print('p',p,[(chan,{k:(round(x['rank'],4)if x['rank']is not None else None,round(x['logR2'],4)if x['logR2']is not None else None,round(x['logCoverage'],4)if x['logCoverage']is not None else None)for k,x in d[chan].items()})for chan in ('trunc','coeff','arith')])
    print('Matched pair',A['matched'])
    print('Diagnostics',A['diagnostics']['local']['rows'],A['diagnostics']['global']['rows'])
if __name__=='__main__':main()
