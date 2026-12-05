#!/usr/bin/env python3
"""Long-time action/phase comparisons with exact periodic references."""
from prepare import BASE,Q
import json,gzip,math,statistics
from collections import defaultdict,Counter
from itertools import combinations
import mpmath as mp
mp.mp.dps=75
D=json.loads((BASE/'design.json').read_text());M=json.loads((BASE/'methods.json').read_text());V=json.loads((BASE/'modified.json').read_text())
IDS={v['index']:n for n,v in M.items()};P={s['code']:s for s in D['periodic']}
FLOOR=D['errorFloor']
def read(p):return json.load(gzip.open(p,'rt'))
def fq(x):
    q=Q(x);return mp.mpf(int(q.numerator))/int(q.denominator)
def sign(a,b):
    if abs(a-b)<=1e-10*max(abs(a),abs(b),1e-300):return 0
    return 1 if a>b else -1
def extrema(a):
    a=list(a);return dict(count=len(a),median=statistics.median(a)if a else None,
                         min=min(a)if a else None,max=max(a)if a else None)
def predicted(code,name,h,N):
    p=M[name]['order'];s=P[code];T=N*mp.mpf(s['period']);out=[]
    if code in (0,2):
        cc=V['radial'][str(code)][name];obs=[list(map(fq,cc[z]))for z in ('leadingObservable','nextObservable')]
        for (A,B),q in zip(obs,(p,p+1)):
            factor=h**q
            if code==0:out.append((factor*T*A,factor*(T*B+A*T*T/4),factor*T*B))
            else:out.append((factor*A*(-mp.expm1(-2*T))/2,factor*T*B,factor*T*B))
    else:
        pp=mp.mpf(V['period']);wp=mp.mpf(V['frequencyDerivative'])
        for (A,B,C),q in zip([list(map(mp.mpf,z))for z in V['pendulum'][name]],(p,p+1)):
            factor=h**q
            out.append((factor*N*A,factor*(N*B+wp*(pp*A*N*(N-1)/2+N*C)),factor*N*B))
    return out
def actual(code,x,y,wrap,T):
    if code==1:
        E=y*y/2+1-mp.cos(x)
        assert 0<E<2,(code,str(E))
        m=E/2;phi=mp.atan2(mp.sin(x/2),y/2);theta=2*mp.pi*wrap+mp.pi/(2*mp.ellipk(m))*mp.ellipf(phi,m)
        return E-mp.mpf(1)/2,theta-(mp.pi/(2*mp.ellipk(mp.mpf(1)/4)))*T
    I=x*x+y*y;theta=2*mp.pi*wrap+mp.atan2(y,x)
    if code==0:return I-1,theta-mp.mpf(3)/2*T
    return I-1,theta-mp.log(I)/2-T
def gather():
    out=[]
    for key,rr in read(BASE/'periodic.json.gz').items():
        bits=int(key.split('-')[3])
        for r in rr:
            if r[0]!='P':continue
            code,ii,grid,N=map(int,r[1:5]);x,y=map(mp.mpf,r[5:7]);wrap=int(r[7])
            h=fq(P[code]['exactDyadicSteps'][str(grid)]);T=N*grid*h;name=IDS[ii]
            act=actual(code,x,y,wrap,T);a,b=predicted(code,name,h,N)
            two=tuple(x+y for x,y in zip(a,b))
            out.append(dict(model=P[code]['id'],code=code,method=name,order=M[name]['order'],group=M[name]['group'],
                 bits=bits,grid=grid,cycles=N,actualTime=float(T),invariant=float(act[0]),phase=float(act[1]),peak=float(r[9]),
                 principal=list(map(float,a)),next=list(map(float,b)),two=list(map(float,two)),
                 small=abs(two[0])<=mp.mpf('.01') and abs(two[1])<=mp.mpf('.1')))
    return out
def precision_replay(R):
    a={(z['code'],z['method'],z['grid'],z['cycles']):z for z in R if z['bits']==64};d=[]
    for z in R:
        if z['bits']==64:continue
        r=a[z['code'],z['method'],z['grid'],z['cycles']]
        d.append(dict(model=z['model'],method=z['method'],grid=z['grid'],cycles=z['cycles'],
            invariantDifference=r['invariant']-z['invariant'],phaseDifference=r['phase']-z['phase'],
            quadInvariant=z['invariant'],quadPhase=z['phase']))
    return dict(records=len(d),maxInvariantDifference=max(abs(z['invariantDifference'])for z in d),
                maxPhaseDifference=max(abs(z['phaseDifference'])for z in d),rows=d)
def pred_stats(rows,key):
    j=0 if key=='invariant'else 1
    selects=[r for r in rows if abs(r[key])>FLOOR]
    out={}
    for nm in ('principal','two','noFeedback'):
        vals=[];cov=0;sig=0
        for r in selects:
            if key=='invariant'and nm=='noFeedback':continue
            z=r['two'][2]if nm=='noFeedback'else r[nm][j]
            if z==0:continue
            v=z/r[key];vals.append(abs(v-1));cov+=1;sig+=v>0
        out[nm]=dict(relativeError=extrema(vals),coverage=cov/len(selects)if selects else None,
                     directionFraction=sig/cov if cov else None)
    return dict(rows=len(rows),aboveFloor=len(selects),predictions=out)
def metrics(R,p,channel,pred,small=False,model=None,grid=None,cycles=None):
    J=0 if channel=='invariant'else 1
    cases=defaultdict(dict)
    for r in R:
        if r['bits']!=64 or r['order']!=p:continue
        if small and not r['small']:continue
        if model is not None and r['model']!=model:continue
        if grid is not None and r['grid']!=grid:continue
        if cycles is not None and r['cycles']!=cycles:continue
        if abs(r[channel])<=FLOOR:continue
        cases[(r['model'],r['grid'],r['cycles'])][r['method']]=r
    count=Counter(k[0]for k,g in cases.items()if len(g)>=2);W=WR=R0=E=SS=WT=0.;num=lognum=0
    for k,g in cases.items():
        # For p4 these are one deliberately controlled fixed-polynomial family:
        # do not imply all eight are independent formula pedigrees.
        pairs=[(a,b)for a,b in combinations(sorted(g),2)if p==4 or M[a]['family']!=M[b]['family']]
        if not pairs:continue
        fam=Counter(tuple(sorted((M[a]['family'],M[b]['family'])))for a,b in pairs)
        for a,b in pairs:
            y,z=abs(g[a][channel]),abs(g[b][channel])
            if pred in ('relativeMax','conventionalL2'):u,v=M[a][pred],M[b][pred]
            elif pred=='noFeedback':u,v=abs(g[a]['two'][2]),abs(g[b]['two'][2])
            else:u,v=abs(g[a][pred][J]),abs(g[b][pred][J])
            w=1/(len(count)*count[k[0]]*len(fam)*fam[tuple(sorted((M[a]['family'],M[b]['family'])))])
            ss=sign(y,z);tt=sign(u,v)
            if ss:WR+=w;R0+=w*(1+ss*tt)/2;num+=1
            WT+=w
            if u>0 and v>0:
                a0=math.log(y/z);a1=math.log(u/v);E+=w*(a0-a1)**2;SS+=w*a0*a0;W+=w;lognum+=1
    return dict(rank=R0/WR if WR else None,logR2=1-E/SS if SS else None,coverage=W/WT if WT else None,rankPairs=num,logPairs=lognum)
def analyze(R):
    d={}
    A=[r for r in R if r['bits']==64]
    for mod in P.values():
        s=mod['id'];d[s]={}
        for p in (4,5,6,7,8):
            r=[x for x in A if x['model']==s and x['order']==p];z={}
            for restrict in (False,True):
                w=[x for x in r if x['small']]if restrict else r
                z['small'if restrict else'all']={k:pred_stats(w,k)for k in ('invariant','phase')}
            d[s][str(p)]=z
    mm={}
    for p in (4,5,6,7,8):
        mm[str(p)]={}
        for ch in ('invariant','phase'):
            keys=['relativeMax','conventionalL2','principal','two']+(['noFeedback']if ch=='phase'else[])
            mm[str(p)][ch]={
                 'all':{n:metrics(A,p,ch,n)for n in keys},
                 'small':{n:metrics(A,p,ch,n,True)for n in keys},
                 'longFine':{n:metrics(A,p,ch,n,grid=128,cycles=256)for n in keys}}
    # Sensitivity to excluding the few errors near the observed precision-
    # replay scale: the declared primary floor is unchanged.
    global FLOOR
    oldfloor=FLOOR;FLOOR=1e-14
    sens={str(p):{ch:{n:metrics(A,p,ch,n,True)for n in ('relativeMax','two')}for ch in ('invariant','phase')}for p in (4,5,6,7,8)}
    FLOOR=oldfloor
    return dict(models=d,pairSkill=mm,precisionReplay=precision_replay(R),precisionFloorSensitivity=sens,
                representative256by64=[r for r in A if r['cycles']==256 and r['grid']==64])
if __name__=='__main__':
    R=gather();A=analyze(R)
    with gzip.GzipFile(BASE/'periodic-predictions.json.gz','wb',mtime=0)as f:f.write(json.dumps(R,separators=(',',':'),allow_nan=False).encode())
    (BASE/'periodic-summary.json').write_text(json.dumps(A,sort_keys=True,indent=1,allow_nan=False)+'\n')
    for p,z in A['pairSkill'].items():print('p',p,[(k,{n:(x['rank'],x['logR2'],x['coverage'])for n,x in v['small'].items()})for k,v in z.items()])
    print('precision',A['precisionReplay']['maxInvariantDifference'],A['precisionReplay']['maxPhaseDifference'])
