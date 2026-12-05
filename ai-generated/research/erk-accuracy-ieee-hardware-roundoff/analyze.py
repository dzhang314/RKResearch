#!/usr/bin/env python3
"""No-fit implementation-conditioned RMS score comparisons and IEEE observations.

Do not count formats, states, step sizes, methods from the same pedigree,
or implementation variants as independent application structures.
"""
from common import *
import numpy as np,gzip,itertools,collections,sys,argparse
from collections import Counter,defaultdict
def read(p):
    with gzip.open(p,'rt')as f:return json.load(f)
SCORES=['staticK0','relative','binade','binadeSterbenz']
CH=['arithmeticIncrement','arithmeticState','arithmeticPlusCoefficientIncrement','arithmeticPlusCoefficientState']
def qt(x,w=None):
    x=np.asarray(x,float)
    if w is None:w=np.ones(len(x))
    w=np.asarray(w,float);ok=np.isfinite(x)&(w>0)
    if not np.any(ok):return None
    x,w=x[ok],w[ok];idx=np.argsort(x);x,w=x[idx],w[idx];a=np.cumsum(w)/np.sum(w)
    return [float(x[min(len(x)-1,np.searchsorted(a,q))])for q in (.1,.5,.9)]
def wm(mids):
    cnt=Counter(MOD[m]['broad_domain']for m in mids)
    return {m:1/len(cnt)/cnt[MOD[m]['broad_domain']]for m in mids}
def wf(names):
    cc=Counter(METHODS[n]['family']for n in names)
    return {n:1/len(cc)/cc[METHODS[n]['family']]for n in names}
def wp(names):
    prs=[(a,b)for a,b in itertools.combinations(names,2)if METHODS[a]['family']!=METHODS[b]['family']]
    key=lambda z:tuple(sorted(METHODS[n]['family']for n in z))
    cc=Counter(key(p)for p in prs)
    return [(a,b,1/len(cc)/cc[key((a,b))])for a,b in prs]if cc else []
def skill(Y,P,W):
    Y,P,W=map(lambda x:np.asarray(x,float),(Y,P,W))
    # Positive errors/scores are required for logs. Coverage is reported.
    ok=np.isfinite(Y)&np.isfinite(P);ww=W[ok];y,p=Y[ok],P[ok]
    den=np.dot(ww,y*y);err=np.dot(ww,(y-p)**2)
    a=abs(y)>1e-11;rw=ww[a];ys,ps=y[a],p[a]
    return {'logRatioSkill':float(1-err/den)if den>0 else None,
        'rank':float(np.dot(rw,(1+np.sign(ys)*np.sign(ps))/2)/rw.sum())if rw.sum()>0 else None,
        'coverage':float(ww.sum()/W.sum())if W.sum() else None,
        'logRatioRMSE':float(math.sqrt(err/ww.sum()))if ww.sum() else None,
        'positiveWeight':float(ww.sum())}
def lg(v):return math.log(v)if v>0 and math.isfinite(v)else float('nan')
def logratio(a,b):return lg(a)-lg(b)
def pred(cell,k,c,half=None):
    z=cell if half is None else cell['halves'][half]
    if k==0:return z['staticRMS']if c==0 else float('nan')
    return z['predictedRMS'][k-1][c]
def act(cell,c,half=None):
    z=cell if half is None else cell['halves'][half]
    return z['channels'][c]['rms']
def make_panel(L,N,M,formats,steps,policies,ch):
    ww=wm(M);pairs=wp(N)
    A=defaultdict(list);B=defaultdict(list);ratio=defaultdict(list);W=defaultdict(list);w0=[]
    for q,m,h,p in itertools.product(formats,M,steps,policies):
        cs={n:L[q,m,n,h]['policies'][p]for n in N}
        for n,n2,w in pairs:
            a,b=cs[n],cs[n2];e=logratio(act(a,ch),act(b,ch));w*=ww[m]/len(formats)/len(steps)/len(policies)
            w0.append(w)
            for k,s in enumerate(SCORES):
                if ch==1 and k==0:continue
                A[s].append(e);B[s].append(logratio(pred(a,k,ch),pred(b,k,ch)));W[s].append(w)
            A['splitHalf'].append(logratio(act(a,ch,0),act(b,ch,0)))
            B['splitHalf'].append(logratio(act(a,ch,1),act(b,ch,1)));W['splitHalf'].append(w)
        for n,w in wf(N).items():
            z=cs[n];w*=ww[m]/len(formats)/len(steps)/len(policies)
            for k,s in enumerate(SCORES):
                if ch==1 and k==0:continue
                a,b=act(z,ch),pred(z,k,ch)
                ratio[s].append(a/b if b>0 else float('nan'));ratio[s+'weight'].append(w)
    out={s:skill(A[s],B[s],W[s])for s in A}
    for s in SCORES:
        if s not in out:continue
        out[s]['actualOverPredictedQ10MedianQ90']=qt(ratio[s],ratio[s+'weight'])
    return out
def fma_panel(L,N,M,formats,steps):
    ww=wm(M);wn=wf(N)
    ans={}
    for pol in (1,2,3):
        O={};W=[];R=defaultdict(list);V=defaultdict(lambda:np.zeros(3));bit=defaultdict(float)
        Y=defaultdict(list);P=defaultdict(list);PW=defaultdict(list);flips=defaultdict(float)
        coeff_vs=defaultdict(list);bias=defaultdict(list)
        for q,m,h,n in itertools.product(formats,M,steps,N):
            cc=L[q,m,n,h];a,b=cc['policies'][0],cc['policies'][pol]
            w=ww[m]*wn[n]/len(formats)/len(steps);W.append(w)
            for c,s in enumerate(CH):
                r0,r1=act(a,c),act(b,c);z=r1/r0 if r0>0 else float('nan');R[s].append(z)
                V[s]+=w*np.array(b['compareSeparate'][c],float)/cc['N']
                bias[s].append(b['channels'][c]['bias']/r1 if r1 else float('nan'))
                if c<2:
                    k=cc['coefficient'][c]['rms']
                    coeff_vs[s].append(k/r1 if r1 else float('nan'))
                    bit[s]+=w*b['bitChange'][c]/cc['N']
                    d1=r1-r0;d2=act(b,c+2)-act(a,c+2)
                    if d1*d2<0 and abs(d1)>1e-12*max(r0,r1)and abs(d2)>1e-12*max(act(a,c+2),act(b,c+2)):flips[s]+=w
                    for j,t in enumerate(SCORES):
                        if c==1 and j==0:continue
                        key=s+'/'+t;Y[key].append(logratio(r1,r0));P[key].append(logratio(pred(b,j,c),pred(a,j,c)));PW[key].append(w)
        for s in CH:
            z=np.array(R[s]);w=np.array(W);ok=np.isfinite(z)
            O[s]={'rmsFusedOverSeparateQ10MedianQ90':qt(z,w),
                  'cellImprovedTieWorsened':[float(np.sum(w[ok&k]))for k in (z<1-1e-12,abs(z-1)<=1e-12,z>1+1e-12)],
                  'stateImprovedTieWorsened':V[s].tolist(),
                  'biasOverRMSQ10MedianQ90':qt(bias[s],w)}
            if s in coeff_vs:
                z2=np.array(coeff_vs[s]);O[s].update(coefficientOverArithmeticQ10MedianQ90=qt(z2,w),
                coefficientRMSExceedsArithmetic=float(np.sum(w[z2>1])),bitChanges=bit[s],
                oppositeFMAEffectAfterCoefficientRounding=flips[s])
        O['predictionOfImplementationRatio']={k:skill(Y[k],P[k],PW[k])for k in Y}
        ans[str(pol)]=O
    return ans
def format_scale(L,N,M,steps,policies=(0,1,2,3)):
    w=wm(M);v=wf(N);ans={}
    for c in range(4):
        R=[];W=[]
        for m,n,h,p in itertools.product(M,N,steps,policies):
            a=act(L[32,m,n,h]['policies'][p],c);b=act(L[64,m,n,h]['policies'][p],c)
            R.append(b/a if a>0 else float('nan'));W.append(w[m]*v[n]/len(steps)/len(policies))
        ans[CH[c]]={'binary64OverBinary32DividedBy2^-29':qt(R,W),'coverage':float(sum(z for r,z in zip(R,W)if math.isfinite(r))/sum(W))}
    return ans
def global_panel():
    o={};Qd={}
    for fmt in FORMATS:
        z=read(BASE/f'global{fmt}-cells.json.gz')
        Z={(x['model'],x['method'],x['state'],x['N']):x for x in z['cells']};Qd[fmt]=Z
        C={}
        keys=list(Z);models=D['globalDesign']['modelIDs'];methods=D['globalDesign']['methods'];w=wm(models);wn=wf(methods)
        for N in D['globalDesign']['steps']:
            R=[]
            for k,x in Z.items():
                if k[-1]!=N:continue
                E=np.linalg.norm(np.array(x['channels']),axis=2);coef=np.linalg.norm(np.array(x['coefficient']),axis=1);R.append((k,E,coef,w[k[0]]*wn[k[1]]/2))
            ww=np.array([x[-1]for x in R]);e=np.array([x[1]for x in R]);c=np.array([x[2]for x in R])
            ans={}
            for pol in (0,1):
                v=e[:,pol,1];a=e[:,0,1];total=e[:,pol,3]
                ratio=np.divide(v,a,out=np.full_like(v,np.nan),where=a>0);cr=np.divide(c[:,1],v,out=np.full_like(v,np.nan),where=v>0)
                ans[str(pol)]={'stateErrorOverUQ10MedianQ90':qt(v,ww),'fusedOverSeparateFinalQ10MedianQ90':qt(ratio,ww),
                    'coefficientOverArithmeticQ10MedianQ90':qt(cr,ww),
                    'coefficientDominates':float(np.sum(ww[cr>1])),
                    'totalOverUQ10MedianQ90':qt(total,ww),
                    'stateImprovedTieWorsened':[float(np.sum(ww[j]))for j in (v<a*(1-1e-12),abs(v-a)<=a*1e-12,v>a*(1+1e-12))]}
            C[str(N)]=ans
        # N scaling relative to 16 steps; same actual h*T and same state/input.
        growth={}
        for pol in (0,1):
            R=[];W=[];nonmon=0;non=0
            for m,n,st,N in keys:
                if N!=16:continue
                u=[float(np.linalg.norm(Z[m,n,st,M]['channels'][pol][1]))for M in (16,64,256)]
                weight=w[m]*wn[n]/2
                if u[0]>0:R.append(u[2]/u[0]);W.append(weight)
                nonmon+=weight*(u[1]<u[0]or u[2]<u[1]);non+=weight
            growth[str(pol)]={'error256Over16Q10MedianQ90':qt(R,W),'nonmonotoneFraction':nonmon/non}
        o[str(fmt)]={'bySteps':C,'growth':growth,'replay':z['report']}
    # Precision scaling of total arithmetic endpoint error at fixed N.
    R=[];W=[];ww=wm(D['globalDesign']['modelIDs']);wn=wf(D['globalDesign']['methods'])
    for k,x in Qd[32].items():
        a=np.linalg.norm(x['channels'][0][1]);b=np.linalg.norm(Qd[64][k]['channels'][0][1])
        if a>0:R.append(b/a);W.append(ww[k[0]]*wn[k[1]]/6)
    o['normalizedBinary64OverBinary32Separate']=qt(R,W)
    return o
def main():
    a=argparse.ArgumentParser();a.add_argument('--partial',action='store_true');a.add_argument('--compact',action='store_true');args=a.parse_args()
    local={};reports={};available=[]
    for fmt in FORMATS:
        p=BASE/f'{"compact"if args.compact else "local"}{fmt}-cells.json.gz'
        if not p.exists() and not args.partial:p=BASE/f'compact{fmt}-cells.json.gz'
        if p.exists():z=read(p);reports[str(fmt)]=z['report'];rows=z['cells']
        elif args.partial:
            rows=[]
            for f in sorted(BASE.glob(f'local{fmt}-chunk*.json.gz')):rows+=read(f)['cells']
        else:raise FileNotFoundError(p)
        for c in rows:local[(fmt,c['model'],c['method'],c['step'])]=c
        available.append({x['model']for x in rows})
    M=[m['id']for m in MODELS if m['id']in set.intersection(*available)]
    N={p:[n for n,v in METHODS.items()if v['order']==p]for p in sorted({v['order']for v in METHODS.values()})}
    assert M or args.partial
    R={'models':M,'methodCountByOrder':{p:len(n)for p,n in N.items()},'localReplay':reports,
       'global':global_panel(),'byOrder':{},'partial':args.partial}
    for p,n in N.items():
        if not M:break
        z={}
        for name,ms in [('all',M),('atlas',[m for m in M if MOD[m]['block']=='atlas']),('external',[m for m in M if MOD[m]['block']=='external'])]:
            if not ms:continue
            o={'increment':{},'storedState':{}}
            for ch,s in ((0,'increment'),(1,'storedState')):
                for pp in range(4):
                    o[s][str(pp)]=make_panel(local,n,ms,[32,64],range(4),[pp],ch)
            z[name]=o
        z['implementationEffects']={}
        for label,hs in [('all',range(4)),('dyadic',(0,2)),('nonpowerH',(1,3)),('base',(0,1)),('small',(2,3))]:
            z['implementationEffects'][label]=fma_panel(local,n,M,[32,64],hs)
        z['precisionScaling']=format_scale(local,n,M,range(4))
        R['byOrder'][str(p)]=z
    if M:
        n=N[5];R['p5Sensitivity']={}
        for q,hs in itertools.product([32,64],[(0,1),(2,3)]):
            R['p5Sensitivity'][f'{q}/{hs[0]}']=make_panel(local,n,M,[q],hs,[0],0)
        domains=sorted(set(MOD[m]['broad_domain']for m in M))
        if len(domains)>1:
            R['p5LeaveDomainOut']={}
            for d in domains:
                mm=[m for m in M if MOD[m]['broad_domain']!=d]
                R['p5LeaveDomainOut'][d]={str(p):make_panel(local,n,mm,[32,64],range(4),[p],0)for p in (0,1)}
    name='partial-summary.json.gz'if args.partial else 'summary.json.gz'
    with gzip.GzipFile(BASE/name,'wb',mtime=0)as f:f.write(json.dumps(R,separators=(',',':'),sort_keys=True,allow_nan=False).encode())
    print('local models',len(M),flush=True)
    for p,z in R['byOrder'].items():
        print('p',p)
        for s,v in z['all']['increment'].items():
            print(' p'+s,{k:(round(x['logRatioSkill'],4)if x['logRatioSkill']is not None else None,round(x['rank'],4)if x['rank']is not None else None)for k,x in v.items()})
        ii=z['implementationEffects']['all']['1']['arithmeticIncrement']
        print(' fused sums / separate',ii['rmsFusedOverSeparateQ10MedianQ90'],'cell',ii['cellImprovedTieWorsened'],'state',ii['stateImprovedTieWorsened'],'coefficient/arith',ii['coefficientOverArithmeticQ10MedianQ90'])
        print(' normalized 64/32',z['precisionScaling']['arithmeticIncrement']['binary64OverBinary32DividedBy2^-29'])
    for q in ('32','64'):
        z=R['global'][q];print('global',q,z['growth'])
if __name__=='__main__':main()
