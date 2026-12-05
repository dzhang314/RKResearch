"""Robustness check of RK empirical accuracy axes; read existing public aggregates, never regenerate solves.
Run: OPENBLAS_NUM_THREADS=1 python structural.py [--research-root /path/to/ai-generated/research]
Python >=3.10; numpy, scipy, gmpy2, mpmath; reference data and exact tableau constructors in sibling packets.
"""
import argparse,gzip,itertools,json,math
from collections import defaultdict,Counter
from fractions import Fraction as F
from pathlib import Path
import sys
import numpy as np
from scipy.stats import spearmanr
from functools import lru_cache

P=argparse.ArgumentParser()
P.add_argument('--research-root',type=Path,default=Path(__file__).resolve().parent.parent)
P.add_argument('--output',type=Path,default=None)
args=P.parse_args()
base=args.research_root
broad=base/'erk-accuracy-measures-domain-holdout'
first=base/'erk-accuracy-measures-first-comparison'
sys.path.insert(0,str(broad))
from broad_study import suite,controls,trees,weights,fac,sym
import systems as SYS
from holdout import methods as oldtabs,order as oldorder,profile
def canon(v):
    return float(f'{v:.9g}') if v is not None else np.nan
def finite(x):return np.asarray(x)[np.isfinite(x)]
def rel(z):return None if not np.isfinite(z) else float(z)
def ave(z):
    z=finite(z);return np.mean(z) if len(z) else np.nan
def median(z):
    z=finite(z);return np.median(z) if len(z) else np.nan
def sd(v):return np.std(v)
def family(m):
    # Keep base schemes with their compositions; embedded pairs and the two
    # extrapolation schedules each move together. The original 2,3,4,5
    # parameterized families cannot internally validate construction generality.
    if 'extrapolation' in m or 'geometric' in m:return 'Euler extrapolation'
    if m.startswith(('Heun','Midpoint','RK2')):return 'RK2 incl substepping'
    if m.startswith('RK3'):return 'three-stage RK3'
    if m.startswith('RK4'):return 'RK4 incl substepping'
    if m.startswith('ERK5'):return 'parametric ERK5'
    if m.startswith('SSP'):return 'SSPRK'
    for x in ('Bogacki-Shampine','Cash-Karp','Fehlberg','Dormand-Prince'):
        if m.startswith(x):return x
    raise KeyError(m)

linear=set(SYS.LINEAR)|{'reversible reaction'}
mechanism={}
def stratum(label,items):
    for x in items:
        if x in mechanism:raise ValueError(x)
        mechanism[x]=label
stratum('linear dissipative / coupled',['closed-loop servo','three-room heat network','reversible reaction','linearized integro-mode coupling'])
stratum('linear oscillator',['RLC series','elastic spring chain','semi-discrete wave'])
stratum('linear nonnormal cascade',['non-normal transport cascade'])
stratum('linear semidiscrete diffusion/transport',[s for s in linear if s.startswith('periodic')])
stratum('nonlinear scalar or invariant-line dynamics',['radiative cooling','diode voltage','bimolecular reaction','replicator competition'])
stratum('triangular kinematics / driven system',['time-forced heat','quadratic drag','gravitational vertical drag'])
stratum('nonlinear coupled oscillator',['radial damped rotor'])
D={a:b for a,b,*_ in SYS.specs}
assert set(mechanism)==set(D)
S=json.loads((broad/'broad-scores.json').read_text())
H=json.loads((first/'refined-scores.json').read_text())
A=json.loads(gzip.open(broad/'aggregates.json.gz','rt').read())
B=json.loads(gzip.open(first/'aggregates.json.gz','rt').read())
def exact(tab,p):
    T=trees(p+1);w=weights(tab);ch=()
    for _ in range(p):ch=(ch,)
    r={t:abs(w(t)*fac(t)-1) for t in T}
    e={t:(w(t)-F(1,fac(t)))/sym(t) for t in T}
    sc=defaultdict(F)
    for t,x in e.items():sc[profile(t)]+=x
    return dict(chain=float(r[ch]),branched=float(max(r[t] for t in T if t!=ch)),
                scalarJet=float(sum(abs(x) for x in sc.values())),
                treeL2=float(sum(x*x for x in e.values()))**.5,all=float(max(r.values())))
features=('chain','branched','all','scalarJet','treeL2')
# No high-order tree enumeration; the broad suite has inadequate p6-8 family coverage.
for m,(p,t) in list(suite.items()):
    if p in (2,3,4,5):
        S[m].update(exact(t,p))
        assert abs(S[m]['all']-S[m]['relativeTreeLinf'])<1e-10
for m,t in oldtabs.items():
    if oldorder(m) in (2,3,4,5):
        H[m].update(exact(t,oldorder(m)))

# Field names and keys: same ODE and mesh are one unit; do not count two
# precisions as two independent high-precision truncation observations.
E=defaultdict(dict)
for m,n,dom,h,bits,nstarts,stats in A['groups']:
    for block,idx in (('local',0),('global',2),('roundoff',4),('coeff',7),('arith',8)):
        mesh=(h,None) if block in ('local','global') else (h,bits)
        E[block,n,mesh][m]=canon(stats[idx][1])
old=defaultdict(dict)
for m,n,h,count,st in B['holdout']['groups']:
    for block,idx in [('local',0),('global',2)]:
        old[block,n,(h,None)][m]=canon(st[idx][1])
for m,n,h,count,st in B['local']['groups']:
    # Keep only cases where the previous independent reference refinement
    # is <= 1% of local defect; assessed on aggregate medians, not enclosures.
    err,bound=st[0][1],st[1][1]
    if bound<=.01*err:
        old['local_extra',n,(h,None)][m]=canon(st[2][1])
oldlin={'coupled scale','linear decay','linear growth','damped rotation','harmonic oscillator','nonnormal transient','stiff separated modes'}
broadp5=[m for m,(p,t) in suite.items() if p==5]
oldp5=[m for m,t in oldtabs.items() if oldorder(m)==5]
def corr(x,y):
    if len(x)<3 or len(set(x))<2 or len(set(y))<2:return np.nan
    return spearmanr(x,y).statistic
def profile_stats(data,score,methods,block,linset):
    rr={}
    for n in sorted({n for b,n,k in data if b==block}):
        per=defaultdict(list)
        for (b,nn,k),values in data.items():
            if b!=block or n!=nn:continue
            ms=[m for m in methods if m in values and np.isfinite(values[m])]
            if len(ms)<3:continue
            for f in features:
                per[f].append(corr([canon(score[m][f]) for m in ms],[values[m] for m in ms]))
        rr[n]={f:rel(ave(v)) for f,v in per.items()}
    return rr

# Equal method pairs or equal construction-family pairs. Drop observed ties
# (separately countable); predicted ties score 1/2. Do not pool different orders.
def pair_records(data,sc,methods,bl,f,linearset):
    ans=[]
    for (b,n,k),vals in sorted(data.items()):
        if b!=bl:continue
        scores={m:canon(sc[m][f if f!='adaptive' else ('chain' if n in linearset else 'all')]) for m in methods}
        for m,l in itertools.combinations(methods,2):
            if m not in vals or l not in vals:continue
            a,b=vals[m],vals[l];u,v=scores[m],scores[l]
            if not np.isfinite(a+b) or a==b:continue
            s1=np.sign(a-b);s2=np.sign(u-v)
            # For multiplicative magnitudes, zero scores can be asymptotically
            # exact while error at finite h is not. State positive coverage.
            loge=np.nan;baseline=np.nan
            if a>0 and b>0 and u>0 and v>0:
                ratio=math.log10(a/b);loge=abs(ratio-math.log10(u/v));baseline=abs(ratio)
            ans.append((n,m,l,float((1+s1*s2)/2),loge,baseline))
    return ans
def weighted(records,weight,scope='all',familybal=True,omitfam=None,omitdom=None,omitstr=None):
    # 1. Average meshes with the very same pair and ODE.
    # 2. Average method pairs within an unordered construction-family pair, then
    #    weight these pairs equally. Exclude within-family pairs by default.
    # 3. Average ODEs within stratum and strata equally (or weight systems equally).
    low=defaultdict(list)
    for n,m,l,c,loge,base0 in records:
        if scope=='linear' and n not in linear or scope=='nonlinear' and n in linear:continue
        fm,fl=family(m),family(l)
        if omitdom==D[n] or omitstr==mechanism[n] or (omitfam is not None and omitfam in (fm,fl)):continue
        if familybal and fm==fl:continue
        low[n,m,l].append((c,loge,base0,float(np.isfinite(loge))))
    middle=defaultdict(list)
    def colavg(v):return np.array([ave(t) for t in np.array(v).T])
    for (n,m,l),vals in low.items():
        ff=tuple(sorted([family(m),family(l)])) if familybal else (m,l)
        middle[n,ff].append(colavg(vals))
    byn=defaultdict(list)
    for (n,ff),vv in middle.items():byn[n].append(colavg(vv))
    gr=defaultdict(list)
    for n,vv in byn.items():
        key={'system':n,'domain':D[n],'structure':mechanism[n],'linear/nonlinear':('L' if n in linear else 'N')}[weight]
        gr[key].append(colavg(vv))
    return colavg([colavg(vv) for vv in gr.values()]) if gr else np.full(4,np.nan)
def convert(v):
    if isinstance(v,(list,tuple,np.ndarray)):return [convert(q) for q in v]
    if isinstance(v,dict):return {str(k):convert(q) for k,q in v.items()}
    if isinstance(v,(float,np.floating)):return rel(v)
    if isinstance(v,np.integer):return int(v)
    return v
def evaluate():
    out={'counts':{'systems':len(D),'linear':len(linear),'domains':len(set(D.values())),
                   'structures':len(set(mechanism.values())),'order5_methods':len(broadp5),'order5_families':len(set(map(family,broadp5)))},
         'structureLabels':mechanism,'familyLabels':{m:family(m) for m in S},'exactP5scores':{m:{f:S[m][f] for f in features} for m in broadp5}}
    out['initialP5systems']={bl:profile_stats(old,H,oldp5,bl,oldlin) for bl in ('global','local','local_extra')}
    out['broadP5systems']={bl:profile_stats(E,S,broadp5,bl,linear) for bl in ('global','local')}
    out['pairColumns']=['concordance','mean absolute log10 ratio error positive pairs only','equal-score baseline same positive pairs','positive coverage']
    pp={};sens={}
    for group,ms in [('all',broadp5),('new-only',[m for m in broadp5 if m not in controls])]:
      for bl in ('global','local'):
        key=group+'/'+bl;pp[key]={};sens[key]={}
        for f in features+('adaptive',):
          rec=pair_records(E,S,ms,bl,f,linear); pp[key][f]={};sens[key][f]={}
          for scope in ('linear','nonlinear','all'):
            pp[key][f][scope]={k:weighted(rec,k,scope) for k in ('system','domain','structure','linear/nonlinear')}
            fams=sorted(set(map(family,ms)));scopeDom={D[n] for n in D if scope=='all' or ((scope=='linear')==(n in linear))};scopeStr={mechanism[n] for n in D if scope=='all' or ((scope=='linear')==(n in linear))}
            sens[key][f][scope]={}
            for tag,labels,fn in [('dropFamily',fams,'omitfam'),('dropDomain',scopeDom,'omitdom'),('dropStructure',scopeStr,'omitstr')]:
              ss=[weighted(rec,'structure',scope,**{fn:r})[0] for r in sorted(labels)]
              finite_ss=finite(ss)
              sens[key][f][scope][tag]=[min(finite_ss),max(finite_ss)] if len(finite_ss) else None
    out['p5pairs']=pp;out['deleteOneRanges']=sens
    return out

# Family-held-out, domain-held-out bi-cross-validation. For each split, the
# stage-known order is a nuisance stratum. Fit rank transformation using only
# training methods in each order at that condition. Access to the held-out
# family's OTHER-domain performances and to OTHER families in held-out domain
# is required. This is matrix-completion validation, not cold-start prediction.
def bcv(bs,onlyorder=None,by='domain',new_only=False):
    ms=[m for m in S if S[m]['order'] in ((onlyorder,) if onlyorder else (2,3,4,5)) and (not new_only or m not in controls)]
    fam=np.array([family(m) for m in ms]);oo=np.array([S[m]['order'] for m in ms])
    fs=np.unique(fam)
    ns=sorted(D);cs=[(b,n) for b in bs for n in ns];G=np.array([D[n] if by=='domain' else mechanism[n] for b,n in cs])
    classes=np.unique(G)
    # complete compact dataset; 9sig median across starts.
    pars={(b,n):[v for (bb,nn,k),v in E.items() if bb==b and nn==n] for b,n in cs}
    maxr=4 if onlyorder else 6
    losing=[]
    for held in fs:
      tr=fam!=held;te=~tr
      if any(sum(tr&(oo==p))<2 for p in set(oo)):continue
      def rc(b,n):
        ys=[]
        for dd in pars[b,n]:
          a=np.array([dd[m] for m in ms])
          a[a<1e-32]=0 # previous packet's tiny reference noise
          z=np.empty(len(ms))
          for p in np.unique(oo):
            train=a[tr&(oo==p)];x=a[oo==p]
            z[oo==p]=((train[None,:]<x[:,None]).sum(1)+.5*(train[None,:]==x[:,None]).sum(1))/len(train)-.5
          ys.append(z)
        return np.mean(ys,axis=0)
      X=np.stack([rc(b,n) for b,n in cs],axis=1)
      # In a matrix with standardized columns, weighting each order the same,
      # each family within order the same and each method within family the
      # same prevents the parametric families dominating the learned basis.
      row=np.array([1/(sum(tr&(oo==p)&(fam==ff))*len(set(fam[tr&(oo==p)]))) for p,ff in zip(oo[tr],fam[tr])])**.5
      for target in classes:
        observed=G!=target;missing=~observed
        def colw(M):
          use=[c for c,v in zip(cs,M) if v];nblk=len(bs)
          labs=[D[n] if by=='domain' else mechanism[n] for b,n in use]
          return np.sqrt([1/(nblk*len(set(labs))*sum((bb==b and ll==lab) for (bb,nn),ll in zip(use,labs))) for (b,n),lab in zip(use,labs)])
        cw=colw(observed);wv=colw(missing)
        T=X[tr][:,observed]*row[:,None]*cw[None,:]
        left,sing,right=np.linalg.svd(T,full_matrices=False)
        # T+ = V diag(1/s) U^T; no ridge or tuning. Rows and columns weighted.
        Atest=X[te][:,observed]*cw[None,:]
        Btrain=X[tr][:,missing]*row[:,None]
        Y=X[te][:,missing];pred=np.zeros_like(Y)
        loss=[np.sum(((Y-pred)*wv[None,:])**2,axis=1)]
        for j in range(maxr):
          if j<len(sing) and sing[j]>1e-12*sing[0]:
            pred+=np.outer(Atest@right[j],left[:,j]@Btrain)/sing[j]
          loss.append(np.sum(((Y-pred)*wv[None,:])**2,axis=1))
        for p in set(oo[te]):
          a=np.array(loss)[:,oo[te]==p]
          losing.append((int(p),held,target,np.mean(a,axis=1)))
    if not losing:return {}
    def skill(items):
        # Balance strata with different numbers of method families.
        pp=sorted({p for p,ff,dd,L in items});q=np.mean([np.mean([L for po,_,_,L in items if po==p],axis=0) for p in pp],axis=0)
        return 1-q/q[0] if q[0]>0 else np.full_like(q,np.nan)
    main=skill(losing)
    ans={'families':len(fs),'methodCount':len(ms),'classes':len(classes),'folds':len(losing),'rank0_to_max_skill':main}
    if len(fs)>2:
        fi={f:skill([r for r in losing if r[1]!=f]) for f in fs}
        cl={c:skill([r for r in losing if r[2]!=c]) for c in classes}
        ans['dropOneFamilyRange']=[np.min(list(fi.values()),axis=0),np.max(list(fi.values()),axis=0)]
        ans['dropOneClassRange']=[np.min(list(cl.values()),axis=0),np.max(list(cl.values()),axis=0)]
        for k in range(1,maxr):
            ans['rankGain%d_to_%d'%(k,k+1)]={tag:[min(v[k+1]-v[k] for v in dic.values()),max(v[k+1]-v[k] for v in dic.values())] for tag,dic in [('deleteFamily',fi),('deleteClass',cl)]}
    return ans

def main():
    out=evaluate()
    out['bcv']={}
    for cols in [('local','global','arith','coeff','roundoff'),('global',)]:
      for order in (None,5):
       for group in ('domain','structure'):
        for new in (False,True):
          key='/'.join(['all-mechanisms' if len(cols)>1 else 'final-truncation','p5' if order else 'p2-5',group,'new' if new else 'all'])
          out['bcv'][key]=bcv(cols,order,group,new)
    ans=json.dumps(convert(out),indent=2,allow_nan=False)
    if args.output:args.output.write_text(ans+'\n')
    else:print(ans)
if __name__=='__main__':main()
