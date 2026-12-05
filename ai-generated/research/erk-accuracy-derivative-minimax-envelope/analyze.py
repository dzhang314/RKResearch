"""Hierarchical no-fit comparisons and sharp-envelope slack decomposition."""
from core import *
import numpy as np,collections,itertools
D=gzread(BASE/'panels.json.gz')
INTR=[(a+b,a,j)for a in ('conventional','raw','relative')for j,b in enumerate(('L1','L2','Linf'))]
ENV=('visibleConventionalL1','derivativeEnvelope','absoluteJet','treeTriangle')
KEYS=[n for n,a,j in INTR]+list(ENV)+['principalL1','principalL2']
def v(x):return -math.inf if x is None else x
def difference(a,b):
 if a is None and b is None:return 0.
 return v(a)-v(b)
def sgn(x):return 0 if abs(x)<=1e-12 else (1 if x>0 else -1)
def pair_weights(T,N,allow=False):
 p=[(a,b)for a,b in itertools.combinations(N,2)if allow or T[a]['pedigree']!=T[b]['pedigree']]
 keys={z:tuple(sorted(T[n]['pedigree']for n in z))for z in p}
 c=Counter(keys.values())
 return [(a,b,keys[(a,b)],1/(len(c)*c[keys[(a,b)]]))for a,b in p]
def mweights(M,N):
 c=Counter(M[m]['broad_domain']for m in N)
 return {m:1/(len(c)*c[M[m]['broad_domain']])for m in N}
def qtl(data):
 # Weighted discrete quantiles. Infinite gaps remain explicitly counted.
 r=[(x,w)for x,w in data if math.isfinite(x)]
 if not r:return None
 r.sort();a=np.cumsum([w for x,w in r]);a=a/a[-1]
 return [float(r[min(len(r)-1,int(np.searchsorted(a,q)))][0])for q in (.1,.5,.9)]
def report_metric(rows,k):
 tot=sum(r['w']for r in rows);ok=[r for r in rows if math.isfinite(r['actual'])and math.isfinite(r['score'][k])]
 if ok:
  err=sum(r['w']*(r['actual']-r['score'][k])**2 for r in ok);base=sum(r['w']*r['actual']**2 for r in ok);s=sum(r['w']for r in ok)
  R={'logRatioSkill':1-err/base if base else None,'log2RMSE':math.sqrt(err/s),'finitePairCount':len(ok),'finiteCoverage':s/tot}
 else:R={'logRatioSkill':None,'log2RMSE':None,'finitePairCount':0,'finiteCoverage':0.}
 non=[r for r in rows if sgn(r['actual'])];R['rankAccuracy']=sum(r['w']*(1+sgn(r['actual'])*sgn(r['score'][k]))/2 for r in non)/sum(r['w']for r in non)if non else None
 R['informativeRanks']=len(non);R['candidatePairs']=len(rows)
 return R
def sensitivity(rows):
 z={}
 for target in ('conventionalL2','relativeLinf','rawL1','derivativeEnvelope','treeTriangle'):
  V={}
  for exclusion,values in [('domain',sorted({r['domain']for r in rows})),('pedigree',sorted({v for r in rows for v in r['family']}))]:
   x=[]
   for o in values:
    q=[r for r in rows if (r['domain']!=o if exclusion=='domain'else o not in r['family'])]
    if not q:continue
    A=report_metric(q,'conventionalL1');B=report_metric(q,target)
    if A['logRatioSkill']is not None and B['logRatioSkill']is not None:x.append(A['logRatioSkill']-B['logRatioSkill'])
   V[exclusion]=[min(x),max(x)]if x else None
  z[target]=V
 return z
def pair_rows(T,M,Z,N,models,channel,steps=None,allow=False):
 S=Z['scores'];F={(a['model'],a['state'],a['method']):a for a in Z['rows']}
 O={(a['model'],a['state'],a['method'],a['step']):a for a in MOBS}
 pairs=pair_weights(T,N,allow);mw=mweights(M,models);rows=[]
 for m in models:
  nstate=len(M[m]['frozenStates'])
  for i in range(nstate):
   for a,b,p,pw in pairs:
    x,y=F[m,i,a],F[m,i,b];score={n:S[a][k][j]-S[b][k][j]for n,k,j in INTR}
    score.update({k:difference(x[k],y[k])for k in (*ENV,'principalL1','principalL2')})
    w=mw[m]*pw/nstate;dd=M[m]['broad_domain']
    if steps is None:
     rows.append(dict(score=score,actual=difference(x[channel],y[channel]),w=w,domain=dd,family=p))
    else:
     for step in steps:
      xx,yy=O[m,i,a,step],O[m,i,b,step]
      if xx[channel]is None or yy[channel]is None:continue
      rows.append(dict(score=score,actual=difference(xx[channel],yy[channel]),w=w/len(steps),domain=dd,family=p))
 return rows
def gaps(T,M,Z,N,models,allow):
 c=Counter(T[n]['pedigree']for n in N);w=mweights(M,models);rows=[]
 for r in Z['rows']:
  m,n=r['model'],r['method']
  if m not in models or n not in N:continue
  ww=w[m]/len(M[m]['frozenStates'])/(len(N)if allow else len(c)*c[T[n]['pedigree']])
  g={'operatorStructure':difference(r['derivativeEnvelope'],r['absoluteJet']),
    'withinTree':difference(r['absoluteJet'],r['treeTriangle']),
    'crossTree':difference(r['treeTriangle'],r['principalL1']),
    'wholeEnvelope':difference(r['derivativeEnvelope'],r['principalL1'])}
  # A zero-to-zero principal bound is a mathematical tie, not finite slack.
  rows.append((r,ww,g))
 out={'methodStateCount':len(rows),'principalZeros':sum(r['exactZero']for r,w,g in rows),
    'positiveEnvelopeZeroPrincipal':sum(r['exactZero']and r['derivativeEnvelope']is not None for r,w,g in rows),
    'envelopeZero':sum(r['derivativeEnvelope']is None for r,w,g in rows)}
 for k in ('operatorStructure','withinTree','crossTree','wholeEnvelope'):
  a=[(g[k],w)for r,w,g in rows if r['derivativeEnvelope']is not None]
  out[k]={'log2WeightedQuantiles':qtl(a),'infiniteGaps':sum(x==math.inf for x,w in a),
      'finiteCount':sum(math.isfinite(x)for x,w in a)}
 return out
def finite_diagnostic(T,M,Z,O):
 F={(a['model'],a['state'],a['method']):a for a in Z['rows']};v={}
 for j in sorted({r['step']for r in O}):
  B={'total':0,'principalBoundZeroActualPositive':0,'finiteBeyondPrincipalBound':0,'finiteActualToBoundLog2':[]}
  for r in O:
   if r['step']!=j or r['L1log2']is None:continue
   z=F[r['model'],r['state'],r['method']];B['total']+=1
   if z['derivativeEnvelope']is None:B['principalBoundZeroActualPositive']+=1;continue
   h=math.log2(float(Q(r['h'])));p=T[r['method']]['p'];a=r['L1log2']-z['derivativeEnvelope']-(p+1)*h
   B['finiteBeyondPrincipalBound']+=int(a>1e-12);B['finiteActualToBoundLog2'].append((a,1.))
  B['finiteActualToBoundLog2']=qtl(B['finiteActualToBoundLog2']);v[str(j)]=B
 return v
def optima_comparisons(T,M,Z,models):
 F={(a['model'],a['state'],a['method']):a for a in Z['rows']};mw=mweights(M,models)
 v={}
 for k in ('principalL1','principalL2','derivativeEnvelope','treeTriangle'):
  A={n:[]for n in T};wins=Counter();pairs=[]
  for m in models:
   for i in range(len(M[m]['frozenStates'])):
    N={n:F[m,i,n][k]for n in T};u=N['classical'];w=mw[m]/len(M[m]['frozenStates'])
    if any(n is None for n in N.values()):continue
    best=min(N.values());b=[n for n,x in N.items()if abs(x-best)<=1e-12]
    for n in b:wins[n]+=w/len(b)
    for n,x in N.items():A[n].append((x-u,w))
    pairs.append((N['conventional-L1']-N['conventional-L2'],w))
  v[k]={'meanRatioToClassical':{n:2**(sum(x*w for x,w in r)/sum(w for x,w in r))for n,r in A.items()if r},
         'weightedBestFraction':dict(wins),'L1OptVsL2OptLog2Q':qtl(pairs),'L1OptBetterFraction':sum(w for x,w in pairs if x<-1e-12)/sum(w for x,w in pairs)if pairs else None}
 return v
def main():
 global MOBS
 R={'accounting':{},'panels':{}}
 for name,P in D.items():
  Z=gzread(BASE/('bounds-'+name+'.json.gz'));T=P['tables'];M={m['id']:m for m in P['models']};MOBS=P['observations']
  R['accounting'][name]={k:Z[k]for k in ('exactEnvelopeChecks','exactOrderChecks')};R['accounting'][name]['finiteObservationsReused']=len(MOBS)
  A={};R['panels'][name]=A
  for mode in ('matched','uncorrected')if name=='matched-high'else ('all',):
   G0={};A[mode]=G0
   for p in sorted({z['p']for z in T.values()}):
    N=[n for n,z in T.items()if z['p']==p and (mode=='all'or z['kind']==mode)];Q0={};G0[str(p)]=Q0
    allow=name=='p4-optima'
    for label,models in [('discovery',P['discovery']),('holdout',P['holdout']),('all',list(M))]:
     # Autonomous affine controls can have exactly zero principal; keep
     # accounting there, but not in nonlinear ranking.
     Z0={};Q0[label]=Z0;Z0['gaps']=gaps(T,M,Z,N,models,allow)
     MM=[m for m in models if m!='ou-second-moment']
     Z0['pedigrees']=sorted({T[n]['pedigree']for n in N});Z0['methods']=N
     for ch in ('principalL1','principalL2','L1log2','L2log2'):
      if ch in ('L1log2','L2log2'):
       if not MOBS or (name=='embedded'and ch=='L1log2'):continue
       j=sorted({r['step']for r in MOBS});steps=[('all',j),('coarse',j[:1]),('fine',j[-1:])]
      else:steps=[('all',None)]
      K={};Z0[ch]=K
      for label0,s in steps:
       rows=pair_rows(T,M,Z,N,MM,ch,s,allow)
       if not rows:continue
       K[label0]={'metrics':{k:report_metric(rows,k)for k in KEYS},'sensitivityConventionalL1':sensitivity(rows)}
     if name=='p4-optima':Z0['optimaCompare']=optima_comparisons(T,M,Z,MM)
  if name=='matched-high':A['finiteStepNotBound']=finite_diagnostic(T,M,Z,MOBS)
 gzwrite(BASE/'summary.json.gz',R)
 print('accounting',R['accounting'])
 for name,A in R['panels'].items():
  for mode,B in A.items():
   if mode=='finiteStepNotBound':print('finite step diagnostic',B);continue
   for p,R0 in B.items():
    Z=R0['holdout'];g=Z['gaps'];print(name,mode,p,'gaps',[(k,g[k]['log2WeightedQuantiles'][1]if g[k]['log2WeightedQuantiles']else None)for k in ('operatorStructure','withinTree','crossTree','wholeEnvelope')],'zeros',g['principalZeros'])
    for ch in ('principalL1','principalL2','L1log2','L2log2'):
     if ch not in Z:continue
     q=Z[ch]['fine'if ch.endswith('log2')else 'all']['metrics']
     print(ch,{k:(round(v['logRatioSkill'],3)if v['logRatioSkill'] is not None else None,round(v['rankAccuracy'],3)if v['rankAccuracy'] is not None else None)for k,v in q.items()})
 if 'p4-optima'in R['panels']:print('p4 comparison',R['panels']['p4-optima']['all']['4']['holdout']['optimaCompare'])
if __name__=='__main__':main()
