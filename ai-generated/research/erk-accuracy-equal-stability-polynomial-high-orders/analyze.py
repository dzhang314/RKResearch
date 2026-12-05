#!/usr/bin/env python3
"""Equal-R exact-flow comparisons; separate signed prediction and finite precision."""
from core import *
from jets import coefficients
import numpy as np,itertools,collections
DES=json.loads((BASE/'design.json').read_text());TABS=gzread(BASE/'tableaux.json.gz');M=json.loads((BASE/'models.json').read_text())
MID={m['id']:m for m in M};QPS=(24,53,113)
PROFILE={v['name']:v for v in json.loads((BASE/'profile-summary.json').read_text())}
SC=['relativeMax','relativeL2','conventionalL1','conventionalL2','conventionalLinf','branchedL2']
def log(x):return math.log2(x)if x is not None and x>0 else -math.inf
def safe(x):return float(x)if math.isfinite(x)else None
def logsum(x):
 a=max(x);return a+math.log2(sum(2**(v-a)for v in x)) if math.isfinite(a)else a
def rms(x):return (logsum([2*v for v in x])-math.log2(len(x)))/2
def quant(x):
 y=[a for a in x if a is not None and math.isfinite(a)]
 return [float(v)for v in np.quantile(y,[.1,.5,.9])]if y else None
def mag(v):return sum(a*a for a in v)
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def log_norm(v,den):
 n=mag(v);return float(G.log2(G.mpfr(n)/G.mpfr(den))/2)if n else -math.inf
def get(norms,n):
 z=TABS[n];return PROFILE[z['base']]['matched'if z['kind']=='matched'else 'base']['principal']
def wn(N):
 pairs=[(a,b)for a,b in itertools.combinations(N,2)if TABS[a]['pedigree']!=TABS[b]['pedigree']]
 cc=Counter(tuple(sorted((TABS[a]['pedigree'],TABS[b]['pedigree'])))for a,b in pairs)
 return [(a,b,1/len(cc)/cc[tuple(sorted((TABS[a]['pedigree'],TABS[b]['pedigree'])))])for a,b in pairs]
def wm(models):
 cc=Counter(MID[m]['broad_domain']for m in models)
 return {m:1/len(cc)/cc[MID[m]['broad_domain']]for m in models}
def skill(y,p,w):
 y,p,w=map(lambda x:np.asarray(x,float),(y,p,w))
 ok=np.isfinite(y)&np.isfinite(p);ww=w[ok];z=y[ok];r=p[ok]
 d=np.dot(ww,z*z);e=np.dot(ww,(z-r)**2);ne=abs(z)>1e-11
 return {'logRatioSkill':float(1-e/d)if d else None,'coverage':float(sum(ww)/sum(w))if sum(w) else None,
         'rank':float(np.dot(ww[ne],(1+np.sign(z[ne])*np.sign(r[ne]))/2)/sum(ww[ne]))if sum(ww[ne])else None,
         'log2RatioRMSE':float(math.sqrt(e/sum(ww)))if sum(ww)else None}
def collect():
 C={};reports={};checks=0;maxref=0.;exact={}
 for m in M:
  mi=m['index'];d=m['physicalDimension'];V=gzread(BASE/f'obs-{mi:02d}.json.gz');J=gzread(BASE/f'jets-{mi:02d}.json.gz');T=gzread(BASE/f'truth-{mi:02d}.json.gz')
  checks+=J['independentExactSeriesReplays'];reports[m['id']]=V['report'];truth={(x['step'],x['state']):x for x in T['references']}
  with G.context(precision=512):
   for n,z in TABS.items():
    p=z['p']
    for j,h in enumerate(map(Q,m['hs'])):
     rows=[v for v in V['rows'][n]if v['step']==j];assert len(rows)==4
     y=[];P=[];P2=[];ratio=[];vec1=[];vec2=[];clock=[];R={q:[[],[],[]]for q in QPS}
     for v in rows:
      i=v['state'];a=tuple(map(Q,v['idealError']));u=tuple(map(Q,m['frozenStates'][i][:d]));w=tuple(map(Q,truth[j,i]['endpoint'][:d]));den=mag(sub(w,u))
      b,c=J['signedContractions'][i][n];b=tuple(Q(x)*h**(p+1)for x in b[:d]);e=tuple(Q(x)*h**(p+2)for x in c[:d])
      z2=tuple(x+y for x,y in zip(b,e))
      y.append(log_norm(a,den));P.append(log_norm(b,den));P2.append(log_norm(z2,den))
      if mag(a):
       vec1.append(log_norm(sub(b,a),mag(a)));vec2.append(log_norm(sub(z2,a),mag(a)))
      for q in QPS:
       for k in range(3):
        x=v['format'][str(q)]['log2RelativeErrors'][k][0];R[q][k].append(x if x is not None else -math.inf)
     C[m['id'],j,n]={'ideal':rms(y),'principal':rms(P),'twoGrade':rms(P2),
       'principalVectorRelative':rms(vec1),'twoGradeVectorRelative':rms(vec2),
       'formats':{str(q):[rms(v)for v in a]for q,a in R.items()}}
  exact[m['id']]=J['visibleTreeCounts']
 return C,reports,checks,exact
def compare_panel(C,N,models,steps=(0,1,2),channel='ideal'):
 P=wn(N);w=wm(models);Y=collections.defaultdict(list);V=collections.defaultdict(list);W=collections.defaultdict(list)
 for m,j in itertools.product(models,steps):
  for a,b,u in P:
   x,y=C[m,j,a],C[m,j,b];t=x[channel]-y[channel];ww=w[m]*u/len(steps)
   for s in SC:
    c=log(get(None,a)[s])-log(get(None,b)[s]);Y[s].append(t);V[s].append(c);W[s].append(ww)
   for s in ('principal','twoGrade'):
    z=x[s]-y[s];Y[s].append(t);V[s].append(z);W[s].append(ww)
 out={s:skill(Y[s],V[s],W[s])for s in Y};out['pairCount']=len(P);out['pedigrees']=len(set(TABS[n]['pedigree']for n in N));return out
def geometry():
 E=coefficients();out={}
 for p in DES['orders']:
  N=[n for n,z in TABS.items()if z['p']==p and z['kind']=='matched']
  A=[list(E[n][0])for n in N];D=[list(sub(a,A[0]))for a in A[1:]]
  def rank(A):
   r=0
   for j in range(len(A[0])):
    k=next((k for k in range(r,len(A))if A[k][j]),None)
    if k is None:continue
    A[r],A[k]=A[k],A[r];a=A[r];v=a[j]
    for k in range(r+1,len(A)):
     z=A[k][j]/v
     if z:A[k]=[x-z*y for x,y in zip(A[k],a)]
    r+=1
    if r==len(A):break
   return r
  out[str(p)]={'tableaux':N,'principalRank':rank([a.copy()for a in A]),'affineRank':rank(D),'dimension':len(A[0])}
 a,b=DES['naturalPair'];d={}
 for j,(v,w)in enumerate(zip(E[a],E[b]),12):
  z=sub(v,w);d[str(j)]={'differentTrees':sum(bool(x)for x in z),
      'differentBranched':sum(bool(x)for x,t in zip(z,trees(j))if height(t)<j),
      'maxConventionalDifference':float(max(map(abs,z)))}
 out['naturalPair']=d;return out
def natural(C):
 a,b=DES['naturalPair'];out={};M0=[m for m in DES['models']if m!='ou-second-moment']
 for j in range(3):
  d={}
  for m in M0:
   x,y=C[m,j,a],C[m,j,b];d[m]={'weightedVsSignedLog2RMS':y['ideal']-x['ideal'],
      'principalPredicted':y['principal']-x['principal'],'twoGradePredicted':y['twoGrade']-x['twoGrade']}
  out[str(j)]={'byModel':d,'ratioLog2Q10MedianQ90':quant([z['weightedVsSignedLog2RMS']for z in d.values()]),
      'heldoutRatioLog2Q10MedianQ90':quant([d[m]['weightedVsSignedLog2RMS']for m in DES['holdout']])}
 return out
def correction_effect(C):
 O={}
 for p in DES['orders']:
  N=[n for n in DES['baseMethods']if TABS[n]['p']==p];Z={}
  for j in range(3):
   z=[]
   for m in DES['models']:
    for n in N:
     a,b=C[m,j,n],C[m,j,n+'/matched'];z.append({'model':m,'method':n,'ideal':b['ideal']-a['ideal'],'format':{str(q):b['formats'][str(q)][2]-a['formats'][str(q)][2]for q in QPS}})
   Z[str(j)]={}
   for label,ds in [('all',z),('nonaffine',[a for a in z if a['model']!='ou-second-moment']),('holdout',[a for a in z if a['model']in DES['holdout']])]:
    d={'idealRatioLog2':quant([a['ideal']for a in ds]),'fractionIdealImproves':float(np.mean([a['ideal']<0 for a in ds]))}
    d['formatRatioLog2']={str(q):quant([a['format'][str(q)]for a in ds])for q in QPS}
    d['formatFractionImproves']={str(q):float(np.mean([a['format'][str(q)]<0 for a in ds]))for q in QPS}
    Z[str(j)][label]=d
  O[str(p)]=Z
 return O
def main():
 C,R,checks,V=collect();G0=geometry()
 A={'matched':{},'uncorrected':{},'naturalPair':natural(C),'geometry':G0,'correctionEffects':correction_effect(C),
    'report':{'actualSteps':sum(v['actualSteps']for v in R.values()),'HPReplays':sum(v['HPReplays']for v in R.values()),
     'maxHPRelativeReplay':max(v['maxHPRelativeReplay']for v in R.values()),'maxReferenceOverIdeal':max(v['maxReferenceOverIdeal']for v in R.values()),
     'unresolvedIdeal':sum(v['unresolvedIdeal']for v in R.values()),'affineExactEqualities':sum(v['affineExactEqualities']for v in R.values()),'exactSeriesReplays':checks},
    'blockReports':R,'visibleCounts':V}
 for p in DES['orders']:
  for mode in ('matched','uncorrected'):
   N=[n for n,v in TABS.items()if v['p']==p and v['kind']==mode];Z={}
   for label,models in [('discovery',[m for m in DES['discovery']if m!='ou-second-moment']),('holdout',DES['holdout']),('all',[m for m in DES['models']if m!='ou-second-moment'])]:
    q={}
    for step,steps in [('all',(0,1,2)),('coarse',(0,)),('fine',(2,))]:
     q[step]=compare_panel(C,N,models,steps)
    Z[label]=q
   if p in (7,8):
    pub=[n for n in N if TABS[n]['panel']=='published']
    Z['publishedHoldout']=compare_panel(C,pub,DES['holdout'])
   # Vector prediction accuracy as an absolute diagnostic, not just pair ranking.
   Z['vectorPrediction']={str(j):{s:quant([C[m,j,n][s]for m in DES['holdout']for n in N])
        for s in ('principalVectorRelative','twoGradeVectorRelative')}for j in range(3)}
   A[mode][str(p)]=Z
 # Exact distinct rounded R counts: mathematical equal R does not imply same stored polynomial.
 F=json.loads((BASE/'format-polynomials.json').read_text())
 A['roundedPolynomials']={str(p):{str(q):len({tuple(F[n][str(q)]['roundedR'])for n,z in TABS.items()if z['kind']=='matched'and z['p']==p})
                         for q in QPS}for p in DES['orders']}
 A['naturalPairRoundedRIdentical']={str(q):F[DES['naturalPair'][0]][str(q)]['roundedR']==F[DES['naturalPair'][1]][str(q)]['roundedR']for q in QPS}
 # Compact all-cell magnitudes (not duplicate exact contractions/observations).
 cells=[]
 for (m,j,n),z in C.items():
  cells.append([m,j,n,{k:(safe(v)if isinstance(v,(int,float))else {a:[safe(b)for b in c]for a,c in v.items()})for k,v in z.items()}])
 gzwrite(BASE/'cells.json.gz',{'fields':['model','step','method','log2RMS'], 'rows':cells})
 gzwrite(BASE/'summary.json.gz',A)
 print('report',A['report'])
 for p,z in A['matched'].items():
  print('p',p,'geometry',G0[p],flush=True)
  for step in ('all','coarse','fine'):
   aa=z['holdout'][step];print(step,{k:tuple(round(aa[k][v],4)if aa[k][v]is not None else None for v in ('logRatioSkill','rank','coverage'))for k in (*SC,'principal','twoGrade')})
  print('vector',z['vectorPrediction'])
 print('natural pair',A['naturalPair'],'exact',G0['naturalPair'])
 print('rounding distinct',A['roundedPolynomials'])
if __name__=='__main__':main()
