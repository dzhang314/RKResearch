"""No-fit heldout analysis of embedded estimators, actual work and precision floors."""
from core import *
import numpy as np,itertools,collections
D=json.loads((BASE/'design.json').read_text());P=json.loads((BASE/'profiles.json').read_text());T=json.loads((BASE/'tableaux.json').read_text());M=json.loads((BASE/'models.json').read_text())
MID={v['id']:v for v in M};KINDS=('direct','centered','separateIncrement','separateState');SCORES=('relativeMax','relativeL2','conventionalL2')
def load_all():
 L=[];F=[];V={};U={}
 for m in M:
  i=m['index'];z=gzread(BASE/f'local-{i:02d}.json.gz');x=gzread(BASE/f'adapt-{i:02d}.json.gz')
  L.extend(r|{'model':m['id']}for r in z['rows']);F.extend(r|{'model':m['id']}for r in x['rows']);V[m['id']]=z['report']
  c=gzread(BASE/f'reference-{i:02d}.json.gz');U[m['id']]=[v['radiusFloat']for v in c['local']+[c['adaptiveEndpoint']]]
 return L,F,V,U
def l(x):return -math.inf if x is None else x
def dif(a,b):
 if a is None and b is None:return 0.
 return l(a)-l(b)
def qtl(a):
 v=[x for x in a if x is not None and math.isfinite(x)]
 return [float(a)for a in np.quantile(v,[.1,.5,.9])]if v else None
def counts(a):
 return {'less':sum(a0<0 for a0 in a),'equal':sum(a0==0 for a0 in a),'greater':sum(a0>0 for a0 in a),'total':len(a),
         'negativeInfinity':a.count(-math.inf),'positiveInfinity':a.count(math.inf),'finiteLog2Quantiles':qtl(a)}
def models(label):
 return D['models']if label=='all'else D[label]
def local_summary(L):
 Z={}
 for label in ('discovery','holdout','all'):
  C=[r for r in L if r['model']in models(label)];z={};Z[label]=z
  for p in (0,5,6,8):
   Y={};z[str(p)]=Y
   for j in range(4):
    R=[r for r in C if r['step']==j and (p==0 or T[r['method']]['p']==p)]
    X={'localMaps':len(R),'idealEstimatorToLowerLog2':qtl([r['idealEstimatorToLow']for r in R]),
       'idealEstimatorToHigherLog2':qtl([r['idealEstimatorToHigh']for r in R]),
       'idealUnderestimatesHigh':sum(r['idealEstimatorToHigh']<0 for r in R),'formats':{}}
    for q in D['localPrecisions']:
     V=[r['format'][str(q)]['estimators']for r in R]
     y={'zeroCounts':{k:sum(r[k]['zero']for r in V)for k in KINDS},
        'relativeVectorErrorLog2':{k:qtl([r[k]['relativeVectorError']for r in V])for k in KINDS},
        'centeredVsDirect':{}}
     for field in ('coefficientError','arithmeticError','relativeVectorError'):
      y['centeredVsDirect'][field]=counts([dif(r['centered'][field],r['direct'][field])for r in V])
     X['formats'][str(q)]=y
    Y[str(j)]=X
 return Z
def adaptive_summary(F):
 X={};FD={(r['model'],r['method'],r['precision'],r['toleranceExponent'],r['estimator']):r for r in F}
 for label in ('discovery','holdout','all'):
  H={};X[label]=H
  for q0,ks in D['precisionToleranceExponents'].items():
   q=int(q0);K={};H[q0]=K
   for k in ks:
    G0={e:[FD[m,n,q,k,e]for m,n in itertools.product(models(label),D['methods'])]for e in D['estimatorVariants']}
    C={e:[r for r in a if r['status']=='complete']for e,a in G0.items()}
    B={}
    for e,R in C.items():
     errors=[r['errorLog2RMS']for r in R]
     B[e]={'complete':len(R),'attempted':len(G0[e]),'failureCounts':dict(Counter(r['status']for r in G0[e]if r['status']!='complete')),
          'rhsQuantiles':qtl([r['RHS']for r in R]),'rejectQuantiles':qtl([r['rejects']for r in R]),'zeroAcceptedEstimates':sum(r['zeroAcceptedEstimates']for r in R),
          'errorLog2Quantiles':{c:qtl([r[c]for r in errors])for c in ('truncation','storage','arithmetic','total')},
          'storageDominates':sum(l(r['storage'])>l(r['truncation'])for r in errors),'arithmeticDominates':sum(l(r['arithmetic'])>l(r['truncation'])for r in errors)}
    A0=[(a,b)for a,b in zip(G0['direct'],G0['centered'])if a['status']==b['status']=='complete']
    Q0={'sameMesh':sum(a['meshSHA256']==b['meshSHA256']for a,b in A0),
        'sharedComplete':len(A0),'directOnlyComplete':sum(a['status']=='complete'and b['status']!='complete'for a,b in zip(G0['direct'],G0['centered'])),
        'centeredOnlyComplete':sum(a['status']!='complete'and b['status']=='complete'for a,b in zip(G0['direct'],G0['centered'])),
        'RHSLog2Ratio':counts([math.log2(b['RHS']/a['RHS'])for a,b in A0]),
        'errorLog2Ratio':{c:counts([dif(b['errorLog2RMS'][c],a['errorLog2RMS'][c])for a,b in A0])for c in ('truncation','storage','arithmetic','total')}}
    B['centeredVsDirect']=Q0;K[str(k)]=B
 X['tightening']={}
 for label in ('discovery','holdout','all'):
  B={};X['tightening'][label]=B
  for q,a,b in ((24,28,36),(53,44,52),(113,44,52)):
   H={};B[str(q)]=H
   for e in D['estimatorVariants']:
    V=[(FD[m,n,q,a,e],FD[m,n,q,b,e])for m,n in itertools.product(models(label),D['methods'])]
    V=[(x,y)for x,y in V if x['status']==y['status']=='complete']
    H[e]={'commonSuccess':len(V),'RHSLog2Ratio':counts([math.log2(y['RHS']/x['RHS'])for x,y in V]),
          'totalErrorLog2Ratio':counts([dif(y['errorLog2RMS']['total'],x['errorLog2RMS']['total'])for x,y in V]),
          'truncationLog2Ratio':counts([dif(y['errorLog2RMS']['truncation'],x['errorLog2RMS']['truncation'])for x,y in V])}
 return X
def skill(Y,P,W):
 y=np.array(Y);r=np.array(P);w=np.array(W)
 err=np.dot(w,(y-r)**2);b=np.dot(w,y*y);z=abs(y)>1e-11
 return {'noFitLogRatioSkill':float(1-err/b)if b else None,'rankAccuracy':float(np.average((1+np.sign(y[z])*np.sign(r[z]))/2,weights=w[z]))if any(z)else None,
         'log2RMSE':math.sqrt(float(err/sum(w)))if len(w)else None,'cells':len(w)}
def work_ratios(L,F):
 FD={(r['model'],r['method'],r['precision'],r['toleranceExponent'],r['estimator']):r for r in F}
 LD={(r['model'],r['method']):r for r in L if r['state']==0 and r['step']==3}
 O={}
 for label in ('discovery','holdout','all'):
  H={};O[label]=H;M0=models(label);C=Counter(MID[m]['broad_domain']for m in M0)
  for least in (4,8):
   F0={};H[str(least)]=F0
   for p in (5,6,8):
    N=[n for n in D['methods']if T[n]['p']==p];S=collections.defaultdict(lambda:([],[],[]));tried=0;excluded=0
    bymodel=Counter()
    for m in M0:
     w=1/C[MID[m]['broad_domain']]
     for a,b in itertools.combinations(N,2):
      A=P[a];B=P[b]
      for k in (28,36,44,52):
       x=FD[m,a,113,k,'direct'];y=FD[m,b,113,k,'direct'];tried+=1
       if any(z['status']!='complete'or z['accepts']<least for z in (x,y)):
        excluded+=1;continue
       bymodel[m]+=1
       c=math.log2(A['effectiveAcceptedStages']/B['effectiveAcceptedStages']);act=math.log2(x['RHS']/y['RHS']);e=dif(x['errorLog2RMS']['truncation'],y['errorLog2RMS']['truncation']);work=act+e/p
       def add(task,name,y,pred):
        t,r,u=S[task,name];t.append(y);r.append(pred);u.append(w)
       add('fixedToleranceWork','stageCost',act,c);add('achievedErrorWork','stageCost',work,c);add('fixedToleranceError','equalError',e,0.)
       for score in SCORES:
        lo=math.log2(A['low'][score]/B['low'][score]);hi=math.log2(A['high'][score]/B['high'][score])
        add('fixedToleranceWork',score,act,c+lo/p);add('achievedErrorWork',score,work,c+hi/p);add('fixedToleranceError',score,e,hi-lo)
       lo=dif(LD[m,a]['idealLow'],LD[m,b]['idealLow']);hi=dif(LD[m,a]['idealHigh'],LD[m,b]['idealHigh'])
       add('fixedToleranceWork','initialLocalDefect',act,c+lo/p);add('achievedErrorWork','initialLocalDefect',work,c+hi/p);add('fixedToleranceError','initialLocalDefect',e,hi-lo)
    u={'candidatePairs':tried,'excludedPairs':excluded,'byModelCounts':dict(bymodel),'metrics':{}}
    for (task,name),v in S.items():u['metrics'].setdefault(task,{})[name]=skill(*v)
    F0[str(p)]=u
 return O
def discrete_frontiers(F):
 """Observed discrete tolerance grid only; no interpolation or failed-run error."""
 O={}
 for label in ('holdout','all'):
  H={};O[label]=H
  for q0 in D['precisionToleranceExponents']:
   q=int(q0);V={};H[q0]=V
   for k in (16,24,32,40,48,56):
    W={};V[str(k)]=W
    for p in (5,6,8):
     N=[n for n in D['methods']if T[n]['p']==p];pairs=[]
     for m in models(label):
      C={}
      for n in N:
       c=[r['RHS']for r in F if r['model']==m and r['method']==n and r['precision']==q and r['estimator']=='direct' and r['status']=='complete' and l(r['errorLog2RMS']['total'])<=-k]
       if c:C[n]=min(c)
      for a,b in itertools.combinations(N,2):
       if a in C and b in C:pairs.append((m,a,b,C[a],C[b]))
     if not pairs:W[str(p)]={'effectivePairCount':0};continue
     win=0.;cc=Counter(MID[m]['broad_domain']for m,a,b,x,y in pairs);sw=0.
     for m,a,b,w1,w2 in pairs:
      p1=P[a]['effectiveAcceptedStages']*P[a]['high']['relativeMax']**(1/p);p2=P[b]['effectiveAcceptedStages']*P[b]['high']['relativeMax']**(1/p)
      wt=1/cc[MID[m]['broad_domain']];sw+=wt;win+=wt*(1+np.sign(w1-w2)*np.sign(p1-p2))/2
     W[str(p)]={'effectivePairCount':len(pairs),'relativeMaxCostRank':float(win/sw),'pairs':pairs}
 return O
def main():
 L,F,V,U=load_all();assert len(L)==768 and len(F)==3072
 R={'accounting':{'localIntendedMaps':len(L),'localActualMaps':sum(v['maps']for v in V.values()),
      'localHPReplays':sum(v['HPReplays']for v in V.values()),'maxHPRelativeReplay':max(v['maxHPRelativeReplay']for v in V.values()),
      'maxReferenceRadiusOverLocalDefect':max(v['maxReferenceRadiusOverDefect']for v in V.values()),'referenceCount':sum(map(len,U.values())),
      'maxReferenceRadius':max(max(v)for v in U.values()),'adaptiveTrajectories':len(F),'adaptiveStatuses':dict(Counter(r['status']for r in F)),
      'adaptiveRHS':sum(r['RHS']for r in F),'attemptedSteps':sum(r['attempts']for r in F),'acceptedSteps':sum(r['accepts']for r in F),'rejectedSteps':sum(r['rejects']for r in F),
      'zeroAcceptedEstimates':sum(r['zeroAcceptedEstimates']for r in F),'stagnantAcceptedState':sum(r['stagnantAcceptedState']for r in F)},
    'local':local_summary(L),'adaptive':adaptive_summary(F),'workRatioSkills':work_ratios(L,F),'discreteFrontiers':discrete_frontiers(F)}
 gzwrite(BASE/'summary.json.gz',R)
 gzwrite(BASE/'adaptive-cells.json.gz',{'rows':F,'scope':'All trials, including budget failures. Cost actual RHS calls. Errors from same accepted grid replays.'})
 print('accounting',R['accounting'])
 for p in (5,6,8):
  x=R['workRatioSkills']['holdout']['8'][str(p)];print('p',p,x['candidatePairs']-x['excludedPairs'],'of',x['candidatePairs'])
  print({k:{a:round(v['noFitLogRatioSkill'],4)if v['noFitLogRatioSkill'] is not None else None for a,v in z.items()}for k,z in x['metrics'].items()})
 for q0,z in R['adaptive']['tightening']['holdout'].items():
  for e,v in z.items():print('tightening',q0,e,v['commonSuccess'],'RHS',2**v['RHSLog2Ratio']['finiteLog2Quantiles'][1],
     'actual error',2**v['totalErrorLog2Ratio']['finiteLog2Quantiles'][1],'worse',v['totalErrorLog2Ratio']['greater'])
 print('finite summaries sealed')
if __name__=='__main__':main()
