#!/usr/bin/env python3
"""Joint held-domain+family prediction of matched local and global total errors."""
from pathlib import Path
from fractions import Fraction as Q
import argparse,collections,itertools,json,math,sys,time
import numpy as np
PACK='erk-accuracy-cross-channel-cancellation/'
LOCAL_SHA='c0d73ec8637b1472614f6e916276a2224f6031f7b74c0cce6166c8527bc8534b'
GLOBAL_SHA='c7a750006950271feb074b4ae93c72e22eff28d6ec857d7a032662d3779c8824'
FIX=('truncProxy','coefficientProxy','arithmeticProxy','nominalRSS3','oracleMax','oracleRSS3','oracleRSS4','oracleMinimax')
FIT=('pooledChannelRSS3','orderChannelRSS3','orderChannelRSS3PlusObservedInput','jointNNLS3','jointNNLSPlusCp','orderChannelRSS3PlusCpCoeff')
NAMES=FIX+FIT
def configure(repo):
 global R,C,G,S,STEPS
 R=Path(repo).resolve();sys.path.insert(0,str(R/PACK));import cross_channel,global_channel
 C=cross_channel;G=global_channel;G.configure(R);S=C.S
 S.source(PACK+'global_channel.py');assert S.read(PACK+'expected-global.json')['rawSHA256']==GLOBAL_SHA
 # q113 is a separate population, absent from the original common-format loader.
 for z in S.MEM:
  n=S.normalize_name(z['id'])
  if n in S.EXACT_ALIAS:continue
  w=z['format']['113'];S.MS[n]['formats'][113]={'Dq':w['leadingMagnitude'],'grade':w['leadingGrade'],'K0':w['K0']}
 STEPS={}
 for root,name in [(C.G,'models.json'),(C.H,'catalog.json'),(C.D,'catalog.json')]:
  for m in S.read(root+name):
   STEPS[m['id']]=tuple(map(Q,m['steps']))if 'steps'in m else Q(m['h'])
def step(mid,j):
 s=STEPS[mid];return s[int(j)]if isinstance(s,tuple)else s/int(j)
def log_rss(X):
 # Rows contain base-2 logarithms; -infinity is an exactly zero component.
 M=np.max(X,axis=1)
 assert np.all(np.isfinite(M))
 return M+.5*np.log2(np.sum(np.exp2(2*(X-M[:,None])),axis=1))
def logpositive(x):
 x=np.asarray(x,float);z=np.full(x.shape,-np.inf);m=x>0
 z[m]=np.log2(x[m]);return z
def qstat(a):
 if not a:return None
 z=np.asarray(a,float);return [len(z),float(z.min()),float(np.median(z)),float(z.max())]
class Weights:
 def __init__(self,keys):
  D={};self.leaf=np.asarray([D.setdefault(k,len(D))for k in keys],int)
  self.T=S.Index(list(D));self.N=len(D)
 def get(self,mask):
  i=np.flatnonzero(mask)
  if not len(i):return i,None
  k=self.leaf[i];n=np.bincount(k,minlength=self.N)
  j,w=self.T.weights(n>0);u=np.zeros(self.N);u[j]=w
  v=u[k]/n[k];assert abs(v.sum()-1)<1e-10
  return i,v

class Cells:
 def __init__(self,meta,panel,endpoint):
  keys=[];names=[];contexts=[];V=[];L=[];Q0=[];dominant=[];rho=[];geo=[];unc=[];balanced=[];largest=[];maximum=[]
  self.index={};self.group={}
  for key,rows in sorted(panel.items()):
   mid,i,j,q=key;h=step(mid,j);h0=math.log2(float(h));N=i*j if endpoint else 1
   for n,v in sorted(rows.items()):
    m=S.MS[n];p=m['order'];f=m['family'];F=m['formats'][q];k=F['grade']
    assert F['Dq']>0 and F['K0']>0 and m['relativeLinf']>0 and m['Cp']>0
    l=[(p+1)*h0+math.log2(m['relativeLinf']),-q+k*h0+math.log2(F['Dq']),-q+h0+math.log2(F['K0'])]
    l=[x+math.log2(N)for x in l]
    a,bal,ch,cross,violation=C.aggregate(v);M=a[0]
    # Stable evaluation of the positive polygon lower endpoint.
    z=max(v[:4]);ss=math.fsum(x for k0,x in enumerate(v[:4])if k0!=int(np.argmax(v[:4])))
    r=ss/z;ok=z>ss
    if ok:
     gl=.5*(math.log2(z-ss)+math.log2(z+ss));b=math.atanh(r)/math.log(2.)if r<1 else .5*(math.log2(z+ss)-math.log2(z-ss))
     assert v[4]>0 and abs(math.log2(v[4])-gl)<=b+2e-10
    else:gl=math.nan;b=math.nan
    keys.append(S.weight_keys(meta[mid],m,m,p)+(n,));idx=len(V);self.index[key,n]=idx;self.group.setdefault(key,[]).append(idx)
    names.append(n);contexts.append(key);V.append(v);L.append(l);Q0.append(math.log2(m['Cp']))
    dominant.append(ok);rho.append(r);geo.append(gl);unc.append(b);balanced.append(bal);largest.append(int(np.argmax(v[:4])));maximum.append(M)
  self.keys=keys;self.W=Weights(keys);self.names=names;self.context=contexts;self.V=np.asarray(V);self.L=np.asarray(L);self.cp=np.asarray(Q0)
  self.dominant=np.asarray(dominant,bool);self.rho=np.asarray(rho);self.geo=np.asarray(geo);self.unc=np.asarray(unc)
  self.balanced=np.asarray(balanced,bool);self.largest=np.asarray(largest);self.maximum=np.asarray(maximum)
  self.order=np.asarray([k[4]for k in keys]);self.domain=np.asarray([k[0]for k in keys],object);self.structure=np.asarray([k[2]for k in keys],object)
  self.family=np.asarray([k[5][0]for k in keys],object);self.source=np.asarray([k[6]for k in keys],object);self.format=np.asarray([k[3]for k in contexts])
  self.all=np.ones(len(keys),bool);self.actual=logpositive(self.V[:,[0,1,3]]);self.inputLog=logpositive(self.V[:,2]);self.totalLog=logpositive(self.V[:,4])
  self.fixed=np.column_stack([self.L,log_rss(self.L),np.log2(self.maximum),log_rss(self.actual),log_rss(logpositive(self.V[:,:4])),self.geo])
  self.res=self.actual-self.L
 def calibration(self,mask):
  pool=[];order={};fallback=[];support={}
  for j in range(3):
   m=mask&np.isfinite(self.res[:,j]);i,w=self.W.get(m)
   if not len(i):return None
   pool.append(float(w@self.res[i,j]));support[str(j)]=int(len(i))
  for p in sorted(set(self.order)):
   v=[]
   for j in range(3):
    m=mask&(self.order==p)&np.isfinite(self.res[:,j]);i,w=self.W.get(m)
    if len(i):v.append(float(w@self.res[i,j]))
    else:v.append(pool[j]);fallback.append((int(p),j))
   order[int(p)]=v
  # One shared centered coefficient-conditioning slope, fit on the
  # actual coefficient channel only, with equal-order moment weighting.
  i,w=self.W.get(mask&np.isfinite(self.res[:,1]));cpPool=float(w@self.cp[i])
  cm={};cov=[];var=[]
  for p in sorted(set(self.order)):
   i,w=self.W.get(mask&(self.order==p)&np.isfinite(self.res[:,1]))
   if len(i):
    m=float(w@self.cp[i]);cm[int(p)]=m
    x=self.cp[i]-m;y=self.res[i,1]-order[int(p)][1]
    cov.append(float(w@(x*y)));var.append(float(w@(x*x)))
   else:cm[int(p)]=cpPool
  beta=max(0.,sum(cov)/sum(var))if sum(var)>0 else 0.
  return np.asarray(pool),order,fallback,support,beta,cm
 def coverage(self):
  i,w=self.W.get(self.all);m=self.dominant
  return {'cells':len(i),'models':len(set(k[3]for k in self.keys)),'families':len(set(self.family)),'domains':len(set(self.domain)),
   'zeroChannelCounts':[int(np.sum(self.V[:,j]==0))for j in range(5)],'inputLargestWeightedFraction':float(w@(self.largest==2)),
   'inputNonzeroWeightedFraction':float(w@(self.V[:,2]>0)),'polygonDominantWeightedFraction':float(w@m),
   'polygonDominantCells':int(np.sum(m)),'SoverMQuantiles':C.qvec(self.rho,w),
   'dominantLogUncertaintyBase2Quantiles':C.qvec(self.unc[m],w[m]/w[m].sum())if np.any(m)else None}
class Pairs:
 def __init__(self,meta,C0):
  self.C=C0;I=[];J=[];keys=[]
  for key,rows in sorted(C0.group.items()):
   mid=key[0];groups=collections.defaultdict(list)
   for i in rows:groups[C0.order[i]].append(i)
   for p,ks in groups.items():
    for i,j in itertools.combinations(ks,2):
     if C0.family[i]==C0.family[j]:continue
     I.append(i);J.append(j)
     keys.append(S.weight_keys(meta[mid],S.MS[C0.names[i]],S.MS[C0.names[j]],int(p)))
  self.I=np.asarray(I,int);self.J=np.asarray(J,int);self.keys=keys;self.W=Weights(keys)
  self.domain=np.asarray([k[0]for k in keys],object);self.structure=np.asarray([k[2]for k in keys],object)
  self.f1=np.asarray([k[5][0]for k in keys],object);self.f2=np.asarray([k[5][1]for k in keys],object);self.source=np.asarray([k[6]for k in keys],object)
  self.order=C0.order[self.I];self.format=C0.format[self.I]
  t,u=C0.V[self.I,4],C0.V[self.J,4]
  self.actualRank=np.sign(t-u)
  self.logmask=(t>0)&(u>0)
  self.y=np.zeros(len(I));self.y[self.logmask]=C0.totalLog[self.I[self.logmask]]-C0.totalLog[self.J[self.logmask]]
  self.fixed=C0.fixed[self.I]-C0.fixed[self.J]
  self.X=np.column_stack([self.fixed[:,:3],C0.cp[self.I]-C0.cp[self.J]])
  self.dominant=C0.dominant[self.I]&C0.dominant[self.J]
  self.balanced=C0.balanced[self.I]&C0.balanced[self.J]
  self.inputEither=(C0.largest[self.I]==2)|(C0.largest[self.J]==2)
  self.material=self.logmask&(np.abs(self.y)>=1)
  self.all=np.ones(len(I),bool)
  m=self.dominant&self.logmask
  if np.any(m):assert np.all(np.abs(self.y[m]-self.fixed[m,7])<=C0.unc[self.I[m]]+C0.unc[self.J[m]]+5e-10)
 def fam(self,f):return (self.f1==f)|(self.f2==f)
 def families(self,mask):return sorted(set(self.f1[mask])|set(self.f2[mask]))
 def subsets(self):
  Z={'all':self.all,'bothPolygonDominant':self.dominant,'notBothPolygonDominant':~self.dominant,
    'bothBalanced':self.balanced,'inputLargestEither':self.inputEither,'materialFactorTwo':self.material}
  for n,x in [('format',self.format),('order',self.order)]:
   for v in sorted(set(x)):Z[n+str(v)]=x==v
  return Z
 def metric(self,indices,pred,mask,names):
  # indices are original pair indices; pred rows align with indices.
  assert len(indices)==len(pred)
  P=np.zeros(len(self.I),bool);P[indices[mask]]=True
  m=P&self.logmask
  i,w=self.W.get(m)
  L=None
  if len(i):
   den=float(w@(self.y[i]**2))
   j=np.searchsorted(indices,i);assert np.array_equal(indices[j],i)
   v=pred[j];assert np.all(np.isfinite(v))
   if den>0:L=(den,np.sum(w[:,None]*(self.y[i,None]-v)**2,axis=0))
  m=P&(self.actualRank!=0)
  i,w=self.W.get(m)
  rank=None
  if len(i):
   j=np.searchsorted(indices,i);v=pred[j];assert np.all(np.isfinite(v))
   rank=w@((1+self.actualRank[i,None]*np.sign(v))/2)
  return {'pairs':int(np.sum(P)),'logPairs':int(np.sum(P&self.logmask)),'rankPairs':int(np.sum(m)),
    'den':L[0]if L else None,'sse':L[1]if L else None,'rank':rank}

def nnls(M,b,yy):
 n=len(b);best=(yy,np.zeros(n))
 for mask in range(1,1<<n):
  idx=np.array([j for j in range(n)if mask>>j&1])
  # Convex quadratic active-support solution, no regularization.
  a=np.linalg.lstsq(M[np.ix_(idx,idx)],b[idx],rcond=None)[0]
  if np.any(a<-1e-10*max(1.,float(np.max(np.abs(a))))):continue
  z=np.zeros(n);z[idx]=np.maximum(a,0)
  e=float(yy-2*b@z+z@M@z)
  if e<best[0]:best=(e,z)
 z=best[1];d=M@z-b;tol=1e-8*(1+float(np.max(np.abs(b)))+float(np.max(np.abs(M@z))))
 assert np.min(d)>=-tol and np.max(np.abs(z*d))<=tol*(1+float(np.max(z))),('NNLS KKT',M,b,z,d)
 return z
def fit_pairs(P,mask):
 i,w=P.W.get(mask&P.logmask)
 if not len(i):return None
 X=P.X[i];y=P.y[i];M=np.einsum('i,ij,ik->jk',w,X,X);b=np.einsum('i,ij,i->j',w,X,y);yy=float(w@(y*y))
 return nnls(M[:3,:3],b[:3],yy),nnls(M,b,yy),len(i)
def predict(P,indices,cal,fit):
 C0=P.C;I,J=P.I[indices],P.J[indices]
 pool,orders,fall,support,beta,cm=cal;b,b4,_=fit
 l0=log_rss(C0.L+pool)
 mu=np.asarray([orders[int(p)]for p in C0.order])
 L=C0.L+mu;l1=log_rss(L);l2=log_rss(np.column_stack([L,C0.inputLog]))
 C1=L.copy();C1[:,1]+=beta*(C0.cp-np.asarray([cm[int(p)]for p in C0.order]));l3=log_rss(C1)
 F=np.column_stack([l0[I]-l0[J],l1[I]-l1[J],l2[I]-l2[J],P.X[indices,:3]@b,P.X[indices]@b4,l3[I]-l3[J]])
 return np.column_stack([P.fixed[indices],F])
def summarize_folds(folds,names):
 if not folds:return None
 by=collections.defaultdict(list)
 for H,f,v in folds:by[H].append(v)
 logBy={k:[v for v in z if v['den']is not None]for k,z in by.items()}
 logBy={k:z for k,z in logBy.items()if z}
 rankBy={k:[v for v in z if v['rank']is not None]for k,z in by.items()};rankBy={k:z for k,z in rankBy.items()if z}
 skill=None;rank=None;errors=None
 if logBy:
  den=float(np.mean([np.mean([v['den']for v in z])for z in logBy.values()]))
  errors=np.mean([np.mean([v['sse']for v in z],axis=0)for z in logBy.values()],axis=0);skill=1-errors/den
 if rankBy:rank=np.mean([np.mean([v['rank']for v in z],axis=0)for z in rankBy.values()],axis=0)
 out={'folds':len(folds),'groups':len(by),'logFolds':sum(map(len,logBy.values())),'rankFolds':sum(map(len,rankBy.values())),
  'foldPairOccurrences':sum(v['pairs']for _,_,v in folds),'foldLogOccurrences':sum(v['logPairs']for _,_,v in folds),
  'scores':{n:{'skill':float(skill[i])if skill is not None else None,'rank':float(rank[i])if rank is not None else None}for i,n in enumerate(names)}}
 if errors is not None and 'jointNNLS3'in names:
  i=names.index('jointNNLS3');j=names.index('jointNNLSPlusCp')
  out['CpConditionalResidualReduction']=float(1-errors[j]/errors[i])if errors[i]>0 else None
  i=names.index('orderChannelRSS3');j=names.index('orderChannelRSS3PlusCpCoeff')
  out['CpCoefficientConditionalResidualReduction']=float(1-errors[j]/errors[i])if errors[i]>0 else None
 return out
def cold(P,kind):
 C0=P.C;z=getattr(P,kind);c=getattr(C0,kind);groups=sorted(set(z));sub=P.subsets();out={k:[]for k in sub};fits=[];skips=collections.Counter()
 for H in groups:
  held=z==H;struct=set(P.structure[held]);base=(~held)&~np.isin(P.structure,list(struct))
  cellBase=(c!=H)&~np.isin(C0.structure,list(struct))
  for f in P.families(held):
   train=base&~P.fam(f);test=held&P.fam(f);trc=cellBase&(C0.family!=f)
   cal=C0.calibration(trc);fit=fit_pairs(P,train)
   if cal is None or fit is None:skips['noTraining']+=1;continue
   idx=np.flatnonzero(test)
   if not len(idx):continue
   pr=predict(P,idx,cal,fit);fits.append((H,f,cal,fit))
   for tag,mask in sub.items():
    # Minimax is compared only on precisely its mathematically available subset.
    cols=np.arange(len(NAMES))if tag=='bothPolygonDominant'else np.array([i for i in range(len(NAMES))if i!=7])
    q=mask[idx]
    if not np.any(q):continue
    v=P.metric(idx,pr[:,cols],q,[NAMES[i]for i in cols])
    out[tag].append((H,f,v))
 Z={}
 for tag,folds in out.items():
  names=NAMES if tag=='bothPolygonDominant'else tuple(n for n in NAMES if n!='oracleMinimax')
  if folds:Z[tag]=summarize_folds(folds,names)
 return {'subsets':Z,'skips':dict(skips),'fittedFolds':len(fits),
   'fit':{'jointNNLS3':[qstat([v[3][0][j]for v in fits])for j in range(3)],'jointNNLSPlusCp':[qstat([v[3][1][j]for v in fits])for j in range(4)],
   'pooledLogChannelScales':[qstat([v[2][0][j]for v in fits])for j in range(3)],
   'coefficientCpSlope':qstat([v[2][4]for v in fits]),'coefficientCpPositiveFraction':float(np.mean([v[2][4]>0 for v in fits]))if fits else None,
   'positiveTrainingChannelCells':[qstat([v[2][3][str(j)]for v in fits])for j in range(3)],'trainingLogPairs':qstat([v[3][2]for v in fits]),
   'fallbackOrderChannelCells':sum(len(v[2][2])for v in fits),'foldsWithFallback':sum(bool(v[2][2])for v in fits)}}
def fixed_summary(P):
 idx=np.arange(len(P.I));out={}
 for tag,mask in P.subsets().items():
  cols=np.arange(len(FIX))if tag=='bothPolygonDominant'else np.arange(7)
  if not np.any(mask):continue
  v=P.metric(idx,P.fixed[:,cols],mask,[FIX[i]for i in cols])
  out[tag]={'pairs':v['pairs'],'logPairs':v['logPairs'],'rankPairs':v['rankPairs'],
   'scores':{FIX[i]:{'skill':float(1-v['sse'][j]/v['den'])if v['den']is not None else None,'rank':float(v['rank'][j])if v['rank']is not None else None}for j,i in enumerate(cols)}}
 return out
def observe(meta,panel,endpoint):
 c=Cells(meta,panel,endpoint);P=Pairs(meta,c)
 return {'cells':c.coverage(),'pairs':len(P.I),'zeroTotalPairs':int(np.sum(~P.logmask)),'observedTies':int(np.sum(P.actualRank==0)),
   'logZeroButRankNonzero':int(np.sum(P.logmask&(P.y==0)&(P.actualRank!=0))),
   'fixed':fixed_summary(P),'heldDomainFamily':cold(P,'domain'),'heldSourceFamily':cold(P,'source')}
def main():
 P=argparse.ArgumentParser();P.add_argument('--repo',required=True,type=Path);P.add_argument('--out',type=Path);P.add_argument('--expected',type=Path);P.add_argument('--verbose',action='store_true')
 P.add_argument('--protocols',nargs='+');a=P.parse_args();configure(a.repo)
 lm,lp,lc=C.load();gm,gp,early,later,gc=G.load()
 panels=[('localCommon',lm,lp['nativeCommon'],False),('global8Common',gm,gp['globalH8Common'],True),('local113Memory',lm,lp['native113Memory'],False),
   ('global8Memory113',gm,gp['globalH8Memory113'],True),('global2Highdim',gm,gp['globalH2Highdim'],True),('localMatchedGlobal8Common',gm,gp['localMatchedH8Common'],False)]
 out={};t=time.monotonic()
 for label,m,rows,ep in panels:
  if a.protocols and label not in a.protocols:continue
  v=observe(m,rows,ep);out[label]=v
  print(label,'cells',v['cells']['cells'],'pairs',v['pairs'],'seconds',round(time.monotonic()-t,2),'heldDomain',json.dumps(v['heldDomainFamily']['subsets'].get('all'),sort_keys=True,separators=(',',':')),flush=True)
 z={'inputSHA256':S.PIN,'priorLocalRawSHA256':LOCAL_SHA,'priorGlobalRawSHA256':GLOBAL_SHA,'coverage':{'local':lc,'global':gc},'scope':'Matched total-error target, held-domain/source plus constructor family. Intrinsic proxy and diagnostic calibration, observed input oracle, geometric minimax on polygon-dominant subset; no new solves or ODE count.','protocols':out}
 C.emit(z,a);return z
if __name__=='__main__':main()
