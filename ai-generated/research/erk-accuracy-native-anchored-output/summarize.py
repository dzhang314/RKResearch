"""Domain/pedigree-balanced comparison to archived IEEE implementation cells."""
import argparse,sys,json,gzip,math,hashlib
from pathlib import Path
from collections import Counter,defaultdict
import numpy as np
L=Path(__file__).resolve().parent
P=argparse.ArgumentParser();P.add_argument('--source',type=Path,required=True);a=P.parse_args();ROOT=a.source.resolve();sys.path.insert(0,str(ROOT))
from common import *
def read(p):return json.load(gzip.open(p,'rt'))
H=json.load(open(L/'input-hashes.json'))
for k,v in H.items():assert hashlib.sha256((ROOT/k).read_bytes()).hexdigest()==v
S={'local':{},'global':{},'trueFlow':{},'reports':{},'leaveOut':{}}
CH=('arithmeticIncrement','arithmeticStoredState','combinedIncrement','combinedStoredState')
def ratio(a,b):return b/a if a else(1. if not b else float('inf'))
def quant(L,p):
 if not L:return None
 v=sorted(L);w=sum(a for x,a in v);r=0.
 for x,z in v:
  r+=z
  if r>=p*w:return float(x)if math.isfinite(x)else None
 return float(v[-1][0])if math.isfinite(v[-1][0])else None
def weights(rows):
 M={z['model']for z in rows};K={z['method']for z in rows}
 D=Counter(MOD[m]['broad_domain']for m in M);F=Counter(METHODS[k]['family']for k in K)
 C=Counter((z['model'],z['method'])for z in rows)
 for z in rows:
  m,k=z['model'],z['method']
  yield 1/len(D)/D[MOD[m]['broad_domain']]/len(F)/F[METHODS[k]['family']]/C[m,k]
def paired(rows,fn):
 w=list(weights(rows));L=[];c=Counter();total=sum(w)
 for z,b in zip(rows,w):
  old,new=map(float,fn(z));r=ratio(old,new);w0=b/total;L.append((r,w0))
  tol=1e-12*max(abs(old),abs(new))
  c['better']+=w0*(new<old-tol);c['worse']+=w0*(new>old+tol);c['tie']+=w0*(abs(old-new)<=tol)
  c['materialBetter']+=w0*(r<.99);c['materialWorse']+=w0*(r>1.01)
  c['zeroBoth']+=w0*(old==new==0);c['baseZeroNewPositive']+=w0*(old==0 and new>0)
 return {'cellCount':len(rows),'anchorOverDirect10_50_90':[quant(L,p)for p in (.1,.5,.9)],**dict(c)}
def avg(rows,fn):
 W=list(weights(rows));return sum(w*np.asarray(fn(z),float)for w,z in zip(W,rows))/sum(W)
def mode_sets(rows,fmt):
 def inc(z):return sum(x for i,x in table(METHODS[z['method']],fmt)[1])!=1
 def positive(z):return all(Q(x)>=0 for x in METHODS[z['method']]['b'])
 return {
  'all':rows,'inconsistent':[z for z in rows if inc(z)],'consistent':[z for z in rows if not inc(z)],
  'nonnegative':[z for z in rows if positive(z)],'signed':[z for z in rows if not positive(z)],
  'base':[z for z in rows if z['step']<2],'small':[z for z in rows if z['step']>=2],
  'dyadic':[z for z in rows if z['step']%2==0],'nondyadic':[z for z in rows if z['step']%2==1],
  **{f'order{p}':[z for z in rows if METHODS[z['method']]['order']==p]for p in sorted({METHODS[z['method']]['order']for z in rows})}}
def local_panel(rows,p):
 ans={c:paired(rows,lambda z,i=i:(z['old']['policies'][p]['channels'][i]['rms'],z['channels'][p][i]))for i,c in enumerate(CH)}
 ans['outputFormation']=paired(rows,lambda z:z['conditionalFormationRMS'][p])
 ans['correctComponentsDirectAnchor']=avg(rows,lambda z:z['correctComponentFraction'][p]).tolist()
 ans['correctFullIncrementDirectAnchor']=avg(rows,lambda z:z['correctFullIncrementFraction'][p]).tolist()
 def half_sign(z,i,h):
  x=z['old']['policies'][p]['halves'][h]['channels'][i]['rms'];y=z['halves'][h][p][i]
  return -1 if y<x-1e-12*max(x,y)else 1 if y>x+1e-12*max(x,y)else 0
 ans['halfAgreement']={}
 for i in (0,2,3):
  ans['halfAgreement'][CH[i]]=avg(rows,lambda z:[half_sign(z,i,0)==half_sign(z,i,1),
       half_sign(z,i,0)==half_sign(z,i,1)==-1,
       half_sign(z,i,0)*half_sign(z,i,1)==-1]).tolist()
 return ans
analytic=read(ROOT/'analytic-cells.json.gz')
for fmt in FORMATS:
 q=str(fmt);old=read(ROOT/f'compact{fmt}-cells.json.gz')
 O={(z['model'],z['method'],z['step']):z for z in old['cells']}
 P0=read(L/f'local{fmt}-anchor-cells.json.gz');rows=[dict(z,old=O[z['model'],z['method'],z['step']])for z in P0['cells']]
 assert len(rows)==len(O)==880;S['reports']['local'+q]=P0['report']
 M=mode_sets(rows,fmt);S['local'][q]={}
 for name,Z in M.items():
  if not Z:continue
  d={'coefficientIncrement':paired(Z,lambda z:(z['old']['coefficient'][0]['rms'],z['coefficient'][0])),
     'coefficientState':paired(Z,lambda z:(z['old']['coefficient'][1]['rms'],z['coefficient'][1])),
     'policies':{str(p):local_panel(Z,p)for p in range(4)}}
  S['local'][q][name]=d
 # Entire-domain and constructor-family exclusions on separate and fused-sum policies.
 for p in (0,1):
  for channel,i in [('outputFormation',None),('arithmeticIncrement',0),('combinedIncrement',2),('combinedStoredState',3)]:
   fn=(lambda z:z['conditionalFormationRMS'][p])if i is None else (lambda z:(z['old']['policies'][p]['channels'][i]['rms'],z['channels'][p][i]))
   for name,key in [('family',lambda z:METHODS[z['method']]['family']),('domain',lambda z:MOD[z['model']]['broad_domain'])]:
    L0=[paired([z for z in rows if key(z)!=k],fn)for k in {key(z)for z in rows}]
    S['leaveOut']['/'.join((q,str(p),channel,name))]={'medianRange':[min(z['anchorOverDirect10_50_90'][1]for z in L0),max(z['anchorOverDirect10_50_90'][1]for z in L0)],
      'improvementRange':[min(z['materialBetter']for z in L0),max(z['materialBetter']for z in L0)]}
 # Analytic true-flow local cells (one nonautonomous model; same units).
 trueOld={(r['method'],r['step']):r['RMS']for r in analytic['local'+q]['cells']}
 TR=[dict(z,trueOld=trueOld[z['method'],z['step']])for z in rows if 'trueFlowRMS'in z]
 assert len(TR)==len(trueOld)
 S['trueFlow']['local'+q]={}
 for mode,Z in [('all',TR),('base',[z for z in TR if z['step']<2]),('small',[z for z in TR if z['step']>=2])]:
  S['trueFlow']['local'+q][mode]={str(p):{f'{name}{out}':paired(Z,lambda z,i=i,j=j:(z['trueOld'][p][j][i],z['trueFlowRMS'][p][j][i]))
      for j,out in enumerate(('Increment','State'))for i,name in enumerate(('truncation','coefficient','arithmetic','total'))}for p in range(4)}
 # Global trajectory endpoint comparisons. Archive references are per-state.
 old=read(ROOT/f'global{fmt}-cells.json.gz')
 O={(z['model'],z['method'],z['step'],z['state']):z for z in old['cells']}
 P1=read(L/f'global{fmt}-anchor-cells.json.gz');rows=[dict(z,old=O[z['model'],z['method'],z['step'],z['state']])for z in P1['cells']]
 assert len(rows)==len(O)==144;S['reports']['global'+q]=P1['report']
 S['global'][q]={}
 for N in ('all',16,64,256):
  Z=[z for z in rows if N=='all'or z['N']==N]
  d={}
  for p in range(4):
   d[str(p)]={c:paired(Z,lambda z,i=i:(np.linalg.norm(z['old']['channels'][p][i]),z['channels'][p][i]))for i,c in enumerate(CH)}
  d['coefficientState']=paired(Z,lambda z:(np.linalg.norm(z['old']['coefficient'][1]),z['coefficient'][1]))
  S['global'][q][str(N)]=d
 # Analytic exact-flow trajectories aggregate over the same two states.
 TR=defaultdict(list)
 for z in rows:
  if 'trueFlow'in z:TR[z['method'],z['N']].append(z)
 AO={(z['method'],z['steps']):z['RMS']for z in analytic['global'+q]['cells']}
 W=[]
 for (m,n),Z in TR.items():
  assert len(Z)==2
  W.append({'model':Z[0]['model'],'method':m,'N':n,'new':np.sqrt(np.mean(np.asarray([z['trueFlow']for z in Z],float)**2,axis=0)).tolist(),'old':AO[m,n]})
 S['trueFlow']['global'+q]={}
 for N in ('all',16,64,256):
  Z=[z for z in W if N=='all'or z['N']==N]
  S['trueFlow']['global'+q][str(N)]={str(p):{name:paired(Z,lambda z,i=i:(z['old'][p][i],z['new'][p][i]))
       for i,name in enumerate(('exactGridTruncation','clockGrid','coefficient','arithmetic','total'))}for p in range(4)}
with gzip.GzipFile(L/'summary.json.gz','wb',mtime=0)as f:f.write((json.dumps(S,sort_keys=True,indent=1,allow_nan=False)+'\n').encode())
for q in ('32','64'):
 print(q,'report',S['reports']['local'+q],S['reports']['global'+q])
 for p in ('0','1','2','3'):
  t=S['local'][q]['all']['policies'][p]
  print(q,p,'all local',{k:(v['anchorOverDirect10_50_90'][1],round(v['materialBetter'],4),round(v['materialWorse'],4))for k,v in t.items()if isinstance(v,dict)and'anchorOverDirect10_50_90'in v},'correct',t['correctComponentsDirectAnchor'])
  for N in ('16','64','256'):
   G=S['global'][q][N][p]
   print(q,p,N,{k:(v['anchorOverDirect10_50_90'][1],round(v['materialBetter'],4),round(v['materialWorse'],4))for k,v in G.items()if k.endswith('State')})
