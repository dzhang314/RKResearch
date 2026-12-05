#!/usr/bin/env python3
"""Balanced no-fit Pareto/precision comparisons; finite grid, whole-model holdouts."""
from families import *
import numpy as np,itertools,collections,argparse
D=json.loads((BASE/'design.json').read_text());M=json.loads((BASE/'models.json').read_text());N=gzread(BASE/'tableaux.json.gz')
ALG=gzread(BASE/'algebra.json.gz');SG=gzread(BASE/'scalar-grouped.json.gz')
QPS=D['precisions'];POL=('raw','sameGrouped','groupedIntent');MID={m['id']:m for m in M}
def log(x):return math.log2(x)if x and x>0 else -float('inf')
def logsum(z):
 a=max(z)
 return a+math.log2(sum(2**(x-a)for x in z))if math.isfinite(a)else a
def meansq(z):return logsum([2*x for x in z])/2
def finite(x):return float(x)if math.isfinite(x)else None
def quant(x):
 z=[v for v in x if v is not None and math.isfinite(v)]
 return [float(a)for a in np.quantile(z,[.1,.5,.9])]if z else None
def weights(ms):
 c=Counter(MID[m]['broad_domain']for m in ms);return {m:1/len(c)/c[MID[m]['broad_domain']]for m in ms}
def avg(v,ms):
 w=weights(ms);return sum(w[m]*v[m]for m in ms)
def choose(z):return min(z,key=lambda k:(z[k],-float(Q(N[k].get('eps','1'))),k))
def eps(n):return -math.log2(float(Q(N[n]['eps'])))
def val(c,p,q,ch,k=0,half=None):
 z=c['formats'][str(q)][p];r=z['all']if half is None else z['halves'][half]
 return r[ch][k]if r[ch][k] is not None else -float('inf')
def ideal(c,k=0):return c['ideal']['all'][0][k]
def fmt(n,q,p):return ALG[n]['formats'][str(q)]['groupedIntent'if p=='groupedIntent'else 'raw']
def KC(n,q,p,h):
 return (fmt(n,q,p)['scalarEnergy'][h]if p=='raw'else SG[n]['formats'][str(q)][p][h])
def proxy(n,q,p,h,kind):
 x=N[n];a=fmt(n,q,p);hh=float(Q(h));lg=math.log2(hh);p0=x['target']
 if kind=='delta-q':return log(max(a['residualByGrade'][:p0]))
 if kind=='balance':
  # Deliberately no fit: unit constants with asymptotic rates; no tail.
  ee=eps(n);r=x['leadingRate'];k=x['firstDefectGrade']
  z=[(k-1)*lg-r*ee,-q+ee]
  if p=='raw' or x['family']=='p5-H':z.append(-q+lg+2*ee)
  return logsum(z)
 if kind=='grade-aware':
  k=KC(n,q,p,h)
  if k is None:return float('inf')
  z=[log(v)+j*lg for j,v in enumerate(a['conventionalByGrade'])]
  return meansq(z+[log(k)-q])
 raise ValueError(kind)
def setup():
 C={};report={};tr={};refRatio=0.;counts=0;H=[]
 for m in M:
  name=m['id'];i=m['index'];truth=gzread(BASE/f'truth-{i:02d}.json.gz')
  for j,h in enumerate(m['hs']):
   z=gzread(BASE/f'run-{i:02d}-{j}.json.gz');assert z['model']==name and z['h']==h
   C.update({(name,j,a['method']):a for a in z['cells']})
   report[name+'/'+str(j)]=z['report']
   # An independent bound on every grouped/ungrouped RMS truth uncertainty.
   # Use each state's exact certified coordinate radius, divide by increment
   # or state norm of polynomial endpoint, then bound the RMS perturbation.
   with G.context(precision=448):
    W=[[],[]]
    for a in truth['references']:
     if a['step']!=j:continue
     y=list(map(Q,m['frozenStates'][a['state']]));v=list(map(Q,a['endpoint']))
     rad=G.mpfr(Q(a['certifiedRadiusUpper']))*G.sqrt(len(y))
     for k,w in enumerate((tuple(b-a0 for a0,b in zip(y,v)),v)):
      den=G.sqrt(sum(G.mpfr(x)*G.mpfr(x)for x in w));W[k].append((rad/den)**2)
    L=[float(G.log2(sum(w)/len(w))/2)for w in W]
   for k in (0,1):
    mn=min(val(a,p,q,2,k)for a in z['cells']for q in QPS for p in a['formats'][str(q)])
    refRatio=max(refRatio,2**(L[k]-mn))
 assert refRatio<1e-8,refRatio
 return C,report,refRatio
def optima(C):
 disc=D['discovery'];hold=D['holdout'];ans={};DETAIL={}
 for f,methods in D['groups'].items():
  rows=[];p0=FAMILIES[f][0]
  lo=[n for n in D['ordinaryControls']if N[n]['order']==p0-1 and len(N[n]['b'])<=p0]
  hi=[n for n in D['ordinaryControls']if N[n]['order']==p0]
  for q,j,p in itertools.product(QPS,range(3),POL):
   for k in (0,1):
    def A(n,ms,ch=2):
     return avg({m:val(C[m,j,n],p if N[n]['kind']=='near'else 'raw',q,ch,k)for m in ms},ms)
    a={n:A(n,disc)for n in methods};b={n:A(n,hold)for n in methods}
    a0=choose(a);b0=choose(b);sel={'discovery':a0,'holdoutOracle':b0}
    # Exactly the same score is used without fitting/observing any error.
    for kind in ('delta-q','balance','grade-aware'):
     v={n:avg({m:proxy(n,q,p,MID[m]['hs'][j],kind)for m in disc},disc)for n in methods}
     sel[kind]=choose(v)
    # Ideal exact-arithmetic optimal epsilon alone is not an arithmetic optimum.
    v={n:avg({m:ideal(C[m,j,n],k)for m in disc},disc)for n in methods};sel['idealOnly']=choose(v)
    z0={s:{'method':n,'negativeLog2Epsilon':eps(n),'holdoutLog2Error':b[n],
            'holdoutLog2Regret':b[n]-b[b0]}for s,n in sel.items()}
    # Pareto front of actual stored algebraic residual and heldout total error.
    P=[(proxy(n,q,p,'1/32','delta-q'),b[n],n)for n in methods]
    P.sort();best=math.inf;front=[]
    for x,y,n in P:
     if y<best-1e-12:front.append(n);best=y
    o=dict(q=q,step=j,policy=p,output=k,selections=z0,paretoPointCount=len(front),pareto=front)
    for key,nn in [('lowerOrder',lo),('higherOrder',hi)]:
     if nn:
      v={n:A(n,disc)for n in nn};n0=choose(v)
      o[key]={'method':n0,'nearMinusOrdinaryLog2':b[a0]-A(n0,hold)}
    # At discovery-selected eps: separate error channels; geometric mean excludes
    # exact zeros only where a logarithm cannot be formed.
    o['selectedChannelLogs']={ch:avg({m:val(C[m,j,a0],p,q,c,k)for m in hold},hold)
                                for c,ch in enumerate(('coefficient','arithmetic','total'))}
    o['selectedChannelLogs']['ideal']=avg({m:ideal(C[m,j,a0],k)for m in hold},hold)
    o['selectedChannelLogs']={ch:finite(u)for ch,u in o['selectedChannelLogs'].items()}
    rows.append(o)
  # Summaries over q/h conditions (not independent ODE count).
  z={}
  for p in POL:
   y=[x for x in rows if x['policy']==p and x['output']==0]
   for k in (0,1):
    yy=[x for x in rows if x['policy']==p and x['output']==k]
    zz={'regretLog2Q10MedianQ90':{c:quant([u['selections'][c]['holdoutLog2Regret']for u in yy])for c in yy[0]['selections']},
        'nearMinusOrdinaryLog2':{a:quant([u[a]['nearMinusOrdinaryLog2']for u in yy])for a in ('lowerOrder','higherOrder')},
        'fractionNearBetter':{a:float(np.mean([u[a]['nearMinusOrdinaryLog2']<0 for u in yy]))for a in ('lowerOrder','higherOrder')},
        'gridBoundaryFraction':float(np.mean([N[u['selections']['discovery']['method']]['exponent']in (4,44)for u in yy]))}
    z[p+'/'+str(k)]=zz
  ans[f]={'rows':rows,'summary':z}
 return ans
def slope_panel(C):
 out={}
 for f,nn in D['groups'].items():
  if f=='p5-H':continue
  z={}
  for pol in POL:
   # Precliff double-amplification region: eps <= h/16 and
   # q - 2*(-log2 eps) >= 12; at least 4 grid points per line.
   slopes=collections.defaultdict(list);pair=collections.defaultdict(list);absrat=collections.defaultdict(list);comparison=[]
   for m,j,q,phase in itertools.product(D['models'],range(3),QPS,D['epsilonPhaseMultipliers']):
    h=MID[m]['hs'][j];hlog=log(float(Q(h)));keys=[n for n in nn if N[n]['phase']==phase and eps(n)>=-hlog+4 and q-2*eps(n)>=12]
    keys.sort(key=eps)
    if len(keys)<4:continue
    E=np.array([val(C[m,j,n],pol,q,1,0)+q for n in keys]);X=np.array([eps(n)for n in keys])
    if not np.all(np.isfinite(E)):continue
    scores={'M':np.array([log(fmt(n,q,pol)['maxCoefficient'])for n in keys]),
            'H':np.array([log(fmt(n,q,pol)['internalJoint'])for n in keys]),
            'k2':np.array([log(fmt(n,q,pol)['k2'])for n in keys]),
            'K':np.array([log(KC(n,q,pol,h))for n in keys])}
    # Within a line use slopes/adjacent differences, not large far-apart
    # pair count. Equal each model line in aggregate; descriptive.
    slopes['observed'].append(float(np.polyfit(X,E,1)[0]))
    for k,w in scores.items():
     if not np.all(np.isfinite(w)):continue
     slopes[k].append(float(np.polyfit(X,w,1)[0]))
     a=np.diff(E);b=np.diff(w);pair[k].append((float(np.mean((a-b)**2)),float(np.mean(a*a))))
    c=np.array([val(C[m,j,n],pol,q,0,0)+q for n in keys])
    if np.all(np.isfinite(c)):slopes['coefficient'].append(float(np.polyfit(X,c,1)[0]))
   z[pol]={'slopeQ10MedianQ90':{k:quant(v)for k,v in slopes.items()},
     'adjacentLogRatioSkill':{k:1-sum(x for x,y in v)/sum(y for x,y in v)for k,v in pair.items()if sum(y for x,y in v)>0},
     'lines':len(slopes['observed'])}
  out[f]=z
 return out
def compare(C,O):
 out={}
 for f,nn in D['groups'].items():
  a=[];b=[];c=[];d=[]
  for m,j,q in itertools.product(D['models'],range(3),QPS):
   h=MID[m]['hs'][j];lines=[n for n in nn if q-2*eps(n)>=12]
   for n in lines:
    x=C[m,j,n];v=[val(x,p,q,1)for p in POL];co=[val(x,p,q,0)for p in POL]
    if all(math.isfinite(y)for y in v):a.append(v[1]-v[0]);b.append(v[2]-v[0])
    if all(math.isfinite(y)for y in co):c.append(co[2]-co[0])
    d.append((m,j,q,n))
  z=O[f]['rows'];by={(x['q'],x['step'],x['policy'],x['output']):x for x in z}
  R=[]
  for q,j in itertools.product(QPS,range(3)):
   y=by[q,j,'raw',0]['selections']['discovery']['holdoutLog2Error'];v=by[q,j,'groupedIntent',0]['selections']['discovery']['holdoutLog2Error']
   R.append(v-y)
  out[f]={'sameMapGroupedMinusRawArithmeticLog2':quant(a),'intendedGroupedMinusRawArithmeticLog2':quant(b),
          'intendedGroupedMinusRawCoefficientLog2':quant(c),'comparisonCells':len(d),
          'bestHeldoutGroupedMinusBestRawLog2':quant(R),
          'fractionGroupedBetter':float(np.mean([x<0 for x in R]))}
 return out
def special(C):
 o={}
 for j in range(3):
  q0='p5-exact4::1::4';q1='p5-relaxed::1::4'
  o['relaxedVsExact4IdealStep'+str(j)]=quant([ideal(C[m,j,q1])-ideal(C[m,j,q0])for m in D['models']])
 for m in ('ou-second-moment','coupled-modal-beam','rosenbrock-gradient'):
  o['H/'+m]=[[i,ideal(C[m,0,f'p5-H::1::{i}'])]for i in (4,8,16,24,32,44)]
  o['coalescent/'+m]=[[i,ideal(C[m,0,f'p5-exact4::1::{i}'])]for i in (4,8,16,24,32,44)]
 return o
def main():
 C,rep,rad=setup();O=optima(C);S=slope_panel(C);R=compare(C,O);Q0=special(C)
 out={'counts':{'actualStepRecords':sum(r['actualStepRecords']for r in rep.values()),'HPChecks':sum(r['HPChecks']for r in rep.values()),'maxRelativeHPReplay':max(r['maxRelativeHPReplay']for r in rep.values()),'maxReferenceUncertaintyOverRawActual':max(r['maxReferenceUncertaintyOverActual']for r in rep.values()),'maxReferenceRMSPerturbationOverAllChannels':rad},
      'optima':O,'conditionSlopes':S,'representationComparisons':R,'special':Q0,'blockReports':rep}
 gzwrite(BASE/'summary.json.gz',out);print('counts',out['counts'])
 for f,z in O.items():
  print('\n',f,flush=True)
  for a in POL:
   print(a,'inc',z['summary'][a+'/0'])
   rows=[x for x in z['rows']if x['policy']==a and x['output']==0 and x['step']==0]
   print('coarse selected eps exponent',[(x['q'],round(x['selections']['discovery']['negativeLog2Epsilon'],2),round(x['selections']['discovery']['holdoutLog2Error'],2))for x in rows])
  if f in S:print('slopes',S[f])
  print('repr',R[f])
 print('special',Q0)
if __name__=='__main__':main()
