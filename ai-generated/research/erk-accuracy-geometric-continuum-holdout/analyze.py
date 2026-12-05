"""Frozen no-fit, domain/pedigree-balanced heldout comparison; no repeated solves."""
from core import *
from itertools import combinations
from collections import defaultdict
import numpy as np
from models import models
S=gzread(BASE/'scores.json.gz');T=gzread(BASE/'tableaux.json.gz');P=gzread(BASE/'predictions.json.gz');O=gzread(BASE/'observations.json.gz')
M={m['id']:m for m in models()};V={z['id']:z for z in P};B={z['id']:z for z in O}
OD={(z['id'],r['state'],r['step'],r['method']):r for z in O for r in z['observations']}
def predscore(z):
 out={prefix+key:v for prefix,n in [('relative',z['relativeNorms']),('conventional',z['conventionalNorms'])]for key,v in n.items()}
 R=list(map(Q,z['R']));p=z['order'];w=R[p+1]if len(R)>p+1 else Q(0)
 out['principalChainRelative']=float(abs(w*math.factorial(p+1)-1))
 return out
SCORE={k:predscore(z)for k,z in S.items()}
def prediction(a,b,grade=None):
 if a<0 or b<0:raise ValueError('score sign')
 d=math.log2(a/b)if a>0 and b>0 else None
 rank=(a>b)-(a<b)
 return d,rank
def lexrank(ka,a,kb,b):
 return (kb>ka)-(kb<ka) if ka!=kb else (a>b)-(a<b)
def errratio(a,b):
 if a<=0 or b<=0:return None
 return math.log2(a/b)
def group_pairs(names,p4=False):
 Z=defaultdict(list)
 for a,b in combinations(sorted(names),2):
  A,B=sorted((S[a]['family'],S[b]['family']))
  if p4:Z[a,b].append((a,b))
  elif A!=B:Z[A,B].append((a,b))
 return Z
def eligible(mode,p):
 return [k for k,z in S.items()if z['order']==p and (mode=='all' or mode=='p4-fixed-R' and z['group']=='p4-optima' or mode=='published' and z['group']=='published')]
def base_row(m,step,pair,w,truth,pr,**kw):
 return {'model':m,'step':step,'pair':list(pair),'w':w,'y':truth,'pred':pr,**kw}
def rows(mode,p,channel):
 names=eligible(mode,p);groups=group_pairs(names,p==4);N=len(groups);out=[]
 if not N:return out
 for m in M:
  h=3;states=len(M[m]['states']);qset=(11,24,53)
  for g,ps in groups.items():
   W=1/(len(M)*N*len(ps))
   for a,b in ps:
    if channel=='truncation':
     for i in range(states):
      for j in range(h):
       x,y=OD[m,i,j,a],OD[m,i,j,b]
       assert not (x['intendedInvalidStages']or y['intendedInvalidStages'])
       px=V[m]['states'][i]['predictions'][a][j];py=V[m]['states'][i]['predictions'][b][j]
       Y=errratio(x['truncation'],y['truncation'])
       pr={k:prediction(u,SCORE[b][k])for k,u in SCORE[a].items()}
       for k in ('principal','twoGrade'):pr[k]=prediction(px[k],py[k])
       ea,eb=S[a]['linearOrder'],S[b]['linearOrder'];fa,fb=abs(float(Q(S[a]['firstChainRelative']))),abs(float(Q(S[b]['firstChainRelative'])))
       pr['linearOrderThenMagnitude']=(prediction(fa,fb)[0]if ea==eb else None,lexrank(ea,fa,eb,fb))
       out.append(base_row(m,j,(a,b),W/(states*h),Y,pr))
    elif channel=='coefficient':
     for i in range(states):
      for j in range(h):
       x,y=OD[m,i,j,a],OD[m,i,j,b]
       for q in qset:
        qs=str(q);u,v=x['format'][qs],y['format'][qs]
        assert not (any(u['bad'])or any(v['bad']))
        Y=errratio(u['coefficient'],v['coefficient'])
        A,B=S[a]['format'][qs],S[b]['format'][qs];ka,kb=A['leadingGrade'],B['leadingGrade'];da,db=map(lambda z:float(Q(z['leadingMagnitude'])),(A,B))
        x0=V[m]['states'][i]['predictions'][a][j]['signedLeak3/'+qs];y0=V[m]['states'][i]['predictions'][b][j]['signedLeak3/'+qs]
        pr={'leadingGradeMagnitude':(prediction(da,db)[0]if ka==kb else None,lexrank(ka,da,kb,db)),
            'signedLeak3':prediction(x0,y0)}
        out.append(base_row(m,j,(a,b),W/(states*h*len(qset)),Y,pr,q=q,sameGrade=ka==kb))
    else:
     assert channel in ('arithmetic','oracleArithmetic','storedArithmetic')
     # Actual RMS over the same six exact starting states, never individual-step ranking.
     for j in range(h):
      for q in qset:
       qs=str(q);A,B=S[a]['format'][qs],S[b]['format'][qs]
       col={'arithmetic':'arithmeticNormalized','oracleArithmetic':'oracleNormalized','storedArithmetic':'storedArithmetic'}[channel]
       R=[]
       for k in (a,b):
        o=[OD[m,i,j,k]['format'][qs]for i in range(states)]
        assert not any(any(z['bad'])for z in o)
        R.append(math.sqrt(sum(z[col]**2 for z in o)/states))
       Y=errratio(*R);rho=sum(z[qs]['rho']for z in B0[m]['contexts'])/states
       def e(z):return math.sqrt((float(Q(z['outputEnergySquared']))+rho*float(Q(z['stageEnergySquared']))+float(Q(z['storeEnergySquared'])))/6)
       pr={k:prediction(A[k],B[k])for k in ('K0','sumB','maxA','pathUnitMajorant')}
       pr['contextEnergy']=prediction(e(A),e(B))
       out.append(base_row(m,j,(a,b),W/(h*len(qset)),Y,pr,q=q))
 return out
B0=B
def metric(R,key):
 base=err=rank=rankw=fw=aw=tw=0.;N=0;zero=0
 for r in R:
  y=r['y'];q,d=r['pred'][key];w=r['w'];aw+=w
  if y is None:zero+=1;continue
  tw+=w
  if q is not None:
   err+=w*(q-y)**2;base+=w*y*y;fw+=w;N+=1
  if abs(y)>1e-12:
   rankw+=w;rank+=w*(0.5 if not d else float((y>0)==(d>0)))
 return {'skill':1-err/base if base>0 else None,'rank':rank/rankw if rankw>0 else None,
   'finitePairCount':N,'finiteCoverage':fw/aw if aw else None,'truthPositiveCoverage':tw/aw if aw else None,'truthZeroCount':zero,'rankWeight':rankw}
def summarize(R):
 if not R:return {}
 keys=list(R[0]['pred']);out={}
 models=sorted({r['model']for r in R});fam=sorted({S[k]['family']for r in R for k in r['pair']})
 for key in keys:
  z=metric(R,key);z['byModel']={m:metric([r for r in R if r['model']==m],key)for m in models}
  z['byStep']={str(j):metric([r for r in R if r['step']==j],key)for j in (0,1,2)}
  for label,F in [('leaveModelOut',[metric([r for r in R if r['model']!=m],key)for m in models]),
                  ('leaveFamilyOut',[metric([r for r in R if all(S[k]['family']!=f for k in r['pair'])],key)for f in fam])]:
   a=[x['skill']for x in F if x['skill'] is not None];b=[x['rank']for x in F if x['rank'] is not None]
   z[label]={'skillRange':[min(a),max(a)]if a else None,'rankRange':[min(b),max(b)]if b else None,'nonempty':len(a)}
  if 'q'in R[0]:z['byPrecision']={str(q):metric([r for r in R if r['q']==q],key)for q in (11,24,53)}
  out[key]=z
 return out

def calibration():
 # Only published tables; each RMS cell consists of six nested states.
 out={}
 for p in range(5,9):
  groups={}
  for mid,z in B0.items():
   vals=[]
   for k,s in S.items():
    if s['order']!=p or s['group']!='published':continue
    for j in range(3):
     for q in (11,24,53):
      qs=str(q);A=s['format'][qs];rho=sum(v[qs]['rho']for v in z['contexts'])/6
      pred=math.sqrt((float(Q(A['outputEnergySquared']))+rho*float(Q(A['stageEnergySquared']))+float(Q(A['storeEnergySquared'])))/6)
      o=[OD[mid,i,j,k]['format'][qs]for i in range(6)]
      vals.append([math.sqrt(sum(v[col]**2 for v in o)/6)/pred for col in ('oracleNormalized','arithmeticNormalized')])
   groups[mid]=vals
  a=np.asarray([v for l in groups.values()for v in l])
  out[str(p)]={'contextActualToPredictedQuantiles':np.quantile(a,[.1,.5,.9],axis=0).tolist(),
     'modelMedians':{m:np.median(v,axis=0).tolist()for m,v in groups.items()},'columns':['oracle','full RHS']}
 return out
def special_comparisons():
    v={}
    for q in (11,24,53):
        U={}
        for j in range(3):
            Z=[]
            for m in M:
                for i in range(6):
                    a,b=[OD[m,i,j,k]['format'][str(q)]for k in ('classical','three-eighths')]
                    Z.append([a[k]/b[k]for k in ('coefficient','totalIncrement','arithmetic','storedTotal')])
            U[str(j)]=np.median(np.array(Z),axis=0).tolist()
        v[str(q)]=U
    r={}
    for k,z in S.items():
        if z['group'] not in ('research','source-audit control'):continue
        p=z['order'];P=[n for n,w in S.items()if w['order']==p and w['group']=='published'];Z=[]
        for m in M:
            for i in range(6):
                for j in range(3):
                    a=OD[m,i,j,k]
                    Z.append([a['truncation']/np.median([OD[m,i,j,n]['truncation']for n in P]),
                      a['format']['53']['arithmeticNormalized']/np.median([OD[m,i,j,n]['format']['53']['arithmeticNormalized']for n in P])])
        r[k]={'referenceOutputs':P,'q53ArithmeticVsMedianPublishedAndTruncationQuantiles':np.quantile(np.array(Z),[.1,.5,.9],axis=0).tolist(),
          'columns':['exact truncation','q53 full arithmetic normalized RMS per state']}
    return {'classicalDividedByThreeEighths':{'columns':['coefficient','total increment','arithmetic','stored total'],'mediansByPrecisionAndStep':v},
      'researchAndSourceAudit':r}


def main():
 U={};nc=0
 for mode,ps in [('published',range(5,9)),('p4-fixed-R',(4,)),('all',range(5,9))]:
  V={};U[mode]=V
  for p in ps:
   C={};V[str(p)]=C
   for ch in ('truncation','coefficient','arithmetic','oracleArithmetic','storedArithmetic'):
    R=rows(mode,p,ch);C[ch]=summarize(R);nc+=len(R)
    if mode in ('published','p4-fixed-R')and ch in ('truncation','coefficient','oracleArithmetic'):
     print(mode,p,ch,{k:(round(v['skill'],5)if v['skill']is not None else None,round(v['rank'],5)if v['rank']is not None else None,round(v['finiteCoverage'],4)if v['finiteCoverage']is not None else None)for k,v in C[ch].items()},flush=True)
 X={'tables':U,'calibration':calibration(),'pairComparisons':nc,'specialComparisons':special_comparisons(),'scope':'Each mechanism equally weighted, each distinct broad pedigree pair equal weight, each pair of formula entries within pedigree pair equal weight, then nested states/steps/formats. Non-fit log2 ratios; baseline equal errors; no arbitrary imputation of zero. One-step local RMS; no population inference.'}
 gzwrite(BASE/'summary.json.gz',X)
if __name__=='__main__':main()
