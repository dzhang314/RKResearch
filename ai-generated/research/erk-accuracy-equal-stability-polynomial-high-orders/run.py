"""Exact-R affine audit and fixed-step actual/reference maps on frozen models."""
from core import *
from rkstep import Program,cast,rawrep,runraw
import argparse,time
DES=json.loads((BASE/'design.json').read_text());TABS=gzread(BASE/'tableaux.json.gz');MODELS=json.loads((BASE/'models.json').read_text())
QPS=(24,53,113);HP=448
def rr(T):return rawrep(cast(T))
def ss(v):return sum(x*x for x in v)
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def hp(T,P,y,h,q):
 with G.context(precision=q):
  Y=tuple(map(G.mpfr,y));v=runraw(rr(T),P,Y,G.mpfr(h));return v,add(Y,v)
def step(Trep,P,y,h,q):
 with G.context(precision=q):
  Y=tuple(map(G.mpfr,y));v=runraw(Trep,P,Y,G.mpfr(h));return v,add(Y,v)
def exact_affine(T,P,y,h):
 # Direct rational arithmetic on the complete tableau, independent of R check.
 A,b=T;K=[];d=len(y)
 for r in A:
  v=tuple(y[i]+h*sum(a*K[j][i]for j,a in enumerate(r)if a)for i in range(d))
  K.append(P.calc(Q(0),v,consts=Q))
 return tuple(h*sum(a*K[j][i]for j,a in enumerate(b)if a)for i in range(d))
def logrel(v,den):
 w=ss(v)
 return float(G.log2(w/den)/2)if w else None
def block(m):
 P=Program(m);mi=m['index'];d=m['physicalDimension'];truth=gzread(BASE/f'truth-{mi:02d}.json.gz');refs={(v['step'],v['state']):v for v in truth['references']}
 R={};reports={'actualSteps':0,'HPReplays':0,'maxHPRelativeReplay':0.,'affineExactEqualities':0,'maxReferenceOverIdeal':0.,'unresolvedIdeal':0}
 start=time.monotonic()
 # Exact all-polynomial equalities on affine autonomous OU; no floating tolerance.
 if m['id']=='ou-second-moment':
  for j,h in enumerate(map(Q,m['hs'])):
   for z in m['frozenStates']:
    y=tuple(map(Q,z))
    for p in DES['orders']:
     N=[n for n,v in TABS.items()if v['p']==p and v['kind']=='matched']
     a=exact_affine(load(TABS[N[0]]),P,y,h)
     for n in N[1:]:assert exact_affine(load(TABS[n]),P,y,h)==a;reports['affineExactEqualities']+=1
    a,b=DES['naturalPair'];assert exact_affine(load(TABS[a]),P,y,h)==exact_affine(load(TABS[b]),P,y,h);reports['affineExactEqualities']+=1
 with G.context(precision=576):
  for n,z in TABS.items():
   T=load(z);rounds={q:roundT(T,q)for q in QPS};ar={}
   for q in QPS:
    with G.context(precision=q):ar[q]=rr(rounds[q])
   with G.context(precision=HP):
    H0=rr(T);HR={q:rr(v)for q,v in rounds.items()}
   rows=[]
   for j,h in enumerate(map(Q,m['hs'])):
    for i,y0 in enumerate(m['frozenStates']):
     y=tuple(map(Q,y0));x=tuple(map(Q,refs[j,i]['endpoint']));inc=tuple(a-b for a,b in zip(x,y))
     # Physical components only for augmented clock.
     X=[tuple(map(G.mpfr,inc[:d])),tuple(map(G.mpfr,x[:d]))];den=[ss(v)for v in X];assert all(v>0 for v in den)
     rad=G.mpfr(Q(refs[j,i]['certifiedRadiusUpper']))*G.sqrt(d)
     U=step(H0,P,y,h,HP);E=sub(U[0][:d],X[0]);norm=G.sqrt(ss(E))
     if norm:
      ratio=float(rad/norm);reports['maxReferenceOverIdeal']=max(reports['maxReferenceOverIdeal'],ratio)
      if ratio>=1e-6:reports['unresolvedIdeal']+=1
     else:reports['unresolvedIdeal']+=1
     o={'step':j,'state':i,'idealError':list(map(str,map(Q,E))),
        'idealLog2Relative':[logrel(sub(U[k][:d],X[k]),den[k])for k in (0,1)],
        'referenceRadiusOverIdeal':float(rad/norm)if norm else None,'format':{}}
     if i==0 and j in (0,2):
      chk=hp(T,P,y,h,576)
      for a,b in zip(U,chk):reports['maxHPRelativeReplay']=max(reports['maxHPRelativeReplay'],float(G.sqrt(ss(sub(a,b))/max(ss(b),G.exp2(-600)))))
      reports['HPReplays']+=1
     for q in QPS:
      W=step(HR[q],P,y,h,HP);F=step(ar[q],P,y,h,q);reports['actualSteps']+=1
      if i==0 and j in (0,2)and q==53:
       chk=hp(rounds[q],P,y,h,576)
       for a,b in zip(W,chk):reports['maxHPRelativeReplay']=max(reports['maxHPRelativeReplay'],float(G.sqrt(ss(sub(a,b))/max(ss(b),G.exp2(-600)))))
       reports['HPReplays']+=1
      a=[];b=[];c=[]
      for k in (0,1):
       tr=sub(U[k][:d],X[k]);co=sub(W[k][:d],U[k][:d]);fp=sub(F[k][:d],W[k][:d]);tot=sub(F[k][:d],X[k])
       assert ss(sub(tot,add(add(tr,co),fp)))<=G.exp2(-1000)*max(1,ss(tr),ss(co),ss(fp),ss(tot))
       a.append(logrel(co,den[k]));b.append(logrel(fp,den[k]));c.append(logrel(tot,den[k]))
      o['format'][str(q)]={'log2RelativeErrors':[a,b,c]}
     rows.append(o)
   R[n]=rows
 assert reports['maxHPRelativeReplay']<2.**-270,(m['id'],reports)
 result={'id':m['id'],'rows':R,'report':reports};gzwrite(BASE/f'obs-{mi:02d}.json.gz',result)
 print(m['id'],reports,'seconds',round(time.monotonic()-start,1),flush=True)
def formats():
 o={}
 for n,z in TABS.items():
  T=load(z);r=poly(T);v={}
  for q in QPS:
   A,b=roundT(T,q);Q0=poly((A,b));p=z['p'];n0=max(len(r),len(Q0))
   e=[(Q0[i]if i<len(Q0)else 0)-(r[i]if i<len(r)else 0)for i in range(n0)]
   v[str(q)]={'roundedR':list(map(str,Q0)),'firstChainLeakage':next((i for i,x in enumerate(e)if x),None),
      'chainLeakageMaxThroughPplus1':float(max(abs(e[i])*math.factorial(i)for i in range(min(p+2,len(e))))),'consistencyLeakage':str(sum(b)-1)}
  o[n]=v
 dump(BASE/'format-polynomials.json',o)
def main():
 a=argparse.ArgumentParser();a.add_argument('--models',nargs='+',type=int);q=a.parse_args()
 for i in q.models if q.models is not None else range(len(MODELS)):
  if not (BASE/f'obs-{i:02d}.json.gz').exists():block(MODELS[i])
 if all((BASE/f'obs-{i:02d}.json.gz').exists()for i in range(len(MODELS))):formats()
if __name__=='__main__':main()
