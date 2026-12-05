"""Literal integer-cleared verification of base and corrected trees through p+2."""
from core import *
import time,argparse
D=json.loads((BASE/'design.json').read_text());TABS=gzread(BASE/'tableaux.json.gz')
def normdata(W,den,n):
 r=[Q(fac(t)*x-den,den)for t,x in zip(trees(n),W)]
 e=[x/(fac(t)*sym(t))for x,t in zip(r,trees(n))]
 idx=next(i for i,t in enumerate(trees(n))if height(t)==n)
 br=[x for i,x in enumerate(e)if i!=idx]
 return {'relativeMax':float(max(map(abs,r))),'relativeL2':math.sqrt(float(sum(x*x for x in r))),
    'conventionalL1':float(sum(map(abs,e))),'conventionalL2':math.sqrt(float(sum(x*x for x in e))),
    'conventionalLinf':float(max(map(abs,e))),'branchedL2':math.sqrt(float(sum(x*x for x in br))),
    'chainRelative':str(r[idx]),'nonzero':sum(bool(x)for x in r),'nonzeroBranched':sum(bool(x)for x in br)}
def hashrow(W):return hashlib.sha256('\n'.join(map(str,W)).encode()).hexdigest()
def parameters(T):
 A,b=T;s=len(b);v=[Q(1)]*s;P=[]
 for j in range(s):
  P.append(v);v=[sum(a*x for a,x in zip(r,v))for r in A]
 V=[];v=list(b)
 for j in range(s):
  V.append(v);v=[sum(A[i][j0]*v[i]for i in range(j0+1,s))for j0 in range(s)]
 return {'M':float(max(Q(1),*map(abs,b),*[abs(a)for r in A for a in r])),
   'H':float(max(Q(1),*[abs(a)for v in P+V for a in v])),'sumAbsB':float(sum(map(abs,b)))}
def verify_pair(n):
 z=TABS[n];p=z['p'];T=load(z);U=load(TABS[n+'/matched']);d=list(map(Q,TABS[n+'/matched']['deltaByHeight']))
 assert tuple(map(Q,z['R']))==poly(T),(n,'original scalar polynomial')
 assert tuple(map(Q,TABS[n+'/matched']['R']))==poly(U)==tuple(Q(1,math.factorial(j))for j in range(p+2)),(n,'matched scalar polynomial')
 start=time.monotonic();D1,W=scaled_weights(T,p+2);D2,Y=scaled_weights(U,p+2)
 ck=0;changed={}
 for grade,(a,b)in enumerate(zip(W,Y),1):
  d1=D1**grade;d2=D2**grade
  if grade<=p:
   assert all(fac(t)*x==d1 and fac(t)*y==d2 for t,x,y in zip(trees(grade),a,b)),(n,grade)
   ck+=len(a)
  c=0;ds={h:Z((d[h]if h<len(d)else Q(0))*d1*d2)for h in range(1,grade+1)}
  for t,x,y in zip(trees(grade),a,b):
   e=y*d1-x*d2;assert e==ds[height(t)],(n,t,e,ds[height(t)]);c+=bool(e)
  changed[str(grade)]=c
 assert normdata(W[p],D1**(p+1),p+1)['nonzero']>0
 assert normdata(Y[p],D2**(p+1),p+1)['nonzeroBranched']>0,(n,'corrected reaches higher order; separate classification required')
 # Principal nonchain identity also audited directly in full literal comparison.
 rec={'name':n,'order':p,'lowerConditionsEach':ck,'allCompared':sum(map(len,W)),
      'changedByGrade':changed,'baseDenominator':str(D1),'matchedDenominator':str(D2),
      'base':dict(parameters(T),principal=normdata(W[p],D1**(p+1),p+1),next=normdata(W[p+1],D1**(p+2),p+2),
                  integerProfileSHA256=[hashrow(v)for v in W]),
      'matched':dict(parameters(U),principal=normdata(Y[p],D2**(p+1),p+1),next=normdata(Y[p+1],D2**(p+2),p+2),
                  integerProfileSHA256=[hashrow(v)for v in Y])}
 data={'record':rec,'baseWeights':[list(map(str,v))for v in W[p:]],'baseD':str(D1)}
 i=D['baseMethods'].index(n);gzwrite(BASE/f'profile-{i:02d}.json.gz',data)
 print(n,p,'checks',rec['allCompared'],'extra stages',TABS[n+'/matched']['extraStages'],'principal branches',rec['matched']['principal']['nonzeroBranched'],'t',round(time.monotonic()-start,2),flush=True)
def main():
 a=argparse.ArgumentParser();a.add_argument('--orders',nargs='+',type=int);q=a.parse_args()
 for i,n in enumerate(D['baseMethods']):
  if q.orders is not None and TABS[n]['p']not in q.orders:continue
  if not (BASE/f'profile-{i:02d}.json.gz').exists():verify_pair(n)
 if all((BASE/f'profile-{i:02d}.json.gz').exists()for i in range(len(D['baseMethods']))):
  Z=[gzread(BASE/f'profile-{i:02d}.json.gz')['record']for i in range(len(D['baseMethods']))]
  assert TABS[D['naturalPair'][0]]['R']==TABS[D['naturalPair'][1]]['R']
  dump(BASE/'profile-summary.json',Z)
  print('all',sum(x['allCompared']for x in Z),'height-identity checks, both sides verified')
if __name__=='__main__':main()
