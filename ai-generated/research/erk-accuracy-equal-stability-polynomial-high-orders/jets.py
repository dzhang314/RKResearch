"""Exact elementary differential contractions and independent h-series replay."""
from core import *
from rkstep import Program
from truth import Poly
import itertools,time,argparse
DES=json.loads((BASE/'design.json').read_text());TABS=gzread(BASE/'tableaux.json.gz');MODELS=json.loads((BASE/'models.json').read_text())
def derivative(P,y):
 N=P.d;D={}
 for m in range(4):
  R=[]
  for row in P.rows:
   r={}
   for k,a in row.items():
    if len(k)<m:continue
    for ix in itertools.permutations(range(len(k)),m):
     q=tuple(k[i]for i in ix);v=a*math.prod(y[k[i]]for i in range(len(k))if i not in ix)
     r[q]=r.get(q,0)+v
   R.append(tuple((k,a)for k,a in r.items()if a))
  D[m]=R
 return D
def elementary(P,y,N=13):
 D=derivative(P,y);zero=(Q(0),)*P.d
 @cache
 def F(t):
  m=len(t)
  if m>=4:return zero
  z=[F(q)for q in t]
  if not all(any(w)for w in z):return zero
  if m==0:return tuple(sum(a for k,a in r)for r in D[0])
  if m==1:return tuple(sum(a*z[0][k[0]]for k,a in r)for r in D[1])
  if m==2:return tuple(sum(a*z[0][k[0]]*z[1][k[1]]for k,a in r)for r in D[2])
  return tuple(sum(a*z[0][k[0]]*z[1][k[1]]*z[2][k[2]]for k,a in r)for r in D[3])
 R={n:[(i,v)for i,t in enumerate(trees(n))if any(v:=F(t))]for n in range(8,N+1)}
 F.cache_clear();return R
def coefficients():
 O={}
 for i,n in enumerate(DES['baseMethods']):
  p=TABS[n]['p'];z=gzread(BASE/f'profile-{i:02d}.json.gz');D=Z(z['baseD']);C=[]
  for k,row in enumerate(z['baseWeights'],p+1):
   C.append([(Q(Z(x),D**k)-Q(1,fac(t)))/sym(t)for x,t in zip(row,trees(k))])
  O[n]=C
  d=list(map(Q,TABS[n+'/matched']['deltaByHeight']))
  O[n+'/matched']=[[x+(d[height(t)]/sym(t)if height(t)<len(d)else 0)for x,t in zip(row,trees(k))]for k,row in enumerate(C,p+1)]
 return O
def contract(weights,Fs,d):
 out=[Q(0)]*d
 for i,v in Fs:
  a=weights[i]
  if a:
   for j,x in enumerate(v):
    if x:out[j]+=a*x
 return tuple(out)
def conv(a,b,n):
 r=[Q(0)]*(n+1)
 for i,x in enumerate(a[:n+1]):
  if x:
   for j,y in enumerate(b[:n+1-i]):
    if y:r[i+j]+=x*y
 return r
def field_series(P,X,n):
 V={():[Q(1)]+[Q(0)]*n};V.update({(i,):r for i,r in enumerate(X)})
 for k in P.mons:V[k]=conv(V[k[:-1]],X[k[-1]],n)
 out=[]
 for r in P.rows:
  z=[Q(0)]*(n+1)
  for k,a in r.items():
   for j,x in enumerate(V[k]):z[j]+=a*x
  out.append(z)
 return out
def taylor_exact(P,y,n):
 X=[[v]for v in y];V={k:[]for k in P.mons}
 def seq(k):return X[k[0]]if len(k)==1 else V[k]
 for j in range(n):
  for k in P.mons:
   a,b=seq(k[:-1]),X[k[-1]];V[k].append(sum(a[l]*b[j-l]for l in range(j+1)))
  def term(k):return seq(k)[j]if k else int(j==0)
  dx=[sum(a*term(k)for k,a in r.items())/(j+1)for r in P.rows]
  for a,b in zip(X,dx):a.append(Q(b))
 return X
def rk_series(T,P,y,N):
 A,b=T;K=[];d=P.d;n=N-1
 for row in A:
  x=[[a]+[Q(0)]*n for a in y]
  for j,a in enumerate(row):
   if a:
    for i in range(d):
     for k in range(1,n+1):x[i][k]+=a*K[j][i][k-1]
  K.append(field_series(P,x,n))
 x=[[a]+[Q(0)]*N for a in y]
 for j,a in enumerate(b):
  if a:
   for i in range(d):
    for k in range(1,N+1):x[i][k]+=a*K[j][i][k-1]
 return x
def run(m,W):
 P=Poly(Program(m));out=[];checks=0;counts={};start=time.monotonic()
 for i,q in enumerate(m['frozenStates']):
  y=tuple(map(Q,q));F=elementary(P,y)
  J={}
  for n,z in TABS.items():
   p=z['p'];C=[contract(e,F[k],P.d)for k,e in enumerate(W[n],p+1)];J[n]=[list(map(str,a))for a in C]
   if i==0 and (m['id']in ('coupled-modal-beam','noncommuting-linear-time')or z['base']in ('Fehlberg 7','ERK11-offmesh20')):
    T=load(z);U=rk_series(T,P,y,p+2);V=taylor_exact(P,y,p+2)
    for k in range(1,p+1):
     assert all(a[k]==b[k]for a,b in zip(U,V)),(m['id'],n,k)
    for k,c in enumerate(C,p+1):assert tuple(a[k]-b[k]for a,b in zip(U,V))==c,(m['id'],n,k)
    checks+=1
  counts[str(i)]={str(n):len(a)for n,a in F.items()};out.append(J)
 z={'id':m['id'],'signedContractions':out,'independentExactSeriesReplays':checks,'visibleTreeCounts':counts}
 gzwrite(BASE/f'jets-{m["index"]:02d}.json.gz',z)
 print(m['id'],'series checks',checks,'visible',counts['0'],'seconds',round(time.monotonic()-start,1),flush=True)
def main():
 a=argparse.ArgumentParser();a.add_argument('--models',nargs='+',type=int);q=a.parse_args();W=coefficients()
 for i in q.models if q.models is not None else range(len(MODELS)):
  if not (BASE/f'jets-{i:02d}.json.gz').exists():run(MODELS[i],W)
if __name__=='__main__':main()
