"""Exact rational repeated-direction jets and signed B-series contraction replay."""
from core import *
from models import *
import itertools, argparse, time
class Space:
 def __init__(self,counts):
  self.counts=tuple(counts);self.ix=list(itertools.product(*(range(k+1)for k in counts)));self.i={k:i for i,k in enumerate(self.ix)}
  self.N=len(self.ix);self.pairs=[];self.first=[]
  for z in self.ix:
   self.pairs.append(tuple((self.i[a],self.i[tuple(x-y for x,y in zip(z,a))])for a in itertools.product(*(range(k+1)for k in z))))
  for j in range(len(counts)):
   self.first.append(self.i[tuple(int(i==j)for i in range(len(counts)))])
 def c(self,a):
  return Jet(self,(Q(a),)+(Q(0),)*(self.N-1))
 def vec(self,y,dirs):
  a=[Q(0)]*self.N;a[0]=y
  for j,z in zip(self.first,dirs):a[j]=z
  return Jet(self,tuple(a))
@cache
def space(counts):return Space(counts)
class Jet:
 __slots__=('S','a')
 def __init__(self,S,a):self.S=S;self.a=a
 def cast(self,b):
  if isinstance(b,Jet):assert b.S is self.S;return b
  return self.S.c(b)
 def __add__(self,b):
  if isinstance(b,Jet):assert b.S is self.S;return Jet(self.S,tuple(a+x for a,x in zip(self.a,b.a)))
  return Jet(self.S,(self.a[0]+b,)+self.a[1:])
 __radd__=__add__
 def __neg__(self):return Jet(self.S,tuple(-x for x in self.a))
 def __sub__(self,b):return self+(-b)
 def __rsub__(self,b):return (-self)+b
 def __mul__(self,b):
  if not isinstance(b,Jet):return Jet(self.S,tuple(b*x for x in self.a))
  assert b.S is self.S
  return Jet(self.S,tuple(sum((self.a[i]*b.a[j]for i,j in p if self.a[i]and b.a[j]),Q(0))for p in self.S.pairs))
 __rmul__=__mul__
 def __truediv__(self,b):
  if not isinstance(b,Jet):return Jet(self.S,tuple(x/b for x in self.a))
  assert b.S is self.S and b.a[0]
  R=[]
  for a,p in zip(self.a,self.S.pairs):
   z=a-sum((b.a[i]*R[j]for i,j in p if i and b.a[i]and R[j]),Q(0))
   R.append(z/b.a[0])
  return Jet(self.S,tuple(R))
 def __rtruediv__(self,b):return self.cast(b)/self

def poly_derivative(R,y):
 D=[]
 for n in range(max(len(k)for r in R for k in r)+1):
  A=[]
  for r in R:
   V={}
   for mon,c in r.items():
    if n>len(mon):continue
    for p in itertools.permutations(range(len(mon)),n):
     k=tuple(mon[j]for j in p);v=c*math.prod(y[mon[j]]for j in range(len(mon))if j not in p)
     V[k]=V.get(k,0)+v
   A.append(tuple((k,v)for k,v in V.items()if v))
  D.append(A)
 return D
def diffs(P,y):
 f=P.evaluator();R=P.polynomial();d=P.d;zero=(Q(0),)*d
 D=poly_derivative(R,y)if R is not None else None
 def derivative(args):
  n=len(args)
  if D is not None:
   if n>=len(D):return zero
   return tuple(sum((v*math.prod(a[j]for a,j in zip(args,k))for k,v in r),Q(0))for r in D[n])
  counts=Counter(tuple(v)for v in args);A=list(counts);n0=tuple(counts[v]for v in A)
  if not n0:return f(y)
  S=space(n0);scale=math.prod(math.factorial(k)for k in n0);v=f([S.vec(x,z)for x,z in zip(y,zip(*A))])
  return tuple(z.a[-1]*scale if isinstance(z,Jet)else Q(0)for z in v)
 @cache
 def E(t):
  A=[E(u)for u in t]
  return derivative(A)if all(any(v)for v in A)else zero
 return E,derivative

def tay(P,y,N):
 f=P.evaluator();a=[[x]for x in y]
 for n in range(N):
  S=space((max(n,1),));X=[Jet(S,tuple(r)+(Q(0),)*(S.N-len(r)))for r in a]
  V=f(X)
  for r,v in zip(a,V):r.append((v.a[n]if isinstance(v,Jet)else Q(v)if n==0 else Q(0))/(n+1))
 return a
def rk_formal(P,y,T,N):
 f=P.evaluator();A,b=T;S=space((N-1,));d=P.d;K=[]
 for row in A:
  X=[[x]+[Q(0)]*(N-1)for x in y]
  for j,a in enumerate(row):
   if not a:continue
   for i in range(d):
    for k in range(1,N):X[i][k]+=a*K[j][i][k-1]
  V=f([Jet(S,tuple(x))for x in X]);K.append([v.a if isinstance(v,Jet)else(Q(v),)+(Q(0),)*(N-1)for v in V])
 U=[[x]+[Q(0)]*N for x in y]
 for j,a in enumerate(b):
  if a:
   for i in range(d):
    for k in range(1,N+1):U[i][k]+=a*K[j][i][k-1]
 return U
def contract(C,F,d):
 out=[Q(0)]*d
 for e,v in zip(C,F):
  if e and any(v):
   for j,a in enumerate(v):
    if a:out[j]+=e*a
 return out
def wt(m):
 return [1,2,1,1,2,1]if m['id']=='spd-affine-geodesic'else [1]*m['dimension']
def rms2(x,m):
 w=wt(m);return sum(a*u*u for a,u in zip(w,x))/sum(w)
def normq(x,m):
 v=rms2(x,m)
 with G.context(precision=160):return float(G.sqrt(G.mpfr(v)))
def rho(P,d,y,m):
 w=wt(m);B=d([]);F=sum(a*x*x for a,x in zip(w,B));assert F>0
 J=[]
 for j,x in enumerate(y):
  v=[Q(0)]*len(y);v[j]=x;J.append(d([v]))
 return sum(sum(a*x*x for a,x in zip(w,v))for v in J)/F,normq(B,m)
def predictions(m,S,T):
 P=Program(m);N=max(z['order']+2 for z in S.values());O=[]
 selected={4:'three-eighths',5:'Cash-Karp 5',6:'Fehlberg 6(7) primary',7:'Fehlberg 6(7) high',8:'RKResearch minimal-eight dispersed'}
 for i,s in enumerate(m['states']):
  st=time.monotonic();y=tuple(map(Q,s['y']));E,d=diffs(P,y);V=[[E(t)for t in trees(n)]for n in range(1,N+1)]
  X=tay(P,y,N);checks=0
  for n,A in enumerate(V,1):
   z=contract([Q(1,fac(t)*sym(t))for t in trees(n)],A,P.d)
   assert tuple(z)==tuple(r[n]for r in X),(m['id'],i,n,'exact Taylor tree mismatch')
  v,r=rho(P,d,y,m);tab={}
  for k,z in S.items():
   p=z['order'];p1=contract(list(map(Q,z['principalConventional'])),V[p],P.d);p2=contract(list(map(Q,z['nextConventional'])),V[p+1],P.d)
   if i==0 and k==selected[p]:
    U=rk_formal(P,y,load(T[k]),p+2)
    for j in range(1,p+1):assert all(a[j]==b[j]for a,b in zip(U,X))
    for j,C in ((p+1,p1),(p+2,p2)):assert [a[j]-b[j]for a,b in zip(U,X)]==C,(m['id'],k,j)
    checks+=1
   Z=[];H=list(map(Q,m['steps']))
   for h in H:
    Z.append({'principal':normq([x*h**(p+1)for x in p1],m),
              'twoGrade':normq([h**(p+1)*(x+h*v)for x,v in zip(p1,p2)],m)})
   for q,a in z['format'].items():
    b=int(q);C=[contract(list(map(Q,row)),V[j],P.d)for j,row in enumerate(a['leakageThroughThree'])]
    for h,z0 in zip(H,Z):
     w=[sum(h**j*c[l]for j,c in enumerate(C,1))*Q(1,2**b)for l in range(P.d)];z0['signedLeak3/'+q]=normq(w,m)
   tab[k]=Z
  E.cache_clear()
  O.append({'state':i,'visibleTreeCounts':[sum(any(v)for v in row)for row in V],
      'rho':float(v),'slopeRMS':r,'formalRKChecks':checks,'trueTaylorGradesChecked':N,'predictions':tab})
  print(m['id'],i,'trees',O[-1]['visibleTreeCounts'],'formal',checks,'sec',round(time.monotonic()-st,2),flush=True)
 return {'id':m['id'],'states':O}
def main():
 a=argparse.ArgumentParser();a.add_argument('--model',type=int);q=a.parse_args()
 T=gzread(BASE/'tableaux.json.gz');S=gzread(BASE/'scores.json.gz');O=[]
 for m in models():
  if q.model is not None and q.model!=m['index']:continue
  v=predictions(m,S,T);gzwrite(BASE/f'prediction-{m["index"]}.json.gz',v);O.append(v)
 if q.model is None:gzwrite(BASE/'predictions.json.gz',O)
if __name__=='__main__':main()
