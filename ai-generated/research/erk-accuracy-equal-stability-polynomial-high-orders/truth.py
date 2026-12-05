"""Certified Taylor endpoints for autonomous sparse polynomial IVPs."""
from core import *
from rkstep import Program
import argparse
D=json.loads((BASE/'design.json').read_text());MODELS=json.loads((BASE/'models.json').read_text())
def clean(r):return {a:Q(b)for a,b in r.items()if b}
def plus(a,b,s=1):
 r=a.copy()
 for k,x in b.items():r[k]=r.get(k,0)+s*x
 return clean(r)
def mul(a,b):
 r={}
 for k,x in a.items():
  for l,y in b.items():z=tuple(sorted(k+l));r[z]=r.get(z,0)+x*y
 return clean(r)
class Poly:
 def __init__(self,P):
  d=P.d;assert not P.has_time
  V=[{(i,):Q(1)}for i in range(d+1)]
  for op,*args in P.ops[d+1:]:
   if op=='const':V.append({():Q(args[0])}if args[0]else {});continue
   a=V[args[0]]
   if op=='neg':V.append({j:-x for j,x in a.items()});continue
   b=V[args[1]]
   if op=='add':r=plus(a,b)
   elif op=='sub':r=plus(a,b,-1)
   elif op=='mul':r=mul(a,b)
   else:assert set(b)=={()};r={k:x/b[()]for k,x in a.items()}
   V.append(r)
  self.d=d;self.rows=[V[j]for j in P.outputs];assert all(d not in k for r in self.rows for k in r)
  self.mons=sorted({k[:i]for r in self.rows for k in r for i in range(2,len(k)+1)},key=lambda k:(len(k),k))
  assert max(len(k)for r in self.rows for k in r)<=3
def series(P,y,h,N,bits):
 with G.context(precision=bits):
  F=G.mpfr;z=F(0);h=F(h);X=[[F(v)]for v in y];V={k:[]for k in P.mons};R=[[(k,F(c))for k,c in r.items()]for r in P.rows]
  def seq(k):return X[k[0]]if len(k)==1 else V[k]
  for n in range(N):
   for k in P.mons:
    a,b=seq(k[:-1]),X[k[-1]];V[k].append(sum((a[j]*b[n-j]for j in range(n+1)),z))
   def term(k):return seq(k)[n]if k else (1 if n==0 else 0)
   dx=[h*sum((c*term(k)for k,c in r),z)/(n+1)for r in R]
   for a,b in zip(X,dx):a.append(b)
  return X
def conv(a,b):
 r=[Q(0)]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  if x:
   for j,y in enumerate(b):
    if y:r[i+j]+=x*y
 return r
def certify(P,y,h,X):
 X=[list(map(Q,v))for v in X];N=len(X[0])-1;d=len(y);start=max(abs(v[0]-w)for v,w in zip(X,y))
 V={():[Q(1)]};V.update({(i,):a for i,a in enumerate(X)})
 for k in P.mons:V[k]=conv(V[k[:-1]],X[k[-1]])
 tube=Q(1,64);mag=[sum(map(abs,a))+tube for a in X];eps=L=Q(0)
 for i,r in enumerate(P.rows):
  c=[Q(0)]*(3*N+1)
  for n in range(N):c[n]=(n+1)*X[i][n+1]
  m=Q(0)
  for k,a in r.items():
   for j,v in enumerate(V[k]):c[j]-=h*a*v
   for q,j in enumerate(k):m+=abs(a)*math.prod(mag[l]for l in k[:q]+k[q+1:])
  eps=max(eps,sum(map(abs,c)));L=max(L,abs(h)*m)
 exp=int(G.ceil(2*L));rad=(start+eps)*Q(2)**exp;assert rad<tube
 return [sum(a)for a in X],rad,eps,exp
def trueone(P,y,h):
 for N in (64,96,128,160):
  X=series(P,y,h,N,448);end,rad,eps,ex=certify(P,y,h,X)
  if rad<Q(1,10**70):break
 else:raise ValueError(('certificate insufficient',float(h),float(rad)))
 with G.context(precision=512):
  Z=series(P,y,h,N+8,512);check=[sum(a,G.mpfr(0))for a in Z]
  err=max(abs(Q(a)-b)for a,b in zip(check,end));assert err<Q(1,10**65),(float(err),float(rad))
 with G.context(precision=96,round=G.RoundUp):up=str(Q(G.mpfr(rad)))
 return dict(endpoint=list(map(str,end)),certifiedRadiusUpper=up,radiusFloat=float(rad),residualBound=float(eps),growthExponent=ex,degree=N,alternateDifference=float(err))
def one(m):
 P=Poly(Program(m));Z=[]
 for i,h in enumerate(map(Q,m['hs'])):
  for j,s in enumerate(m['frozenStates']):Z.append(dict(step=i,state=j,**trueone(P,list(map(Q,s)),h)))
 return dict(id=m['id'],references=Z)
def main():
 a=argparse.ArgumentParser();a.add_argument('--model',type=int);q=a.parse_args();R=[];reuse=gzread(BASE/'reused-truth.json.gz')
 for m in MODELS:
  if q.model is not None and q.model!=m['index']:continue
  path=BASE/f'truth-{m["index"]:02d}.json.gz'
  if path.exists():z=gzread(path)
  elif m['id'] in reuse:z=reuse[m['id']];gzwrite(path,z)
  else:z=one(m);gzwrite(path,z)
  R.append(z);print(m['id'],'max radius',max(x['radiusFloat']for x in z['references']),'degrees',sorted({x['degree']for x in z['references']}),flush=True)
 if q.model is None:gzwrite(BASE/'truth.json.gz',R)
if __name__=='__main__':main()
