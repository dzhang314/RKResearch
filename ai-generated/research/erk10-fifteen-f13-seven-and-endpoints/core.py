"""Exact row-space and full-tableau reconstruction for the paid short-word chart."""
from pathlib import Path
from itertools import product
from functools import lru_cache
import sys,json
H=Path(__file__).resolve().parent
p=13
class Scalar:
 def inv(self,x): return 0 if x%p==0 else pow(x%p,-1,p)
 def dot(self,a,b): return sum(x*y for x,y in zip(a,b))%p
 def solveUni(self,A,b):
  R=affine(A,b,len(A[0]))
  assert R is not None and not R[1]
  return R[0]
F=Scalar()
I=F.inv

def affine(A,T,n):
 A=[[x%p for x in r]+[b%p]for r,b in zip(A,T)]
 pivot=[]
 for j in range(n):
  i=len(pivot)
  k=next((k for k in range(i,len(A))if A[k][j]),None)
  if k is None:continue
  A[i],A[k]=A[k],A[i];a=I(A[i][j]);A[i]=[x*a%p for x in A[i]]
  for k in range(len(A)):
   if k==i:continue
   a=A[k][j]
   if a:A[k]=[(x-a*y)%p for x,y in zip(A[k],A[i])]
  pivot.append(j)
 if any(row[-1]for row in A[len(pivot):]):return None
 x=[0]*n
 for i,j in enumerate(pivot):x[j]=A[i][-1]
 ker=[]
 for k in range(n):
  if k in pivot:continue
  r=[0]*n;r[k]=1
  for i,j in enumerate(pivot):r[j]=-A[i][k]%p
  ker.append(r)
 return x,ker

mv=F
dot=mv.dot
solve=affine
S0=set(range(p));S1=S0-{0}
def independent(rows,n):
 piv={}
 for r in rows:
  r=list(r)
  for k,b in sorted(piv.items()):
   if r[k]:
    s=r[k];r=[(x-s*y)%p for x,y in zip(r,b)]
  k=next((j for j in range(n)if r[j]),None)
  if k is not None:piv[k]=[x*I(r[k])%p for x in r]
 return list(piv.values())
def all_affine(base,ker):
 if not ker:
  yield tuple(base);return
 for x in product(range(p),repeat=len(ker)):
  yield tuple((b+sum(r[i]*v for r,v in zip(ker,x)))%p for i,b in enumerate(base))
def aff_proj(A,Z,idx,ys):
 if not ys:
  z=solve(A,Z,idx)
  if z:yield (),z
  return
 B=[list(row)+[(v-t[k])%p for t in ys]for k,(row,v)in enumerate(zip(A,Z))]
 s=solve(B,Z,idx+len(ys))
 if s is None:return
 b,ks=s
 for lam in all_affine(b[idx:],independent([v[idx:]for v in ks],len(ys))):
  # For each possible physical response, retain the whole affine row solution.
  T=[(u+sum(a*(t[j]-u)for a,t in zip(lam,ys)))%p for j,u in enumerate(Z)]
  z=solve(A,T,idx)
  assert z is not None
  yield lam,z
@lru_cache(16384)
def pool(W,qs):
  # qs contains exact q(s), v(s), and last-coordinate r for each physical copy.
  n=len(qs); rows=list(zip(*qs))
  T=[W]+[0]*(len(rows)-1)
  a=solve([[1]*n,*rows[:-1]],T,n)
  if a is None:return ()
  out=[]
  for w in all_affine(*a):
   if all(w):out.append((w,dot(w,rows[-1])))
  return tuple(out)
def counts(n=6,excess=3):
 def build(i,e):
  if i==1:yield [e+1]
  else:
   for h in range(e+1):
    for t in build(i-1,e-h):
     yield [h+1]+t
 return build(n,excess)
def read_model(L,poly): return [dot(r,poly)for r in L]
def transfer(xs,ww,L,u,v,oldW):
 P=lambda x:(x**3+u*x*x+v*x)%p
 B=[[ww[9-j]*L[9-j][9-i]*I(ww[9-i])%p for j in range(i)]for i in range(10)]
 xx=xs[::-1]
 assert all(dot(row,[P(z)for z in xx])==(x**4*I(4)+u*x**3*I(3)+v*x*x*I(2))%p for row,x in zip(B,xx))
 for s in range(1,p):
  if not P(s):continue
  den=(3*s*s+2*s*u+2*v)%p
  t=s*v*I(den)%p if den else next(j for j in range(1,p)if j!=s)if not v else 0
  if t and t!=s:break
 else:return None
 r=next(q for q in range(1,p)if q not in (s,t));e=1
 Vs=s*s*I(2*e)%p
 al=t*t*(3*s-2*t)*I(s**3)%p
 be=P(r)*I(P(s))%p
 js=(t*t-al*s*s)*I(2*s)%p
 B1=(r*r*I(2)-be*Vs*e)%p
 B2=(r**3*I(3)-be*Vs*2*e*s*I(3))%p
 qs=(t*B1-B2)*I(s*(t-s))%p
 qp=(B2-s*B1)*I(t*(t-s))%p
 A=[[],[e],[(s-Vs)%p,Vs],[(t-al*Vs-js)%p,al*Vs%p,js],[(r-be*Vs-qs-qp)%p,be*Vs%p,qs,qp]]
 Q=[[1,0,0],[1-al,t-al*s,t*t-al*s*s],[1-be,r-be*s,r*r-be*s*s]]
 read=[[1,0,0],[0,0,0],[0,-al,-be],[0,1,0],[0,0,1]]
 Pi=[mv.solveUni(Q,z)for z in read]
 for i,x in enumerate(xx):
  taps=[(x**(k+1)*I(k+1)-dot(B[i],[pow(y,k,p)for y in xx]))%p for k in range(3)]
  A.append([dot(r,taps)for r in Pi]+B[i])
 b=[oldW,0,0,0,0]+list(ww[::-1])
 assert all(sum(map(int,aa))%p==x for aa,x in zip(A,[0,e,s,t,r]+xx))
 return dict(mod=p,a=A,b=b,reverse_y=[(1-z)%p for z in xs],
             kernel_ascending=[0,v,u,1],low_clocks=[0,e,s,t,r],reverse_L=L)

def terminal(W,V,G,y,R,local,lam,C,file,terminal5=True):
 """R's last column is the sampled D4 quotient; local rows are full affine solutions."""
 C['through 10 physical']+=1
 n=len(y);assert n==10
 x=[(1-z)%p for z in y]
 inds=[[i for i,t in enumerate(y)if t==z]for z in V]
 PS=[pool(W[z],tuple(R[i]for i in ix))for z,ix in zip(V,inds)]
 base=[sol[0]for sol in local]
 ker=[(i,u)for i,sol in enumerate(local)for u in sol[1]]
 w0cols=[pow(z,4,p)for z in y]
 w1cols=[r[-1]for r in R]
 kd=[(dot(v,w0cols),dot(v,w1cols))for i,v in ker]
 bd=[((dot(v,w0cols)-y[i]**5*I(5))%p,dot(v,w1cols))for i,v in enumerate(base)]
 for s1 in lam:
  poss= [[w for w,d in s if d==s1*G[z]%p]for z,s in zip(V,PS)]
  assert all(poss)
  for wsc in product(*poss):
   ww=([0] if 0 in V else [W[0]])+[0]*(n-1)
   for gl,ws in zip(inds,wsc):
    for k,w in zip(gl,ws):ww[k]=w
   C['score splits through grade4']+=1
   A,T=[],[]
   for k in range(1,5):
    wc=[w*pow(z,k,p)%p for w,z in zip(ww,x)]
    for h in range(2):
     A.append([wc[i]*d[h]%p for (i,_),d in zip(ker,kd)])
     T.append(-sum(w*d[h]for w,d in zip(wc,bd))%p)
   S=solve(A,T,len(ker))
   if S is None:continue
   C['grade5 jointly solved']+=1
   A0=[sum(t*s for t,s in zip(aa,S[0]))%p for aa in A]
   assert A0==T
   for u in range(p):
    z=x[-1];v=(-z*z*I(2)-2*u*z*I(3))%p
    q=[w*(z**3+u*z*z+v*z)%p for w,z in zip(ww,x)]
    J=[w*(z**4*I(4)+u*z**3*I(3)+v*z*z*I(2))%p for w,z in zip(ww,x)]
    R0=A[:];T0=T[:]
    for j in range(n-1):
     R0.append([q[i]*row[j]%p if j<i else 0 for i,row in ker])
     T0.append((J[j]-sum(q[i]*b[j]for i,b in enumerate(base)if j<i))%p)
    S=solve(R0,T0,len(ker))
    if S is None:continue
    C['physical forward solutions']+=1
    LL=[v[:]for v in base]
    for (i,row),s in zip(ker,S[0]):LL[i]=[(a+s*b)%p for a,b in zip(LL[i],row)]
    ans=transfer(x,ww,LL,u,v,W[1])
    if ans is None:continue
    C['actual literal']+=1
    # Separate uncompressed rooted evaluator from the reverse-word logic.
    from importlib.util import spec_from_file_location,module_from_spec
    basepath=H.parent/'erk10-fifteen-17-power'/'chart.py'
    spec=spec_from_file_location('independent_rooted',basepath)
    source=module_from_spec(spec);spec.loader.exec_module(source)
    res=source.actual(ans)
    if res is None:continue
    ans['next_failure']=res
    ans['scores_reversed']=ww
    ans['reverse_defects']=R
    ans['grade4_aggregate_scale']=s1
    Path(file).write_text(json.dumps(ans,indent=2)+'\n')
    print('ACTUAL 15-stage ERK10 over F13',file,'counts',dict(C),flush=True)
    return ans
