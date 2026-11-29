#!/usr/bin/env python3
"""Arithmetic-circuit upper bound on the pole/support cost of the full physical tuple."""
from pathlib import Path
from fractions import Fraction as F
import itertools,sys,math,collections
research=Path(sys.argv[1])if len(sys.argv)>1 else Path(__file__).resolve().parent.parent
sys.path.insert(0,str(research/'erk10-fifteen-split-fixed-q-spectrum'))
import spectrum as sp,literal as li
P=167;degrees={};vals={};memo={};guards=set()
def atom(key,degree,v):
 if key not in memo:
  i=len(memo);memo[key]=i;degrees[i]=degree;vals[i]=v%P
 return memo[key]
def res(c):return c.numerator*pow(c.denominator,-1,P)%P
class C:
 __slots__=('v','q','e')
 def __init__(self,q=0,b=1):
  if isinstance(q,C):
   assert b==1;self.v,self.q,self.e=q.v,q.q,q.e;return
  q=F(q,b);self.v,self.q,self.e=res(q),q,{}
 @classmethod
 def make(cls,q,e,v):
  if not q:return C(0)
  y=cls.__new__(cls);y.q=q;y.e={k:a for k,a in e.items()if a};y.v=v%P;return y
 @classmethod
 def var(cls,n,v):return cls.make(F(1),{atom(('z',n),1,v):1},v)
 def __bool__(self):return bool(self.v)
 def __eq__(self,y):return self.v==C(y).v
 def __hash__(self):return hash(self.v)
 def __repr__(self):return str(self.v)
 def __neg__(self):return C.make(-self.q,self.e,-self.v)
 def __sub__(self,y):return self+(-C(y))
 def __rsub__(self,y):return C(y)+(-self)
 def __add__(self,y):
  y=C(y)
  if not self.q:return y
  if not y.q:return self
  if self.e==y.e:return C.make(self.q+y.q,self.e,self.v+y.v)
  ks=self.e.keys()|y.e.keys();me={k:min(self.e.get(k,0),y.e.get(k,0))for k in ks}
  exps=lambda z:tuple(sorted((k,z.e.get(k,0)-n) for k,n in me.items()if z.e.get(k,0)!=n))
  deg=lambda z:sum(degrees[k]*n for k,n in z)
  A,B=exps(self),exps(y);qa,qb=self.q,y.q
  if A>B:A,B=B,A;qa,qb=qb,qa
  # Normalize the polynomial atom by its first rational coefficient.
  lead=qa;qb=qb/qa
  v=(math.prod(pow(vals[k],n,P)for k,n in A)+res(qb)*math.prod(pow(vals[k],n,P)for k,n in B))%P
  z=atom(('add',A,B,qb),max(deg(A),deg(B)),v);me[z]=me.get(z,0)+1
  return C.make(lead,me,self.v+y.v)
 __radd__=__add__
 def __mul__(self,y):
  y=C(y);e=self.e.copy()
  for k,n in y.e.items():e[k]=e.get(k,0)+n
  return C.make(self.q*y.q,e,self.v*y.v)
 __rmul__=__mul__
 def inv(self):
  assert self.v,('would divide at a zero reference',self)
  guards.update(k for k,n in self.e.items()if n>0)
  return C.make(1/self.q,{k:-n for k,n in self.e.items()},pow(self.v,-1,P))
 def __truediv__(self,y):return self*C(y).inv()
 def __rtruediv__(self,y):return C(y)*self.inv()
 def __pow__(self,n):
  if n<0:return self.inv()**-n
  return C.make(self.q**n,{k:n*a for k,a in self.e.items()},pow(self.v,n,P))
def detmod(mat):
 a=[row[:]for row in mat];n=len(a);D=1
 for j in range(n):
  i=next((i for i in range(j,n)if a[i][j]),None)
  if i is None:return 0
  if i!=j:a[i],a[j]=a[j],a[i];D=-D
  D=D*a[j][j]%P;q=pow(a[j][j],-1,P)
  for i in range(j+1,n):
   x=a[i][j]*q
   for k in range(j+1,n):a[i][k]=(a[i][k]-x*a[j][k])%P
 return D%P
def det(mat):
 n=len(mat)
 if not n:return C(1)
 # Extract componentwise minimum monomial from each row, then each column.
 # Across each nonzero term of a Leibniz determinant the same factor occurs.
 z=[[C(x)for x in row]for row in mat];V=detmod([[x.v for x in r]for r in z])
 result={};ex=[[x.e.copy()if x.q else None for x in row]for row in z]
 for trans in (False,True):
  for i in range(n):
   es=[(ex[j][i]if trans else ex[i][j])for j in range(n)]
   es=[x for x in es if x is not None]
   if not es:return C(0)
   for k in {t for e in es for t in e}:
    m=min(e.get(k,0)for e in es)
    if m:
     result[k]=result.get(k,0)+m
     for e in es:e[k]=e.get(k,0)-m
 dv=lambda e:None if e is None else sum(degrees[k]*m for k,m in e.items())
 # Exact maximum over allowed matchings using a size-n binary-mask dynamic program.
 dp={0:0}
 for rr in ex:
  nxt={}
  for mask,x in dp.items():
   for j,e in enumerate(rr):
    if e is not None and not mask>>j&1:
     m=mask|1<<j;w=x+dv(e);nxt[m]=max(w,nxt.get(m,-1))
  dp=nxt
 if not dp:return C(0)
 degree=dp[(1<<n)-1]
 if V:assert all(vals[k]for k,m in result.items()if m)
 fac=math.prod(pow(vals[k],m,P)for k,m in result.items()if m)%P
 # If a common numerator factor vanishes at the test point, compute this
 # determinant of polynomial residual entries directly, not 0/0.
 vv=detmod([[0 if ex[i][j] is None else res(z[i][j].q)*math.prod(pow(vals[k],m,P)for k,m in ex[i][j].items()if m)%P for j in range(n)]for i in range(n)])
 assert V==fac*vv%P
 if degree==0:
  # Could be a nontrivial rational scalar; preserve a named degree-zero atom.
  pass
 key=('det',tuple(tuple((v.q,tuple(sorted((k,m)for k,m in (ex[i][j]or {}).items()if m)))for j,v in enumerate(row))for i,row in enumerate(z)))
 idx=atom(key,degree,vv);result[idx]=result.get(idx,0)+1
 return C.make(F(1),result,V)
def solve(mat,rhs,k):
 if not k:return []
 assert 0<k<=8
 z=[[C(v)for v in x]for x in mat];want=list(map(C,rhs))
 ix=next(q for q in itertools.combinations(range(len(z)),k)if detmod([[v.v for v in z[i]]for i in q]))
 z=[z[i]for i in ix];want=[want[i]for i in ix]
 den=det(z)
 return [det([[want[i]if s==j else v for s,v in enumerate(row)]for i,row in enumerate(z)])/den for j in range(k)]
sp.F=li.F=C;li.lin=solve
# Dyadic reference t=0 at 167, matched entrywise in the cofinite-origin packet.
c0,f0,d0=map(F,('-2','-1/9','-1/2'));om=210*c0**3-336*c0**2+168*c0-28;e0=(c0-d0)/(1+om*d0)
a,b,c,d,e,f,g,h,r=[C.var(i,v)for i,v in enumerate([44,127,res(c0),res(d0),res(e0),res(f0),76,138,139])]
M=sp.nodes([C(0),C(0),c,c]);JM=sp.primitive(M)
s=sp.head(c,d,g,r,a,b,(e,f,h,M,JM),origin=True);zz=sp.nonlinear(s)
A,W,X=li.full(s,zz,C(1,8));ys=[x for row in A for x in row]+W
assert (11*sum(w*y**10 for w,y in zip(W,X))-1).v==104
den={k for y in map(C,ys)for k,n in y.e.items()if n<0};assert all(vals[k]for k in den)
D=1+sum(degrees[k]for k in den)
print('rational-function atoms',len(memo),'possible denominator factors',len(den),'sum of degrees',D-1,'max degree',max(degrees[k]for k in den))
print('bound on number of physical pole points, incl clock poles: 792*',D,'=',792*D)
print('distinct denominator-factor degree histogram',sorted(collections.Counter(degrees[k]for k in den).items()))
print('all intermediate division factors: count/degree sum',len(guards),sum(degrees[k]for k in guards))
# Refine by six variable groups, assigning the joint clock poles proved earlier.
grp=[0,0,1,1,2,1,3,4,5];budget=[624,12,48,36,36,36];Dg={}
for ky,i in memo.items():
 if ky[0]=='z':Dg[i]=tuple(int(g==grp[ky[1]])for g in range(6))
 elif ky[0]=='add':
  Dg[i]=tuple(max(sum(Dg[k][g]*e for k,e in a)for a in ky[1:3])for g in range(6))
 else:
  assert ky[0]=='det'
  resmat=ky[1];ds=[]
  for g in range(6):
   dp={0:0}
   for row in resmat:
    nxt={}
    for mask,v in dp.items():
     for j,(q,m)in enumerate(row):
      if q and not mask>>j&1:
       mm=mask|1<<j;nxt[mm]=max(nxt.get(mm,0),v+sum(Dg[k][g]*e for k,e in m))
    dp=nxt
   ds.append(dp[(1<<len(resmat))-1])
  Dg[i]=tuple(ds)
costs=[sum(Dg[k][g]for k in den)for g in range(6)]
cg=sum(x*y for x,y in zip(costs,budget));print('multidegree totals (ab,cdf,e,g,h,R)',costs,'physical support including clock poles',cg+792)
# Since each factor can use the smaller of the two upper bounds independently.
cap=sum(min(792*degrees[k],sum(x*y for x,y in zip(budget,Dg[k])))for k in den)+792
print('per-factor hybrid support bound',cap,flush=True)
