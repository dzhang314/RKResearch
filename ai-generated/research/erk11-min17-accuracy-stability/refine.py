"""Refine the proved exact p11/s17 real root using outward Arb arithmetic."""
import json,argparse,sys,hashlib
from pathlib import Path
from flint import arb,ctx,fmpq,fmpq_mat
N=8
def cv(n,d=1):return arb(fmpq(n,d))
def dump(p,z):Path(p).write_text(json.dumps(z,sort_keys=True,indent=1)+'\n')
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
class J:
 def __init__(self,v,d=None):self.v=arb(v);self.d=tuple(d)if d is not None else (arb(0),)*N
 @staticmethod
 def promote(a):return a if isinstance(a,J)else J(a)
 def __add__(a,b):
  b=J.promote(b);return J(a.v+b.v,(x+y for x,y in zip(a.d,b.d)))
 __radd__=__add__
 def __neg__(a):return J(-a.v,(-x for x in a.d))
 def __sub__(a,b):return a+-J.promote(b)
 def __rsub__(a,b):return -a+J.promote(b)
 def __mul__(a,b):
  b=J.promote(b);return J(a.v*b.v,(x*b.v+a.v*y for x,y in zip(a.d,b.d)))
 __rmul__=__mul__
 def __truediv__(a,b):
  b=J.promote(b);assert 0 not in b.v;q=a.v/b.v;return J(q,((x-q*y)/b.v for x,y in zip(a.d,b.d)))
 def __rtruediv__(a,b):return J.promote(b)/a
 def __pow__(a,n):assert n>=0;return J(1)if n==0 else J(a.v**n,(x*n*a.v**(n-1)for x in a.d))
def interval(x):return [str(x.lower().fmpq()),str(x.upper().fmpq())]
def refine(p):
 sys.path.insert(0,str(p.resolve()))
 import certify
 from finish import equations,build
 ctx.prec=1400
 B=certify.run();U=certify.U
 V=[cv(x.lo,U).union(cv(x.hi,U))for x in B];original=list(V);hist=[]
 I=[[arb(i==j)for j in range(N)]for i in range(N)]
 def ev(x):return equations([J(a,d)for a,d in zip(x,I)],lambda a,b=1:J(cv(a,b)))[0]
 for k in range(5):
  C=[x.mid()for x in V];P,Q=ev(C),ev(V);Y=fmpq_mat([[d.mid().fmpq()for d in y.d]for y in P]).inv()
  def mv(i,x):return sum((arb(Y[i,j])*a for j,a in enumerate(x)),arb(0))
  corr=[mv(i,[x.v for x in P])for i in range(N)]
  M=[[I[i][j]-mv(i,[x.d[j]for x in Q])for j in range(N)]for i in range(N)]
  W=[C[i]-corr[i]+sum((a*(x-y)for a,x,y in zip(M[i],V,C)),arb(0))for i in range(N)]
  assert all(x.contains(y)for x,y in zip(V,W))and all(x.contains(y)for x,y in zip(original,W))
  r=max(float(x.rad().upper())for x in W);cap=max(float(sum(map(abs,row),arb(0)).upper())for row in M)
  hist.append(dict(rootRadius=r,jacobianDefectInfinity=cap));print(k,r,cap,flush=True);V=W
  if r<1e-180:break
 assert max(float(x.rad().upper())for x in V)<1e-150
 A,b,_,_=build(V,cv)
 from structural_zero import check as check_zero
 Z=check_zero(p)
 for i,j in Z['exactEntries']:
  assert 0 in A[i][j];A[i][j]=arb(0)
 rad=max(float(x.rad().upper())for row in A+[b]for x in row);print('coefficient radius',rad)
 assert len(b)==17 and rad<1e-130
 uncertain=[(i,j)for i,row in enumerate(A)for j,x in enumerate(row)if 0 in x and not x.is_zero()]
 print('unresolved zero entries',uncertain,flush=True)
 z={'order':11,'stages':17,'sourceHashes':{n:sha(p/n)for n in ('README.md','root.json','head.json','model.py','finish.py','primitives.py','certify.py')},'refinement':hist,
 'rootBox':list(map(interval,V)),'maxCoefficientRadius':rad,'unresolvedZeroEntries':uncertain,'structuralZeroAudit':Z,
 'A':[[interval(x)for x in row]for row in A],'b':[interval(x)for x in b]}
 return z
if __name__=='__main__':
 a=argparse.ArgumentParser();a.add_argument('--source',required=True,type=Path);a=a.parse_args();dump('tableau-enclosures.json',refine(a.source))
