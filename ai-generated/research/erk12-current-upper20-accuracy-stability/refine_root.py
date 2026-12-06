"""Refine the previously certified real six-root solution for accuracy tests.

All interval refinement uses the published exact construction and preserves
its already proved root. No new numerical root existence assertion.
"""
import sys,json,argparse,math,hashlib
from pathlib import Path
from flint import ctx,arb,fmpq,fmpq_mat
from fractions import Fraction
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def dump(fn,o):Path(fn).write_text(json.dumps(o,indent=1,sort_keys=True)+'\n')
def iv(x):return [str(x.lower().fmpq()),str(x.upper().fmpq())]
def radius(x):return float(x.rad().upper())
def refine(src):
 sys.path.insert(0,str(src.resolve()))
 from structural_zero import check as zero_check
 zero=zero_check()
 import bound
 from literal import actual
 from physical import physical
 box=bound.contract(False)
 initial=list(box);n=len(box);hist=[]
 for k in range(4):
  ctx.prec=1400
  C=[x.mid()for x in box];I=[[arb(i==j)for i in range(n)]for j in range(n)]
  def ev(V):return bound.core(bound.unpack([bound.AD(v,d)for v,d in zip(V,I,strict=True)],bound.AD),bound.ORDER,bound.AD(bound.A_FIXED),bound.AD,bound.guard)[0]
  Fc,Fb=ev(C),ev(box)
  Y=fmpq_mat([[x.mid().fmpq()for x in t.d]for t in Fc]).inv()
  def mv(i,V):return sum((arb(Y[i,j])*v for j,v in enumerate(V)),arb(0))
  corr=[mv(i,[v.value for v in Fc])for i in range(n)]
  jac=[[I[i][j]-mv(i,[v.d[j]for v in Fb])for j in range(n)]for i in range(n)]
  dx=[b-c for b,c in zip(box,C)]
  out=[C[i]-corr[i]+sum((a*v for a,v in zip(jac[i],dx)),arb(0))for i in range(n)]
  cap=max(sum((abs(a)for a in row),arb(0)).upper()for row in jac)
  assert all(x.contains(y)for x,y in zip(box,out)),('new enclosure not strictly inside',k)
  assert all(old.contains(x)for old,x in zip(initial,out))
  print('iteration',k,'max radius',max(map(radius,out)),'jac norm',float(cap),flush=True)
  hist.append(dict(iteration=k,rootBoxRadiusMax=max(map(radius,out)),jacobianDefectInfinityNorm=float(cap)))
  box=out
  if max(map(radius,box))<1e-180:break
 assert max(map(radius,box))<1e-150
 X=actual(box,verbose=False);A,b=physical(X,check=True)
 A=tuple(tuple(x.v for x in row)for row in A);b=tuple(x.v for x in b)
 assert len(b)==20
 assert 0 in A[14][13]
 A=tuple(tuple(arb(0)if (i,j)==(14,13)else a for j,a in enumerate(row))for i,row in enumerate(A))
 print('coefficient max radius',max(radius(a)for row in A+(b,)for a in row),flush=True)
 assert max(radius(a)for row in A+(b,)for a in row)<1e-130
 paths=['bound.py','gates.py','arbnum.py','model.py','literal.py','physical.py','README.md']
 res={'order':12,'stageCount':20,'pedigree':'RKResearch internal exact upper20','sourceHashes':{n:sha(src/n)for n in paths},
 'forwardDependencyHash':sha(src.parent/'erk12-twenty-f9-r4-radau-eleven'/'profiles.py'),
 'rootRefinement':hist,'rootBox':list(map(iv,box)),'structuralZeroAudit':zero,
 'A':[[iv(x)for x in row]for row in A],'b':[iv(x)for x in b],
 'ordinaryOrderProofScope':'Reuses the source packet exact algebraic construction proof for the certified isolated root; intervals only represent its values, not proof that an approximate tableau satisfies order conditions.'}
 return res
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--source',type=Path,required=True);a=ap.parse_args()
 Z=refine(a.source)
 dump('tableau-enclosures.json',Z)
