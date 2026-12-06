"""Exact all-tree order and next-two-grade error coefficients; certified rounding."""
import json,time,math,argparse
from algebra import load,exact_weights,roundT,store
from core import Q,trees,fac,sym,size,sha,dump,gzwrite,poly,weights,store as rstore
from flint import ctx,arb

def audit(key,data,two=True):
 p=data['order'];ring,T=load(data);s=len(T[1]);t0=time.monotonic()
 D,W=exact_weights(ring,T,p+2 if two else p+1)
 report=dict(order=p,stages=s,family=data['family'],dimension=ring.d,commonDenominator=str(D))
 rec={};err=[]
 proven={}
 with_ctx=ctx.prec;ctx.prec=256
 try:
  basis=ring.arb_basis()
  for n,row in enumerate(W,1):
   P=D**n
   resid=[ring.sub(ring.scale(w,fac(t)),ring.const(P))for t,w in zip(trees(n),row)]
   nz=[i for i,x in enumerate(resid)if any(x)]
   rec[str(n)]={'treeCount':len(row),'formalNonzero':len(nz)}
   if n<=p:
    assert not nz,(key,n,nz[:4])
   if n>p:
    errors=[tuple(Q(x,P)for x in r)for r in resid]
    cand=(max(nz,key=lambda i:float(abs(ring.evaluate(errors[i],basis)).mid())) if nz else None)
    if cand is not None:
     r=ring.evaluate(errors[cand],basis)
     assert not r.contains(0),(key,n,cand)
     rec[str(n)].update(nonzeroWitness=dict(tree=str(trees(n)[cand]),index=cand,
        exact=list(map(str,errors[cand])),interval=str(r)))
    if n==p+1:
     assert nz,(key,'unexpected higher order')
    err.append(dict(grade=n,relativeResiduals=[list(map(str,x))for x in errors]))
  report['gradeChecks']=rec
  for q in (11,24,53,113,320,384):
   S=roundT(ring,T,q);report.setdefault('rounding',{})[str(q)]={'sha256':__import__('hashlib').sha256(json.dumps(rstore(S),sort_keys=True,separators=(',',':')).encode()).hexdigest()}
   # Exact effects of represented coefficients, no arithmetic or RHS rounding.
   if q<=113:
    X=weights(S,3);rs=[[fac(t)*x-1 for t,x in zip(trees(n),row)]for n,row in enumerate(X,1)]
    report['rounding'][str(q)].update(leadingLowGrade=(next((n for n,row in enumerate(rs,1)if any(row)),None)),relativeLowGrade=[[str(x)for x in row]for row in rs])
  report['elapsedExcluded']=None
  return report,err
 finally:ctx.prec=with_ctx

if __name__=='__main__':
 ap=argparse.ArgumentParser()
 ap.add_argument('--method',action='append');ap.add_argument('--first-grade-only',action='store_true')
 ap.add_argument('--tables',default='external-tables.json')
 a=ap.parse_args();D=json.load(open(a.tables));P={};R={}
 for k,v in D.items():
  if a.method and k not in a.method:continue
  z,e=audit(k,v,not a.first_grade_only);P[k]=z;R[k]=e
  print(k,[(n,row['formalNonzero'],row['treeCount'])for n,row in z['gradeChecks'].items()],flush=True)
  dump('audit'+(''if not a.method else '-'+a.method[0])+'.json',P)
  gzwrite('residuals'+(''if not a.method else '-'+a.method[0])+'.json.gz',R)
