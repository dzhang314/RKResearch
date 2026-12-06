"""Exact radical residuals and binary format coefficients, concise score summaries."""
import json,math
from algebra import load,roundT
from core import Q,G,trees,fac,sym,weights,gzread,gzwrite,sha,dump
from flint import ctx,arb
def pw2(x):
 x=abs(Q(x));n=int(x.numerator);d=int(x.denominator)
 return n and not n&(n-1)and not d&(d-1)
def static(T):
 A,b=T;B=[x for x in b if x];m=Q(0);pr=Q(0)
 for i,x in enumerate(B):
  pr+=x
  if i:m+=pr*pr
  if not pw2(x):m+=x*x
 st=sum(x*x for r,x in zip(A,b)if any(r));store=sum(x*x for x in b)
 P=[]
 for r in A:P.append(1+sum(abs(a)*v for a,v in zip(r,P)))
 return {'outputEnergySquared':str(m),'stageEnergySquared':str(st),'storeEnergySquared':str(store),
  'K0':math.sqrt(float(m+st+store)),'sumB':float(sum(map(abs,b))),'maxA':float(max([Q(0)]+[abs(a)for r in A for a in r])),
  'pathUnitMajorant':float(sum(abs(x)*v for x,v in zip(b,P)))}
def norms(V):
 N=[sum(map(abs,V),arb(0)),sum((v*v for v in V),arb(0)).sqrt(),max(map(abs,V))]
 assert all(v.is_finite() for v in N)
 return dict(zip(('L1','L2','Linf'),[float(v.mid())for v in N]))
def compute(z,rs,audit):
 ring,T=load(z);p=z['order'];ctx.prec=320
 basis=ring.arb_basis()
 V=[[ring.evaluate(list(map(Q,c)),basis)for c in r['relativeResiduals']]for r in rs]
 t=trees(p+1)
 E=[v/(fac(x)*sym(x))for v,x in zip(V[0],t)]
 A,b=T;one=tuple(ring.const(Q(1))for _ in b);R=[ring.const(Q(1))]
 for k in range(len(b)):
  R.append(ring.dot(b,one));one=tuple(ring.dot(row,one)for row in A)
 while len(R)>1 and not any(R[-1]):R.pop()
 ell=next(j-1 for j in range(1,len(R)+1)if ring.scale(R[j]if j<len(R)else ring.zero,math.factorial(j))!=ring.one)
 first=ring.sub(ring.scale(R[ell+1]if ell+1<len(R)else ring.zero,math.factorial(ell+1)),ring.one)
 assert not ring.evaluate(first,basis).contains(0)
 S=roundT(ring,T,384)
 ans={'order':p,'family':z['family'],'group':'published','stages':len(b),'exactOrdersVerified':sum(len(trees(n))for n in range(1,p+1)),
      'relativeNorms':norms(V[0]),'conventionalNorms':norms(E),'linearOrder':ell,'firstChainRelativeFloat':float(ring.evaluate(first,basis).mid()),'R':[[str(x)for x in a]for a in R],
      'staticApprox384':static(S),'format':{}}
 for q in (11,24,53,113):
  Vq=roundT(ring,T,q);W=weights(Vq,3)
  d=[[(x-Q(1,fac(t)))*Q(2)**q/sym(t) for x,t in zip(row,trees(n))]for n,row in enumerate(W,1)]
  k=next((n for n,row in enumerate(d,1)if any(row)),None)
  assert k is not None and k<=3
  ans['format'][str(q)]={'leadingGrade':k,'leadingMagnitude':str(max(map(abs,d[k-1]))),'leakageThroughThree':[list(map(str,row))for row in d],**static(Vq)}
 return ans
if __name__=='__main__':
 T=json.load(open('external-tables.json'));R=gzread('residuals.json.gz');A=json.load(open('audit.json'))
 S={k:compute(v,R[k],A[k])for k,v in T.items()}
 gzwrite('scores.json.gz',S)
 for k,z in S.items():
  print(k,z['order'],z['stages'],z['family'],z['conventionalNorms'],z['relativeNorms'],z['staticApprox384']['maxA'],flush=True)
