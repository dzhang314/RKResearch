"""Exact tree/linear-polynomial score inventory for actual rounded representations."""
from families import *
D=json.loads((BASE/'design.json').read_text());TABS=gzread(BASE/'tableaux.json.gz');MODELS=json.loads((BASE/'models.json').read_text())
HS=sorted({Q(h)for m in MODELS for h in m['hs']})
def hashvec(r):return hashlib.sha256('\n'.join(str(x)for row in r for x in row).encode()).hexdigest()
def magn(r):return [float(max(map(abs,a)))for a in r]
def scores(T,p,ref=None):
 A,b=T;r=rel(T,p+2);P,V,R=polynomials(T)
 m=dict(maxCoefficient=float(max(Q(1),*map(abs,b),*[abs(x)for row in A for x in row])),
  internalForward=float(max(abs(x)for a in P for x in a)),internalBackward=float(max(abs(x)for a in V for x in a)),
  k1=float(sum(map(abs,b))),k2=float(2*sum(abs(b[i]*a)for i,row in enumerate(A)for a in row)),
  residualByGrade=magn(r),conventionalByGrade=[float(max(abs(x)/(fac(t)*sym(t))for x,t in zip(a,trees(n))))for n,a in enumerate(r,1)],
  residualVectorSHA256=hashvec(r),firstTwoExact=[list(map(str,a))for a in r[:2]],
  firstFailedGrade=next((i for i,a in enumerate(r,1)if any(a)),None),stabilityCoefficients=list(map(float,R)),
  scalarEnergy={str(h):scalar_energy(T,-h,(P,V,R))for h in HS})
 m['internalJoint']=max(1.,m['internalForward'],m['internalBackward'])
 if ref is not None:
  d=[[x-y for x,y in zip(a,b)]for a,b in zip(r,ref)]
  m['leakageByGrade']=magn(d);m['firstTwoLeakageExact']=[list(map(str,a))for a in d[:2]];m['leakageSHA256']=hashvec(d)
  m['leakageConventionalByGrade']=[float(max(abs(x)/(fac(t)*sym(t))for x,t in zip(a,trees(n))))for n,a in enumerate(d,1)]
 return r,m
def main():
 all0={}
 for n,z in TABS.items():
  T=load(z);p=z['target'];r,a=scores(T,p);assert not any(x for q in r[:z['order']]for x in q)
  b={}
  for q in D['precisions']:
   R=roundT(T,q);_,m=scores(R,p,r);o={'raw':m}
   if z['kind']=='near':_,o['groupedIntent']=scores(grouped(T,q),p,r)
   b[str(q)]=o
  all0[n]=dict(intended=a,formats=b)
  if len(all0)%21==0:print(len(all0),n,flush=True)
 gzwrite(BASE/'algebra.json.gz',all0);print(len(all0),'exact profiles',flush=True)
if __name__=='__main__':main()
