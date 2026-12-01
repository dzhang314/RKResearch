"""Original-field raw projection, exact factor coverage, rational Sturm and root isolation."""
from fractions import Fraction
from itertools import combinations
from functools import reduce
import json,os
from pathlib import Path
from flint import fmpz_poly as Z, fmpq_poly as Q, fmpq
from word_matrix import projection,L
BASE=Path(__file__).resolve().parent

def chain(f):
 a=[Q(f),Q(f).derivative()]
 while a[-1]:
  r=-(a[-2]%a[-1]);a.append(r/abs(r[r.degree()]) if r else r)
 return a[:-1]
def variation(a,x):
 v=[]
 for p in a:
  u=p[p.degree()]*(-1)**p.degree() if x=='-' else p[p.degree()] if x=='+' else p(fmpq(x.numerator,x.denominator))
  if u:v.append(1 if u>0 else -1)
 return sum(i!=j for i,j in zip(v,v[1:]))
def intervals(p,level=48):
 s=chain(p);v0=variation(s,Fraction(0));vm=variation(s,'-');vp=variation(s,'+');assert v0==vm # no nonpositive root for the ten retained factors
 hi=Fraction(1)
 while variation(s,hi)>vp:hi*=2
 todo=[(Fraction(0),hi,v0,vp)];sol=[]
 while todo:
  a,b,k,h=todo.pop()
  if h==k:continue
  if k==h+1 and b-a<=Fraction(1,2**level):sol.append((a,b));continue
  d=(a+b)/2;v=variation(s,d);assert Q(p)(fmpq(d.numerator,d.denominator))!=0;todo.extend([(a,d,k,v),(d,b,v,h)])
 return sorted(sol),[vm,v0,vp]
def check(write=False):
 ss=list(combinations(range(1,7),4));factors={};layouts={};rc={}
 for S in ss:
  f,h,r=projection(S);assert r.degree()==204 and all(v.degree()>=0 for v in [f[-1],h[-1]])
  unit,fac=r.factor();assert r==reduce(lambda w,pe:w*pe[0]**pe[1],fac,Z([unit]))
  tuples=[]
  for p,e in fac:
   k=tuple(map(int,p));key=('g' if k==(0,1) else 'L' if p==L or p==-L else 'd'+str(p.degree()));assert key not in factors or factors[key]==k
   factors[key]=k;tuples.append((key,int(e)))
  name=''.join(map(str,S));layouts[name]=dict(sorted(tuples));rc[name]=int(unit);print('slots',name,'raw cubic coefficient degrees',[u.degree() for u in f],[u.degree() for u in h],'binary resultant degree',r.degree(),'factors',layouts[name])
 keys=sorted(set(factors)-{'g','L'},key=lambda k:int(k[1:]));assert [len(factors[k])-1 for k in keys]==[5,7,9,17,24,28,33,39,42,81]
 tab={};rootset=[]
 for k in keys:
  f=Z(list(factors[k]));v,sv=intervals(f);tab[k]={'sturm':sv,'isolators':[[str(a),str(b)] for a,b in v]};rootset += [(a,b,k) for a,b in v]
  print(k,'negative/zero/positive-infinity variations',sv,'real',len(v))
 rootset.sort();assert len(rootset)==97 and all(x[1]<y[0] for x,y in zip(rootset,rootset[1:]));assert sum(len(factors[k])-1 for k in keys)==285
 internal={}
 for S in combinations(range(1,7),5):
  cs=set.intersection(*(set(layouts[''.join(map(str,u))]) for u in combinations(S,4)))-{'g','L'};assert cs=={'d9'};internal[''.join(map(str,S))]=sorted(cs)
 data={'representation':'ascending integer coefficients; squarefree pairwise coprime primitive factors; disjoint open dyadic isolators','factors':{k:list(factors[k]) for k in ['g','L',*keys]},'rawResultantFactorization':layouts,'rawResultantIntegerUnit':rc,'realCertificates':tab,'fiveSingletonIntersection':internal}
 dest=BASE/'candidates.json';raw=json.dumps(data,indent=2,sort_keys=True)+'\n'
 if write:dest.write_text(raw)
 else:assert dest.read_text()==raw
 print('strict noncancelling depth-seven union: degree 285, 97 distinct real candidates, all positive; five interior singletons: only d9 with three positive candidates')
if __name__=='__main__':check(os.environ.get('RK8_EMIT')=='1')
