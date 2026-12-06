"""Principal profiles of the exact minimum17 witness and pinned rational controls."""
import argparse,math,json
from pathlib import Path
from functools import cache
from flint import arb,ctx,fmpq
from core import Q,G,trees,fac,sym,weights,gzwrite,gzread,dump,sha
from profiles import static
def cv(x):return arb(fmpq(str(Q(x))))
def ball(x):a,b=map(cv,x);return a.union(b)
def table(z):return tuple(tuple(ball(x)for x in row)for row in z['A']),tuple(ball(x)for x in z['b'])
def round_interval(x,q):
 with G.context(precision=q):return tuple(Q(G.mpfr(Q(v)))for v in x)
def rounding(z,q):
 A=[];U=[];b=[];v=[];exceptions={}
 for i,row in enumerate(z['A']):
  r=[];s=[]
  for j,x in enumerate(row):
   lo,hi=round_interval(x,q)
   r.append(lo if lo==hi else Q(0));s.append((lo,hi))
   if lo!=hi:
    assert (i,j)==(11,10) and lo<=0<=hi and max(abs(lo),abs(hi))<Q(1,10**190)
    exceptions[(i,j)]=max(abs(lo),abs(hi))
  A.append(tuple(r));U.append(tuple(s))
 for x in z['b']:
  lo,hi=round_interval(x,q);assert lo==hi;b.append(lo);v.append((lo,hi))
 return (tuple(A),tuple(b)),(tuple(U),tuple(v)),exceptions
def interval(x):return [str(x.lower().fmpq()),str(x.upper().fmpq())]
def norm(U):
 a,b=sum(map(abs,U),arb(0)),sum((x*x for x in U),arb(0)).sqrt();L=max(abs(x).lower()for x in U);H=max(abs(x).upper()for x in U);c=L.union(H)
 return {k:float(v.mid())for k,v in zip(('L1','L2','Linf'),(a,b,c))},{k:str(v)for k,v in zip(('L1','L2','Linf'),(a,b,c))}
def profile(key,z):
 ctx.prec=448;A,b=table(z);p=z['order'];s=len(b);one=(arb(1),)*s
 AR=[[(j,a)for j,a in enumerate(row)if not a.is_zero()]for row in A];B=[(j,a)for j,a in enumerate(b)if not a.is_zero()]
 @cache
 def av(t):return tuple(sum((a*v[j]for j,a in row),arb(0))for row in AR for v in [phi(t)])
 def phi(t):return one if not t else tuple(math.prod(v,start=arb(1))for v in zip(*(av(u)for u in t)))
 U,V=[],[];maxrad=0.
 for n in range(1,p+2):
  count=0
  for t in trees(n):
   v=phi(t);e=sum((a*v[j]for j,a in B),arb(0))*fac(t)-1
   if n<=p:assert e.contains(0),(key,n,t);maxrad=max(maxrad,float(e.rad().upper()))
   else:U.append(e);V.append(e/(fac(t)*sym(t)));count+=not e.contains(0)
  print(key,'grade',n,len(trees(n)),count,flush=True)
 rn,ri=norm(U);cn,ci=norm(V);assert rn['Linf']>0
 R=[arb(1)];u=one
 for j in range(1,s+1):
  v=sum((a*u[j]for j,a in B),arb(0));u=tuple(sum((a*u[j]for j,a in row),arb(0))for row in AR)
  if j<=p:
   q=cv(Q(1,math.factorial(j)));assert (v-q).contains(0);v=q
  R.append(v)
 first=R[p+1]*math.factorial(p+1)-1;assert not first.contains(0),key
 T,_,ex=rounding(z,384)
 ans={'order':p,'stages':s,'family':z['family'],'group':'internal-exact','linearOrder':p,
 'relativeNorms':rn,'conventionalNorms':cn,'normIntervals':{'relative':ri,'conventional':ci},
 'provenNonzeroPrincipalCount':count,'principalCount':len(U),'lowerMaxRadius':maxrad,
 'R':[interval(v)for v in R],'firstChainRelativeFloat':float(first.mid()),'firstChainRelativeInterval':str(first),
 'staticApprox384':static(T),'format':{},'unknownRoundedEntryBounds':{'384':{str(k):str(v)for k,v in ex.items()}}}
 for q in (11,24,53,113):
  T,I,e=rounding(z,q);W=weights(T,3)
  d=[[(x-Q(1,fac(t)))*Q(2)**q/sym(t)for x,t in zip(row,trees(n))]for n,row in enumerate(W,1)]
  k=next(n for n,row in enumerate(d,1)if any(row))
  # The sole unresolved A coefficient has no influence on grade one.
  # All investigated formats have nonzero grade-one storage error.
  if e:assert k==1
  ans['format'][str(q)]={'leadingGrade':k,'leadingMagnitude':str(max(map(abs,d[k-1]))),'leakageThroughThreeRepresentative':[list(map(str,row))for row in d],**static(T)}
  ans['unknownRoundedEntryBounds'][str(q)]={str(k):str(v)for k,v in e.items()}
  # Other scores are evaluated at the zero surrogate. Uncertainty is
  # explicitly retained and checked against actual step arithmetic.
 return ans
def all_tables(path):
 D=json.load(open('tableau-enclosures.json'));D['family']='repeated-terminal-real17'
 ans={'RKResearchERK11-min17':D}
 X=gzread(path/'tableaux.json.gz');K=('ERK11-offmesh20','ERK11-signed25','ERK11-weighted23')
 for k in K:
  z=X[k];assert z['p']==11 and z['kind']=='uncorrected'
  ans[k]={'order':11,'stages':len(z['b']),'family':z['pedigree'],'A':[[[x,x]for x in row]for row in z['A']],'b':[[x,x]for x in z['b']]}
 return ans
if __name__=='__main__':
 a=argparse.ArgumentParser();a.add_argument('--catalog',type=Path,required=True);a=a.parse_args()
 D=all_tables(a.catalog);S={}
 for k,z in D.items():
  S[k]=profile(k,z);print(k,S[k]['conventionalNorms'],S[k]['relativeNorms'],'chain',S[k]['firstChainRelativeFloat'],flush=True)
 gzwrite('scores.json.gz',S)
 dump('pinned-catalog.json',{'sha256':sha(a.catalog/'tableaux.json.gz'),'outputs':list(D),'scope':'Rational comparator methods previously exactly verified; no coefficient data duplicated.'})
