"""Rigorous intervals and unique binary rounding for the exact upper20 witness."""
import sys,math,json,argparse
from pathlib import Path
from functools import cache
from flint import ctx,arb,fmpq
from core import Q,G,trees,fac,sym,weights,gzwrite,gzread,dump,sha
from profiles import static
def cv(x):return arb(fmpq(str(Q(x))))
def ball(x):
 a,b=map(cv,x);return a.union(b)
def interval(x):return [str(x.lower().fmpq()),str(x.upper().fmpq())]
def table(z):return tuple(tuple(ball(x)for x in row)for row in z['A']),tuple(ball(x)for x in z['b'])
def round_coeff(a,q):
 lo,hi=map(Q,a)
 with G.context(precision=q):
  u,v=Q(G.mpfr(lo)),Q(G.mpfr(hi))
 assert u==v,('unresolved exact rounding',a,q)
 return u
def roundT(z,q):return tuple(tuple(round_coeff(x,q)for x in row)for row in z['A']),tuple(round_coeff(x,q)for x in z['b'])
def norm(U):
 a,b=sum(map(abs,U),arb(0)),sum((v*v for v in U),arb(0)).sqrt()
 L=max(abs(v).lower()for v in U);H=max(abs(v).upper()for v in U);c=L.union(H)
 return {k:float(v.mid())for k,v in zip(('L1','L2','Linf'),(a,b,c))},{k:str(v)for k,v in zip(('L1','L2','Linf'),(a,b,c))}
def profile(z):
 ctx.prec=448;A,b=table(z);s=len(b);p=z['order'];AR=[[(j,a)for j,a in enumerate(row)if not a.is_zero()]for row in A];B=[(j,a)for j,a in enumerate(b)if not a.is_zero()]
 one=(arb(1),)*s
 @cache
 def av(t):return tuple(sum((a*v[j]for j,a in row),arb(0))for row in AR for v in [phi(t)])
 def phi(t):return one if not t else tuple(math.prod(v,start=arb(1))for v in zip(*(av(u)for u in t)))
 U,V=[],[];witness=0;maxrad=0.
 # The exact ordinary order theorem is in source, not inferred here. The
 # interval checks on all lower trees are an independent sanity check.
 for n in range(1,p+2):
  nr=0;rad=0.
  for t in trees(n):
   v=phi(t);e=sum((a*v[j]for j,a in B),arb(0))*fac(t)-1
   if n<=p:
    assert e.contains(0),(n,t)
    maxrad=max(maxrad,float(e.rad().upper()))
   else:
    U.append(e);V.append(e/(fac(t)*sym(t)));nr+=not e.contains(0)
  print('profile grade',n,len(trees(n)),nr,flush=True)
 rn,ri=norm(U);cn,ci=norm(V);R=[arb(1)];u=one
 for n in range(1,s+1):
  v=sum((w*u[j]for j,w in B),arb(0));u=tuple(sum((a*u[j]for j,a in row),arb(0))for row in AR)
  if n<=p:
   q=cv(Q(1,math.factorial(n)));assert (v-q).contains(0)
   v=q # exact identity from proven ordinary order
  R.append(v)
 first=R[p+1]*math.factorial(p+1)-1;assert not first.contains(0)
 S={'order':p,'stages':s,'family':'RKResearch-upper20','group':'internal-exact','linearOrder':p,
  'relativeNorms':rn,'conventionalNorms':cn,'normIntervals':{'relative':ri,'conventional':ci},
  'provenNonzeroPrincipalCount':nr,'allPrincipalCount':len(U),'lowerTreeMaxRelativeIntervalRadius':maxrad,
  'firstChainRelativeFloat':float(first.mid()),'firstChainRelativeInterval':str(first),
  'R':[interval(x)for x in R],'staticApprox384':static(roundT(z,384)),'format':{},
  'scope':'Independent interval magnitude check on previously proved exact real tableau. Exact order is not inferred from intervals containing zero.'}
 for q in (11,24,53,113):
  T=roundT(z,q);W=weights(T,3);d=[[(x-Q(1,fac(t)))*Q(2)**q/sym(t)for x,t in zip(row,trees(n))]for n,row in enumerate(W,1)]
  k=next(n for n,row in enumerate(d,1)if any(row));S['format'][str(q)]={'leadingGrade':k,'leadingMagnitude':str(max(map(abs,d[k-1]))),'leakageThroughThree':[list(map(str,r))for r in d],**static(T)}
 for q in (320,384):roundT(z,q)
 return S
if __name__=='__main__':
 z=json.load(open('tableau-enclosures.json'));S=profile(z)
 gzwrite('scores.json.gz',{'RKResearchERK12-upper20':S})
 print('upper20 principal',S['relativeNorms'],S['conventionalNorms'],'chain',S['firstChainRelativeFloat'],'nonzero',S['provenNonzeroPrincipalCount'],flush=True)
