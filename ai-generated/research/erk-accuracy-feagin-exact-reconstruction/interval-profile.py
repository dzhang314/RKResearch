"""Rigorous real interval principal norm and binary-coefficient profiles.

The order proof comes from the separate exact short-tree symmetry certificate.
This interval computation is only for error magnitudes, and does not infer
vanishing order conditions from small floating point residuals.
"""
from feagin import *
from mixed import mixed_load
from algebra import roundT,store as _store
from core import weights,sym
from profiles import static
from functools import cache
import hashlib

def profile(z):
 ring,T=mixed_load(z);A,b=T;p=z['order'];s=len(b)
 ctx.prec=448;basis=ring.arb_basis();C=[ring.evaluate(a,basis)for a in clocks(ring,T)]
 Ar=[[(j,ring.evaluate(a,basis))for j,a in enumerate(row)if any(a)]for row in A];B=[(j,ring.evaluate(a,basis))for j,a in enumerate(b)if any(a)]
 one=(arb(1),)*s
 @cache
 def av(t):
  v=phi(t)
  return tuple(sum((a*v[j]for j,a in row if not v[j].is_zero()),arb(0))for row in Ar)
 def phi(t):
  if not t:return one
  return tuple(math.prod(v,start=arb(1))for v in zip(*(av(u)for u in t)))
 rel=[];conv=[];nz=0;largest=None;start=time.monotonic()
 for i,t in enumerate(trees(p+1)):
  v=phi(t);W=sum((a*v[j]for j,a in B if not v[j].is_zero()),arb(0))
  z0=W*fac(t)-1;rel.append(z0);conv.append(z0/(fac(t)*sym(t)))
  if not z0.contains(0):nz+=1
  if largest is None or abs(z0).lower()>abs(largest[1]).upper():largest=(t,z0)
  if i%2000==0:print('principal intervals',i,'seconds',round(time.monotonic()-start,1),flush=True)
 def norm(U):
  vals=[sum(map(abs,U),arb(0)),sum((v*v for v in U),arb(0)).sqrt(),
        max(map(abs,U),key=lambda x:float(x.mid()))]
  # For maximum use enclosing extrema over *all* interval bounds,
  # not an assumption that the midpoint maximum is exact.
  topL=max(v.lower()for v in map(abs,U));topU=max(v.upper()for v in map(abs,U))
  vals[2]=topL.union(topU)
  assert all(v>0 for v in vals)
  return {k:float(v.mid())for k,v in zip(('L1','L2','Linf'),vals)}, {k:str(v)for k,v in zip(('L1','L2','Linf'),vals)}
 R=[ring.const(Q(1))];u=(ring.one,)*s
 for j in range(s):
  R.append(ring.dot(b,u));u=tuple(ring.dot(row,u)for row in A)
 while len(R)>1 and not any(R[-1]):R.pop()
 ell=next(j-1 for j in range(1,len(R)+1)if ring.scale(R[j]if j<len(R)else ring.zero,math.factorial(j))!=ring.one)
 assert ell>=p
 first=ring.sub(ring.scale(R[ell+1]if ell+1<len(R)else ring.zero,math.factorial(ell+1)),ring.one)
 assert not ring.evaluate(first,basis).contains(0)
 rn,ri=norm(rel);cn,ci=norm(conv)
 z={'order':p,'family':'Feagin','group':'published-family-member','stages':s,
  'relativeNorms':rn,'conventionalNorms':cn,'normIntervals':{'relative':ri,'conventional':ci},'linearOrder':ell,
  'firstChainRelativeFloat':float(ring.evaluate(first,basis).mid()),'R':[list(map(str,a))for a in R],
  'provenNonzeroPrincipalCount':nz,'principalTreeCount':len(rel),'witnessTree':str(largest[0]),'witnessRelativeInterval':str(largest[1]),
  'staticApprox384':static(roundT(ring,T,384)),'format':{}}
 for q in (11,24,53,113):
  V=roundT(ring,T,q);W=weights(V,3)
  d=[[(x-Q(1,fac(t)))*Q(2)**q/sym(t)for x,t in zip(row,trees(n))]for n,row in enumerate(W,1)]
  k=next((n for n,row in enumerate(d,1)if any(row)),None);assert k is not None
  z['format'][str(q)]={'leadingGrade':k,'leadingMagnitude':str(max(map(abs,d[k-1]))),'leakageThroughThree':[list(map(str,r))for r in d],**static(V)}
 return z
if __name__=='__main__':
 from core import gzwrite
 T=json.load(open('feagin12-exact-tables.json'));S={k:profile(z)for k,z in T.items()}
 gzwrite('feagin12-interval-scores.json.gz',S)
 print([(k,z['relativeNorms'],z['conventionalNorms'],z['provenNonzeroPrincipalCount'],z['linearOrder'])for k,z in S.items()])
