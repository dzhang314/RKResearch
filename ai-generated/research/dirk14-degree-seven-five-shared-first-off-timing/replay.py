#!/usr/bin/env python3
"""Fixed Lobatto old ranks and original first-off chronology checks."""
import sympy as S
from hashlib import sha256
from pathlib import Path
from flint import nmod_mat
from itertools import combinations
from runpy import run_path
import contextlib,io
old=Path(__file__).resolve().parent.parent/"dirk14-degree-seven-nonzero-sixth-moving-unscaled-order14-cap"
assert sha256((old/"SHA256SUMS").read_bytes()).hexdigest()==(
    "3e4ffd802d9b3a0afd08e25bfb8ef526a2df40b42c07ff3159c242da99afc1d6")
assert sha256((old/"replay.py").read_bytes()).hexdigest()==(
    "6789137095eb69f50875706410b02b6c20b0001997684668c4b0a2a6272696f8")
with contextlib.redirect_stdout(io.StringIO()):
 m=run_path(str(old/"replay.py"))
xx=S.symbols("x")
J=S.Poly(S.jacobi(6,1,1,2*xx-1),xx).primitive()[1]
C=m["c"];H0=m["h"];G0=m["g"]
def check_old(p,R):
  iv=lambda z:pow(z%p,-1,p)
  mod=lambda z:int(S.numer(z))*iv(int(S.denom(z)))%p
  MM=list(map(lambda a:[mod(z)for z in a],(C,H0,G0)))
  c,H,G=MM
  decbad=[]; resbad=[]; epsbad=[]; ratios=[]; polar=[]; si=[]
  n=0
  for off in combinations(R,2):
    sites=[z for z in R if z not in off]
    for a in sites:
      n+=1
      la=(1-a)%p
      xold=[(1-la*z)%p for z in c]
      appended=[z for z in sites if z!=a]
      xold=xold+appended
      h=H+[0]*3; g=G+[0]*3; cu=c+[(1-z)*iv(la)%p for z in appended]
      fs=[[z**j % p for j in range(8)]+[y,c0*y%p,c0*c0*y%p,b]for z,c0,y,b in zip(xold,cu,h,g)]
      A=nmod_mat(fs,p)
      if A.det()==0:
        decbad.append((off,a))
        continue
      d=nmod_mat([[z**3*h%p,z**4*h%p]for z,h in zip(cu,h)],p)
      V=A.inv()*d
      W=nmod_mat([[z**j%p for j in range(8)]+[0]*4 for z in off],p)*V
      if W.det()==0:
        resbad.append((off,a))
      d_u=[(1-z)*iv(la)%p for z in appended]
      for u in d_u:
        if 0 in [u,(u-1)%p,(5*u-2)%p,(7*u-6)%p]:
          ratios.append((off,a,u))
        pv=(35*u**3-60*u**2+30*u-4)%p
        if pv==0:
          polar.append((off,a,u)); continue
        jet=(1575*u**4-3960*u**3+3418*u**2-1108*u+80)%p
        if jet==0:
          si.append((off,a,u))
  assert n==60
  return len(decbad),len(resbad),len(ratios),len(polar),len(si)

from itertools import permutations
from functools import lru_cache
def mod_arith(p):
 iv=lambda z:pow(z%p,-1,p)
 @lru_cache(None)
 def hull(V):
  f=[1]
  for x in V:
   g=[0]*(len(f)+1)
   for i,a in enumerate(f):
    g[i]=(g[i]-x*a)%p
    g[i+1]=(g[i+1]+a)%p
   f=g
  return f
 def pr(V,z):
  q=1
  for x in V:q=q*(z-x)%p
  return q
 @lru_cache(None)
 def rows(nod,z):
  # Integrated cardinal numerators with coefficients x^j.
  return [[a*iv(pr(nod[:i]+nod[i+1:],y))%p for a in hull(tuple(sorted(nod[:i]+nod[i+1:])))]
         for i,y in enumerate(nod)]
 def rw(nod,z,h):
  rr=rows(nod,z)
  return [(sum(a*z**(j+1)*iv(j+1) for j,a in enumerate(v))
        +sum(v[j]*g for j,g in h.items()))%p for v in rr]
 return iv,pr,rows,rw
def check_early(p,rr):
 iv,pr,rows,rw=mod_arith(p)
 dot=lambda a,b:sum(x*y for x,y in zip(a,b))%p
 p5zero=set()
 gate_bad=[]
 n=0
 def interp(s,t,a,b,u):
  k1=(b-a)*iv(t-s)%p
  return (a+k1*(u-s))%p
 for r,q in permutations(rr,2):
  X=set(rr)-{r,q}|{1}
  for ignored in X:
   A=tuple(sorted(X-{ignored}))
   full=(0,)+A+(r,)
   aa=rw(full,r,{})[1:-1]
   if 0 in aa:
    p5zero.add((r,q,ignored))
    continue
   hs0={t:iv(a*pr(tuple(z for z in A if z!=t),t)) for t,a in zip(A,aa)}
   for s,t,u,v in permutations(A):
    n+=1
    K=s**3*iv(6*hs0[s])%p
    h,j,k=[K*hs0[z]%p for z in (s,t,u)]
    a2=rw((0,s,t),t,{2:j})
    Mh2=dot(a2,[0,h,j])
    C2=(dot(a2,[0,s**3,t**3])-t**4*iv(4))*iv(j)%p
    Cu=interp(s,t,3*s*iv(2),C2,u)
    a3=rw((0,s,t,u),u,{2:k,3:k*Cu})
    want=k*interp(s,t,s*iv(2),Mh2*iv(j),u)%p
    f=(dot(a3,[0,h,j,k])-want)%p
    if f==0:gate_bad.append((s,t,u,v,ignored,r,q))
 assert n==3600
 return len(p5zero),len(gate_bad)

p=1237
roots=[184,435,507,731,803,1054]
F=S.Poly(J,xx,modulus=p)
assert F.degree()==6 and S.isprime(p) and 0 not in roots and 1 not in roots
assert len(roots)==len(set(roots))==6
assert F.monic()==S.Poly(S.prod(xx-z for z in roots),xx,modulus=p)
assert J.count_roots(0,1)==6
assert check_old(p,roots)==(0,0,0,0,0)
print("All 60 literal old decoders, off minors and first old print/ratio guards are units.")
assert check_early(p,roots)==(0,0)
print("All 3,600 early first-off chronologies fail the true third marked read.")
