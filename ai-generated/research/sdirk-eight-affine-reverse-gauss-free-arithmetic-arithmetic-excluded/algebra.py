"""Exact polynomial arithmetic over K=Q(v), v²=1/2."""
from flint import fmpq_mpoly_ctx,fmpq as Q
from functools import lru_cache
from itertools import product,combinations,permutations
from math import prod
from pathlib import Path
import sympy as sy,json,time
C=fmpq_mpoly_ctx.get(('x','g','s','w','y','v'));x,g,s,w,y,v=C.gens();one=C.constant(1);zero=one-1;rel=v*v-Q(1,2)
def can(a):return a%rel
def co(a,i,j):return C.from_dict({tuple(0 if k==i else d for k,d in enumerate(m)):z for m,z in a.to_dict().items() if m[i]==j})
def bar(a):return C.from_dict({m:(-z if m[-1] else z) for m,z in a.to_dict().items()})
def div(a,b):
 a=can(a);b=can(b)
 if b.degrees()[5]>0:u=bar(b);q,r=divmod(can(a*u),can(b*u))
 else:q,r=divmod(a,b)
 assert not r and can(q*b)==a;return q
def sub(a,i,t):return can(sum((co(a,i,j)*t**j for j in range(a.degrees()[i]+1)),zero))
def hom(a,i,n,d,deg):return can(sum((co(a,i,j)*n**j*d**(deg-j) for j in range(deg+1)),zero))
K=sy.QQ.algebraic_field(sy.sqrt(2));G=sy.Symbol('G')
def tosy(a):
 dd={}
 for ms,z in a.to_dict().items():
  assert not any(ms[i] for i in (0,2,3,4));t=sy.QQ(int(z.p),int(z.q)*(2 if ms[5] else 1));z0=K([t,0]) if ms[5] else K([t]);dd[(ms[1],)]=dd.get((ms[1],),K.zero)+z0
 return sy.Poly.from_dict(dd,G,domain=K)
def back(a):
 dd={}
 for (j,),c in a.rep.to_dict().items():
  cc=c.to_list()
  if cc:dd[(0,j,0,0,0,0)]=Q(int(cc[-1].numerator),int(cc[-1].denominator))
  if len(cc)>1:dd[(0,j,0,0,0,1)]=2*Q(int(cc[-2].numerator),int(cc[-2].denominator))
 return C.from_dict(dd)
def mono_content(ps):
 a=None
 for z in ps:
  dd={}
  for (i,j,k,b,n,t),c in z.to_dict().items():dd.setdefault((i,k,b,n),{})[(0,j,0,0,0,t)]=c
  for d in dd.values():
   g=tosy(C.from_dict(d));a=g.monic() if a is None else a.gcd(g)
   if a.degree()==0:return one
 return back(a)
def nogcd(a,b):z=mono_content((a,b));return div(a,z),div(b,z)
def det(cols):
 return can(sum(((-1)**sum(q[i]>q[j] for i,j in combinations(range(4),2))*prod((cols[k][q[k]] for k in range(4)),start=one) for q in permutations(range(4))),zero))
def qres(P,H,idx):
 n=H.degrees()[idx];a,b,c=co(P,idx,2),co(P,idx,1),co(P,idx,0);assert n>=1 and a
 U,V,D=co(H,idx,n-1),co(H,idx,n),one
 for j in reversed(range(n-1)):
  D=can(a*D);U,V=can(D*co(H,idx,j)-c*V),can(a*U-b*V)
 return div(can(a*U*U-b*U*V+c*V*V),D)
