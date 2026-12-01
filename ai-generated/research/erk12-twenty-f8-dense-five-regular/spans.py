"""Exact real-variable dense-F5 geometry, independent leaf graft/profile census."""
import json
from fractions import Fraction as Q
from functools import lru_cache
from math import prod
from pathlib import Path
from hashlib import sha256
from sympy import QQ, Poly, ZZ
from sympy.polys.fields import field
from functools import reduce
K,t=field('t',QQ)
zero,one=K(0),K(1)
def clip(x):return K(Q(x))
def read(v):
    p,q=v
    ev=lambda coefficients:sum((clip(c)*t**i for i,c in enumerate(coefficients)),zero)
    return ev(p)/ev(q)
def ev(f,z):return sum((a*z**i for i,a in enumerate(f)),zero)
def integ(f,z):return sum((a*z**(i+1)/clip(i+1) for i,a in enumerate(f)),zero)
def dot(a,b):return sum((x*y for x,y in zip(a,b) if x and y),zero)
S=Path(__file__).resolve().parent.parent / "erk11-fourteen-joint-positive-shifts" / "opening.json"
assert sha256(S.read_bytes()).hexdigest() == "cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8"
p=json.loads(S.read_text())
A=[[read(v) for v in row]for row in p['A']]
Pi=[[read(v) for v in row]for row in p['Pi']]
for d,row in enumerate(A):A[d]=[v/t for v in row]
for d,row in enumerate(Pi):Pi[d]=[v*t**d for v in row]
o=tuple(one if i==0 else zero for i in range(8))
e=tuple(one if i==7 else zero for i in range(8))
assert tuple(r[0] for r in zip(*Pi))==o
assert tuple(sum(u,zero) for u in zip(*Pi))==e
assert [integ(r,one) for r in zip(*Pi)]==A[-1]+[zero]
print('literal dense5 scaled final fold')
# Enumerate using independent leaf grafts.
@lru_cache(None)
def graft(s):
    return frozenset([tuple(sorted((*s,())))]+[tuple(sorted((*s[:i],v,*s[i+1:]))) for i,u in enumerate(s) for v in graft(u)])
@lru_cache(None)
def size(s):return 1+sum(map(size,s))
@lru_cache(None)
def factor(s):return size(s)*prod(map(factor,s))
u={1:{()}}
for n in range(2,9):u[n]={v for s in u[n-1] for v in graft(s)}
@lru_cache(None)
def phi(s):
    V=[act(x)for x in s]
    return tuple(prod((v[i]for v in V),start=one)for i in range(8))
@lru_cache(None)
def act(s):return tuple(dot(row,phi(s))for row in A)
def err(s):
    n=size(s)
    p=[-dot(row,phi(s))for row in Pi]
    if n>5:p+=[zero]*(n-5)
    p[n-1]+=clip(Q(n,factor(s)))
    return tuple(p)
assert all(not any(err(v)) for n in range(1,6) for v in u[n])
H=[err(s)for s in sorted(u[6])]
U=[err(s)for s in sorted(u[7]) if max(map(size,s))<=5]
v=t*(12*t*t-45*t+40)/(15*(t-2)**2)
a, b, mu = v/t, 2/t, v**3*(3*v*v-15*v+20)/16
def contact(h):return ev(h,a)-mu*ev(h,b)
assert len(H)==20 and len(U)==28
assert all(not h[0] and not sum(h,zero) and not contact(h) for h in H)
assert all(not h[0] and not sum(h,zero) for h in U)
def rank(polyrows):
    rows={}
    for row in polyrows:
        row=list(row)
        for j in range(len(row)):
            x=row[j]
            if not x:continue
            if j not in rows:
                rows[j]=[u/x for u in row]
                break
            row=[u-x*v for u,v in zip(row,rows[j])]
    return len(rows)
assert rank(H)==3
assert rank([r+(zero,)for r in H]+U)==5
print('actual H rank 3 (20), U combined rank 5 (28 prime sources), both endpoints exact')
tpol = t.as_expr()
def pol(f):return Poly(f.as_expr(),tpol,domain=QQ)
# Primitive differences from the two selected actual size-six profiles.
hh=err(((),)*5)
low=[tuple(q-a*h[-1] for q,a in zip(h,hh)) for h in H]
r,s=low[3],low[11]
rows=range(1,4)
minors=[r[i]*s[j]-r[j]*s[i] for i in rows for j in rows if i<j]
assert all(minors)
assert reduce(lambda x,y:x.gcd(y), (pol(z.numer) for z in minors)).degree()==0
pv=Poly(12*tpol**2-45*tpol+40,tpol,domain=QQ)
bush7=err(((),)*6)
diff=[contact(tuple(r-r0*rr[-1] for r,r0 in zip(rr,bush7))) for rr in U]
g=reduce(lambda x,y:x.gcd(y), (pol(x.numer) for x in diff if x))
assert g.monic()==(pv**3).monic()
for shp in u[6]:
    h=err(shp); hp=err((shp,))
    assert not hp[0] and sum(hp,zero)==integ(h,one)
print('uniform size-six minor gcd 1; prime-seven contact gcd N(theta)^3; all 20 true unary endpoint integrals')
