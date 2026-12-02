"""Outward rational contraction and physical scalar/true donor guards."""
from shifted6 import data,ar,det
from ad3 import D,dQ,aQ,sqrt
from pathlib import Path
from flint import arb,ctx
from math import prod
import json
ctx.prec=810
Q=aQ
src=json.loads((Path(__file__).resolve().parent/"shifted6_center.json").read_text())
center=list(map(Q,src["center"]))
P=[list(map(Q,row))for row in src["pre"]]
eps=Q("1e-100")
X=[D(arb(x,eps),tuple(Q(i==j)for i in range(3)))for j,x in enumerate(center)]
U,d=data(dQ,*X,sqrt)
UC,_=data(dQ,*map(D,center),sqrt)
assert all(abs(sum(v*q.x for v,q in zip(row,UC)))<Q("1e-164")for row in P)
for i,row in enumerate(P):
  E=[Q(i==j)-sum(v*q.d[j]for v,q in zip(row,U))for j in range(3)]
  assert sum(map(abs,E))<Q("1e-50")
for chk in [*U,*d['dvd'],d['prefix'],*d['A'][3:]]:
  assert 0 in chk.x and abs(chk.x)<Q("1e-75"),chk.x
assert 0 not in d['piv'].x
u,p,v=[x.x for x in X]
Y=[p*y.x for y in d['Y']]
h=d['h'].x
o,z=Q(1),Q(0)
mul,lp,nd,ev,ip,J,dv=ar(Q)
W=[w.x for w in d['W']]
from fractions import Fraction
def iso(l,r,N=220):
    a,b=map(Fraction,(l,r));L=ev(W,Q(a))
    assert L*ev(W,Q(b))<0
    for _ in range(N):
        m=(a+b)/2;v=ev(W,Q(m))
        assert 0 not in v
        if L*v>0:a=m
        else:b=m
    return arb(Q((a+b)/2),Q((b-a)/2))
vv=iso(".07774",".07775")
roots=[vv,iso(".25558",".25559"),iso(".73760",".73761"),iso(".91613",".91614")]
assert v in vv
P0=[*Y,*roots,z,o]
assert all(abs(x-y)>Q(".017")for i,x in enumerate(P0)for y in P0[:i])
L=[nd(v for j,v in enumerate(P0)if i!=j)for i in range(len(P0))]
g=list(map(J,L))
b=[v/ev(q,y)for v,q,y in zip(g,L,P0)]
assert all(abs(v)>Q(".022")for v in b),b
assert any(v<0 for v in b) and any(v>0 for v in b)
for a,q in zip(d['co'],g):
    r=a.x-q/g[0]
    assert 0 in r and abs(r)<Q("1e-54")
Hs=[g[0]*(y/p-h)/(gi*(1-h))for y,gi in zip(P0,g)]
def actions(j):
    y=P0[j]/p;v=y*(y-1)
    return [y*v,v,Hs[j]-y,y*y*v,(y-1)*Hs[j]]
D5=det([actions(j)for j in range(1,6)])
assert 0 not in D5
print("original 3D sixth root contraction <1e-50; displacement <1e-164")
print("true u,p,v:",*(x.str(15,radius=False)for x in (u,p,v)))
print("live s/u/t/r/v fifth donor determinant",D5.str(15,radius=False))
print("all distinct physical nodes gap>.017, mixed signed masses >.022")
