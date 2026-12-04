from flint import arb as A, arb_poly as P, arb_mat as M, ctx
from math import prod
ctx.dps=435
O=A(1); Z=A(0); X=P([0,1]);u=(5-A(5).sqrt())/10
oldmark=[0,0,(O+A(5).sqrt())/1800,(O-A(5).sqrt())/1800,-O/180]
def nz(x):
 assert 0 not in x
 return x
def sole(m,v):return [r[0] for r in m.solve(M([[a]for a in v])).tolist()]
def hull0(xs):return prod((X-t for t in xs),start=P([1]))
def fit0(xs,ys):return P(sole(M([[t**j for j in range(len(xs))]for t in xs]),ys))
def bracket(p,mid,eps,steps=205):
 a=A(mid)-A(eps);b=A(mid)+A(eps);sg=p(a)>0
 assert (p(a)>0 and p(b)<0)or(p(a)<0 and p(b)>0)
 for i in range(steps):
  m=(a+b).mid()/2; y=p(m)
  if 0 in y:break
  if (y>0)==sg:a=m
  else:b=m
 return a.union(b)
