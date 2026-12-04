"""Exact formulas and outward-rounded elementary real arithmetic; Python with python-flint."""
from flint import arb as A,arb_mat as M,arb_poly as P,ctx
from math import prod
ctx.prec=1400
O,Z=A(1),A(0);X=P([Z,O])
def nz(x):assert 0 not in x,x;return x
def dot(v,w):return sum((a*b for a,b in zip(v,w)),Z)
def sole(m,q):return [r[0]for r in m.solve(M([[z]for z in q])).tolist()]
def hull0(ts):return prod((X-t for t in ts),start=P([O]))
def fit0(ts,zs):return P(sole(M([[t**j for j in range(len(ts))]for t in ts]),zs))
def root(q,t,rad):
 a=A(str(t))-A(rad);b=A(str(t))+A(rad);sg=q(a)>0
 assert(sg and q(b)<0)or(q(a)<0 and q(b)>0),(a,b)
 for i in range(900):
  m=(a+b)/2;v=q(m)
  if 0 in v:break
  if(v>0)==sg:a=m
  else:b=m
 z=a.union(b);assert z.rad()<A('1e-232');return z
s=A('.923664805205');u=(5-A(5).sqrt())/10
leg=[P([O]),2*X-1]
for j in range(1,8):leg.append(((2*j+1)*(2*X-1)*leg[j]-j*leg[j-1])*(O/(j+1)))
a,b=sole(M([[leg[j](t)for j in(6,7)]for t in(Z,s)]),[-leg[8](t)for t in(Z,s)])
T0=leg[8]+a*leg[6]+b*leg[7]
rts=[root(T0,t,'.0001')for t in('.063258','.201377','.389987','.596471','.785166','.990418')]
H_0=P([sum((T0[j]/(j-i)for j in range(i+1,len(T0.coeffs()))),Z)for i in range(8)])
