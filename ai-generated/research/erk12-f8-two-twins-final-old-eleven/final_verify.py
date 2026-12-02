"""Outward existence of the three original moment equations and ordered real tails."""
from final_core import data,ev,G as Jacobi
from deficient_ad import D,dQ,aQ,sqrt
from flint import arb,ctx
from itertools import combinations
from math import prod
from fractions import Fraction as Q
from pathlib import Path
import json
ctx.prec=850
Z,O=aQ(0),aQ(1)
from sympy import jacobi,Symbol,Poly,Rational,integrate
xx=Symbol("X")
for j,g in enumerate(Jacobi):
    J0=Poly(jacobi(j,1,1,2*xx-1)/(j+1),xx)
    assert [J0.nth(k)for k in range(j+1)]==g
for j in range(7):
    hj=Poly.from_list(Jacobi[j][::-1],xx).as_expr()
    for k in range(j):
        assert integrate(hj*xx*(xx-1)*xx**k,(xx,0,1))==0
    if j<=3:
        assert integrate(hj*hj*xx*(xx-1),(xx,0,1))==-Rational(1,(2*j+3)*(j+1)*(j+2))
src=json.loads((Path(__file__).resolve().parent/"final_center.json").read_text())
cen=list(map(aQ,src["center"]))
P=[list(map(aQ,p))for p in src["pre"]]
eps=aQ("1e-115")
Box=[D(arb(x,eps),tuple(aQ(j==i)for j in range(3)))for i,x in enumerate(cen)]
U,W=data(dQ,*Box,sqrt)
UC,_=data(dQ,*map(D,cen),sqrt)
for i,p in enumerate(P):
    assert abs(sum(a*b.x for a,b in zip(p,UC)))<aQ("1e-178")
    L=[aQ(i==j)-sum(a*b.d[j]for a,b in zip(p,U))for j in range(3)]
    assert sum(map(abs,L))<aQ("1e-65")
assert all(0 in q.x for q in [*U,*W['zeroes'],W['oldt']])
assert abs(W['alias'].x)>aQ(100)
u,r,p=[x.x for x in Box]
s,t=[W[k].x for k in ('s','t')]
yy=[q.x for q in W["labels"]]
gam=[q.x for q in W["ratios"]]
def bracket(f,N,d):
    a,b=[aQ(Q(N+i,10**d))for i in (0,1)]
    assert f(a)*f(b)<0
    return arb(aQ(Q(2*N+1,2*10**d)),aQ(Q(1,2*10**d)))
tail=[bracket(lambda x:ev([q.x for q in W["W"]],x),n,95)for n in src["tail"]]
Y=[*[p*q for q in yy],*tail,O,Z]
def nd(s):
    a=[O]
    for x in s:
        a=[-x*a[0]]+[v-x*w for v,w in zip(a,a[1:])]+[a[-1]]
    return a
def integ(a):
    return sum((v/(i+1)for i,v in enumerate(a)),Z)
def ck(a,b):
    e=a-b
    assert 0 in e and abs(e)<aQ("1e-55"),e
g=[integ(nd(x for j,x in enumerate(Y)if j!=i))for i in range(10)]
bb=[t/prod(x-y for j,y in enumerate(Y)if j!=i)for i,(t,x) in enumerate(zip(g,Y))]
for q,t0 in zip(gam,g):
    ck(q,t0/g[0])
for j in range(12):
    ck(sum(w*x**j for w,x in zip(bb,Y)),O/(j+1))
gap=min(abs(x-y)for x,y in combinations(Y,2))
weak=min(map(abs,bb))
assert gap>aQ(".029") and weak>aQ(".020") and any(x<0 for x in bb)
print("original 3D moment contraction <1e-65, displacement <1e-178; outward guards")
print("local u,t,r and physical p",*(x.str(15,radius=False)for x in [u,t,r,p]))
print("three independent real cubic roots; gap>.029 and |mass|>.020; actual r-alias>100")
