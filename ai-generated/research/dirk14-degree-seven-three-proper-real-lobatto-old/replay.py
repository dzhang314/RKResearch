#!/usr/bin/env python3
"""Exact three-proper Lobatto scalar attachment and actual scaled old rows."""
import contextlib
from functools import lru_cache
from hashlib import sha256
import io
from math import prod
from pathlib import Path
from runpy import run_path

from flint import arb, ctx
import sympy as S

pp=Path(__file__).resolve().parent.parent/"dirk14-degree-seven-nonzero-sixth-scaled-real-clean-bank"
assert sha256((pp/"SHA256SUMS").read_bytes()).hexdigest()==(
    "86c02ea0753c65ca29c516ce1499a4f866065ff91263fab6fd1728837184629c")
assert sha256((pp/"replay.py").read_bytes()).hexdigest()==(
    "fc77bccf85017025bf43f557b3f591486273f5454e8e56e1d8b9ef2cbd801152")
with contextlib.redirect_stdout(io.StringIO()):
    b=run_path(str(pp/"replay.py"))
names=("a","u","t","Q","m","c","h","g","old","J","jj","val","make","polyval","det2","eps",
       "ball","nz","hull","clean","solve","dot","p6","pd","poly_eps")
globals().update({k:b[k]for k in names})
ctx.dps=230
Z,O=arb(0),arb(1)
jj=S.Poly(J,a,domain=S.QQ)
boxes=jj.intervals(eps=Q(1,10**157))
assert len(boxes)==6 and all(mul==1 and 0<lo<hi<1 for (lo,hi),mul in boxes)
rv=[hull(lo,hi)for (lo,hi),_ in boxes]
a0,t0,z0=rv[5],rv[4],rv[0]
lam=O-a0
tn,zn=(O-t0)/nz(lam),(O-z0)/nz(lam)
assert ball(".06412")<lam<ball(".06414")
P=m["P"]
F=S.cancel(eps[0]*pd-eps[1]*p6)
p0=99225*P*F
R=S.cancel(p0/(2*t**3*u*(t-1)**3*(t-u)*(u-1)))
assert S.denom(R)==1
assert len(S.Poly(R,t,u).terms())==14
assert S.Poly(R,u,t).degree_list()==(3,3)
rq,rd=make([R,S.diff(R,u)],(u,t))
lo,hi=map(Q,["2.46466894","2.46466896"])
fl,fr=polyval(rq,ball(lo),tn),polyval(rq,ball(hi),tn)
assert fl*fr<0 and 0 not in polyval(rd,hull(lo,hi),tn)
sgn=1 if fl>0 else -1
for _ in range(342):
    mid=(lo+hi)/2
    v=polyval(rq,ball(mid),tn)*sgn
    assert 0 not in v
    if v>0:lo=mid
    else:hi=mid
un=hull(lo,hi)
for z in (un,tn,zn):
    nz(val(P,z))
eps1=[poly_eps(e,un,tn)for e in eps]
mt=-val(pd,tn)/nz(eps1[1])
assert abs(mt).lower()>ball("1e-6")
assert 0 in val(p6,tn)+mt*eps1[0]
epsa=[poly_eps(e,un,zn)for e in eps]
epsb=[poly_eps(e,tn,zn)for e in eps]
assert abs(det2(epsa,epsb)).lower()>ball(50)
mz=solve(list(zip(epsa,epsb)),[-val(p6,zn),-val(pd,zn)])
assert all(0 not in x for x in mz)
print("Exact properly separated original first-clean cubic and both silent clean row actions paid.")

tr=[un,tn,zn]
cc=[lam*ball(x)for x in c]+[lam*x for x in tr]
rows=[[lam*ball(x)for x in row]for row in m["A"]]
rows += [[lam*x for x in r]for r in (
    clean(un,[],[]),clean(tn,[un],[mt]),clean(zn,[un,tn],mz))]
assert len(rows)==12 and all(len(row)==i+1 for i,row in enumerate(rows))
assert all(0 in sum(row)-x for row,x in zip(rows,cc))
assert min(abs(x-y).lower()for i,x in enumerate(cc)for y in cc[:i])>ball(".0036")
act=lambda x:[dot(row,x)for row in rows]
cf=lambda j:[x**j for x in cc]
hh=[lam**3*ball(x)for x in h]+[Z]*3
gg=[lam**5*ball(x)for x in g]+[Z]*3
assert all(0 in a-b/3-hh[i]for i,(a,b) in enumerate(zip(act(cf(2)),cf(3))))
Fcols=[cf(j)for j in range(8)]+[[x**j*h for x,h in zip(cc,hh)]for j in range(3)]+[gg]
d=[x**3*h for x,h in zip(cc,hh)]
decoder=list(zip(*Fcols))
dp=solve(decoder,d)
assert 0 not in dp[-1]
pr6=[x-y/7 for x,y in zip(act(cf(6)),cf(7))]
prd=act(d)
for f,raw in ((pr6,p6),(prd,pd)):
    assert 0 not in f[9]
    assert 0 in f[9]-lam**7*val(raw,un)
    assert all(0 in f[i] and abs(f[i]).upper()<ball("1e-83") for i in (0,7,10,11))
@lru_cache(None)
def phi(tr):
    if not tr:return (O,)*12
    return tuple(prod(a,start=O)for a in zip(*(act(phi(u))for u in tr)))
count=0
for n in range(1,9):
    for tree in old["trees"](n):
       z=phi(tree)
       for i in (0,7,9,10,11) if n<=7 else (0,7):
           q=z[i]-cc[i]**(n-1)*ball(Q(n,old["den"](tree)))
           assert 0 in q and abs(q).upper()<ball("1e-83")
       count+=1
assert count==200
print("All 12 literal old rows, the degree-seven decoder, nonzero first prints and 200 actual old profiles replayed.")

nodes=[Z]+rv+[O]
def card(X):
    p=[O]
    for z in X:
        q=[Z]*(len(p)+1)
        for i,a in enumerate(p):
            q[i]-=z*a
            q[i+1]+=a
        p=q
    return p
weights=[]
for i,x in enumerate(nodes):
    h0=card(nodes[:i]+nodes[i+1:])
    w=sum(a/(j+1) for j,a in enumerate(h0))/nz(sum(a*x**j for j,a in enumerate(h0)))
    assert w>0
    weights.append(w)
for q in range(14):
    assert 0 in sum(w*x**q for w,x in zip(weights,nodes))-O/(q+1)
q0,q1,q2=rv[1:4]
mass=[weights[i]for i in (2,3,4)]
new=[Z,q0,q1,q2,q0,q1,q2,q0]
wnew=[weights[0],mass[0]/3,mass[1]/2,mass[2]/2,mass[0]/3,mass[1]/2,mass[2]/2,mass[0]/3]
wold=[Z]*12
for i,j in ((0,7),(7,6),(10,5),(11,1)):
    wold[i]=weights[j]
assert all(x>0 for x in wnew) and wold[9].is_zero()
for j in range(14):
    assert 0 in sum(w*(O-x)**j for w,x in zip(wold,cc))+dot(wnew,[x**j for x in new])-O/(j+1)
print("True degree-thirteen scalar Lobatto rule, all three live proper pools, and an erased first-clean old weight.")
