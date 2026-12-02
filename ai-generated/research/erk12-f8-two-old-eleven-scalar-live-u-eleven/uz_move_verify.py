"""Rational cube/contraction on the original W row, node, sixth contact."""
from uz_live import equations,ar
from uz_ad import aQ,dQ,D
from pathlib import Path
from flint import arb,ctx
import json

def root_interval(f,lo,hi,n=360):
    from fractions import Fraction as F
    lo,hi=F(lo),F(hi)
    a,b=f(aQ(lo)),f(aQ(hi))
    assert (a<0 and b>0)or(a>0 and b<0),(a,b)
    sg=1 if a>0 else -1
    for _ in range(n):
        m=(lo+hi)/2;s=f(aQ(m))
        assert 0 not in s,(lo,hi,s)
        if sg*s>0:lo=m
        else:hi=m
    mid=aQ((lo+hi)/2);wd=aQ((hi-lo)/2)
    return arb(mid,wd)

ctx.prec=680
source=json.loads((Path(__file__).resolve().parent/"uz_move_center.json").read_text())
u=dQ(source["u"])
C=list(map(aQ,source["center"]))
pre=[list(map(aQ,row))for row in source["pre"]]
eps=aQ("1e-100")
o,z=aQ(1),aQ(0)
X=[D(arb(x,eps),tuple(aQ(i==j)for i in range(3)))for j,x in enumerate(C)]
FX,M=equations(*X,dQ,u,tuple(source["pivot"]),full=True)
FC=equations(*map(D,C),dQ,u,tuple(source["pivot"]))
cx=[sum(v*q.x for v,q in zip(row,FC))for row in pre]
assert max(map(abs,cx))<aQ("1e-150")
E=[[aQ(i==j)-sum(v*q.d[j]for v,q in zip(row,FX))for j in range(3)]for i,row in enumerate(pre)]
assert all(sum(map(abs,row))<aQ("1e-49")for row in E)
assert all(0 in f.x for f in FX)
m=lambda a:a.x
p,r,v=map(m,X)
c=M['c'];s,t=map(m,[c['s'],c['t']]);u=u.x
for d in [*M["pivs"],*M["g"],c['pivot'],c['vt'],c['dx'][0],M['A1'],M['Axi'],
          M['Bprime'],M['ct'],M['xstar'][0]]:
    assert 0 not in d.x
for v0 in [*M['rs'],*c['raw_high']]:
    assert 0 in v0.x and abs(v0.x)<aQ("1e-74")
# Four roots of W, with the algebraic v from the three-variable root the fourth by isolation.
mul,lp,nd,ev,ip,J,dv=ar(aQ)
W=list(map(m,M['W']))
roots=[root_interval(lambda x:ev(W,x),a,b,250)for a,b in [
    ('.07359','.07360'),('.33335','.33337'),('.65656','.65658'),('.90404','.90406')]]
assert v in roots[-1]
Y=[p,p*s,p*u,p*t,r,*roots,z,o]
assert min(abs(x-y)for i,x in enumerate(Y)for y in Y[:i])>aQ(".042")
assert all(0 not in ev([i*w for i,w in enumerate(W)][1:],x)for x in roots)
g=[];mass=[]
for i,x in enumerate(Y):
    P=nd(y for j,y in enumerate(Y)if j!=i)
    g.append(J(P));mass.append(g[-1]/ev(P,x))
assert min(map(abs,mass))>aQ("5.5e-9")
assert any(q<0 for q in mass)and any(q>0 for q in mass)
assert all(abs(a.x-b)<aQ("1e-75")and 0 in a.x-b for a,b in zip(M["g"],g))
print("exact regular 3D cube: center displacement < 1e-150, contraction < 1e-49")
print("true 11-node mesh: min gap > .042, mixed live masses > 5.5e-9")
print("r, p, sixth:",*(x.str(15,radius=False)for x in (r,p,v)))
print("distinct W roots:",*(x.str(15,radius=False)for x in roots))
print("both mixed highest coefficients, actual r←t and sixth cross are strictly nonzero")
