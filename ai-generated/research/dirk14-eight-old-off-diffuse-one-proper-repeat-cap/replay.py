#!/usr/bin/env python3
"""Exact two-parameter next-read obstruction after a genuine fourth-clock return."""
from hashlib import sha256
from math import prod
from pathlib import Path
import runpy
from sympy import QQ
from sympy.polys.fields import field
from sympy.polys.rings import ring

base=Path(__file__).resolve().parents[1]
for name,h in (
    ("dirk14-eight-old-restored-forced-origin","d056d26f482a560d706f5036965aa77275ee20ecb5968bf7f1e98c659e1a0e5c"),
    ("dirk14-eight-old-diffuse-d2-separated-five-cap","79caf8f9f616f503d16b25b402e18d25f70795bb09f884865939140a1062fffc"),
):
    pin=base/name/"SHA256SUMS"
    blob=pin.read_bytes()
    assert sha256(blob).hexdigest()==h
    for line in blob.decode().splitlines():
        v,f=line.split(maxsplit=1)
        assert sha256((pin.parent/f).read_bytes()).hexdigest()==v
runpy.run_path(str(base/"dirk14-eight-old-diffuse-d2-separated-five-cap"/"replay.py"))

F,r,w=field("r w",QQ)
O=F.one
R,Y=ring("Y",F)
J=lambda p:sum(u*Y**(j+1)/(j+1) for (j,),u in p.items())
ev=lambda p,x:sum(u*x**j for (j,),u in p.items())
ip=lambda xs,ys:sum(v*prod((Y-t)/(x-t) for t in xs if x!=t)
                      for x,v in zip(xs,ys))
def quo(p,d):
    q,e=divmod(p,d)
    assert not e
    return q

a=w*w/(w*w-5*w+5);b=-5*a/w;c=5*a/w**2
H=(a*Y+b*Y**2+c*Y**3)/6
assert a+b+c==1 and w==a*b/(b*b-6*a*c)
g1=-6*ev(J(H),O);g=(-ev(J(H),r)/ev(H,r)-g1)/(r-1);f=g1-g
F0=f+g*Y;k=c*(O/4+g)/6
z=-a*f/(6*k*r)
C=Y*(Y-1)*(Y-r)*(Y-z)
assert J(H)+H*F0==k*C
theta=-k/ev(F0,w);L=H+theta*C;L1=Y*H+theta*w*C
P=(Y-w)*C;p=(Y-w)*H;N=J(J(p))
assert ev(J(P),w)==ev(J(J(L)),w)==ev(J(J(L1)),w)==0
assert N==a*Y**3*(Y-w)**3/(36*w*w)
xs=[O,r,z,w];hs=[ev(L,t) for t in xs]
C0=ip(xs[:3],[-ev(J(p),x)/h for x,h in zip(xs[:3],hs[:3])])
C1=ip(xs,[ev(N,x)/h for x,h in zip(xs,hs)])
K=ip(xs,[-ev(J(P),x)/h for x,h in zip(xs,hs)])
V=quo(C1,Y-w);A=quo(N,Y-w)
assert V.degree()<=2 and C0.degree()<=2 and K.degree()<=3
lhs=(J(p)*V+A*C0)*V*C+(A-H*V)*(J(P)*V+A*K)
assert lhs==k*C*Y**2*(Y-w)**2*P/30
print("The actual post-return linear polar and centered equation have only chronological collisions.")
