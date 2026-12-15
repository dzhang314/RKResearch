"""An exact scalar-precision reverse fixture, not an order-ten tableau."""
from math import isqrt
from pathlib import Path
from runpy import run_path

assert __debug__
base=Path(__file__).resolve().parent
head=run_path(str(base/"sdirk16-triple-port.py"))
head["triple"].setup()
from witness import Ball, dot, hull, integ, peval, prod, replay_root

_,v,w,z,G,_,_=replay_root(head["packet"]/"root.json")
ports=[1-G*x for x in (v,w,z)]
P=hull(ports)
m=[integ(P,j)/G**j for j in range(7)]
moment=lambda f:dot(f,m)
zero,one=Ball.fromval(0),Ball.fromval(1)
r=isqrt(2*Ball.unit**2)
assert r*r<2*Ball.unit**2<(r+1)**2
a,b=2-Ball(r,r+1),2+Ball(r,r+1)
old=[one,a,b]
B5=hull(old+[zero,2*one])
T=moment([zero]+B5)/moment(B5)
head["inside"](T,55002,55003,4)
live=old+[zero,2*one,T]
Y=ports+[G*x for x in live]
assert all(not (x-y).contains0() for i,x in enumerate(Y) for y in Y[:i])
weights=[integ(hull([w for j,w in enumerate(Y) if i!=j]))/
         prod([x-w for j,w in enumerate(Y) if i!=j]) for i,x in enumerate(Y)]
assert all(not w.contains0() for w in weights)

Q=hull([a,b])
J=lambda f:[zero]+[c/(j+1) for j,c in enumerate(f)]
mu=lambda f,x:peval(J(f),x)-peval(f,x)
shapes=[[zero],[-b/(a-b),one/(a-b)],[-a/(b-a),one/(b-a)]]
delta=[2*(1-peval(shapes[0],one)),-2*peval(shapes[1],one),-2*peval(shapes[2],one)]
L=[[one,zero,zero],[a-1,one,zero],[b-1,zero,one]]
for i,x in enumerate(live):
    nu=one/2 if i<3 else one
    U=-3*mu(Q,x)/8
    Trow=[mu(f,x)+U*d for f,d in zip(shapes,delta)]
    if i<3:
        Trow=[t+(one-nu)*((one if i==j else zero)-v) for j,(t,v) in enumerate(zip(Trow,L[i]))]
    L.append([t/nu for t in Trow]+[zero]*i+[one])
def Lmul(f):
    return [dot(row,f) for row in L]
def M(f):
    return [(f[i]+f[i+3])/2 if i<3 else f[i+3] for i in range(6)]

clocks=old+live
x=Lmul([one]*9)
assert all((c-y).contains0() for c,y in zip(clocks,x))
g=[u-c*c/2 for u,c in zip(Lmul(x),x)]
h=Lmul(g)
d=[u-c**3/3 for u,c in zip(Lmul([c*c for c in x]),x)]
assert all(v.contains0() for v in M(g))
assert all((3*u-2*(v+w)).contains0() for u,v,w in zip(d,h,g))
assert any(not v.contains0() for v in M(h))

f=[peval(Q,c)-2*peval(Q,one)*v for c,v in zip(x,g)]
assert all(c.contains0() for c in f[:3])
q=[w*peval(P,y) for w,y in zip(weights[3:],Y[3:])]
defect=dot(q,M(Lmul(f)))-moment(J(Q))
assert (defect-(moment(Q)-moment(J(Q)))).contains0()
head["inside"](defect,1469,1470,4)
print("Scalar-precision dependent-mean fixture, failed cyclic primitive in (0.1469,0.1470).")
