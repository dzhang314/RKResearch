"""Outward 22-dimensional real existence, using an exact rational preconditioner."""
from model import *
from flint import arb,arb_mat,fmpq,fmpq_mat,ctx
from fractions import Fraction as Fr
from functools import lru_cache
import json
sys.set_int_max_str_digits(0)
from kernel import tb
N=22
ctx.prec=1030
def Q(x):
    if isinstance(x,arb):return x
    v=Fr(x)
    return arb(fmpq(v.numerator,v.denominator))
z=arb(0);o=arb(1)
def pol(p,x):
    v=x*0
    for k in reversed(p):v=v*x+k
    return v
P=[2800,-9600,12650,-8490,3115,-600,48]
lo,hi=map(Fr,tb);f0=pol(P,lo)
assert f0*pol(P,hi)<0
th0=arb(Q((lo+hi)/2),Q((hi-lo)/2))
assert not pol([j*c for j,c in enumerate(P)if j],th0).contains(0)
for _ in range(770):
    m=(lo+hi)/2
    fm=pol(P,m)
    assert fm
    if fm*f0<0:hi=m
    else:lo=m;f0=fm
th=arb(Q((lo+hi)/2),Q((hi-lo)/2))
assert th.rad()<Q("1e-255")
@lru_cache(None)
def to_arb(v):return pol([Q(x)for x in v],th)
def KA(x):return to_arb(tuple(x.pack()))
assert abs(KA(det))>Q("0.000014")
Z21=(z,)*N
Id=tuple(tuple(o if i==j else z for j in range(N))for i in range(N))
class AD:
    __slots__=("v","d")
    def __init__(self,v,d=Z21):
        self.v=v;self.d=d
    def __add__(x,y):
        return AD(x.v+y.v,tuple(u+v for u,v in zip(x.d,y.d,strict=True)))
    def __neg__(x):return AD(-x.v,tuple(-u for u in x.d))
    def __sub__(x,y):return x+-y
    def __mul__(x,y):
        if y.d is Z21:return AD(x.v*y.v,tuple(u*y.v for u in x.d))
        if x.d is Z21:return AD(x.v*y.v,tuple(x.v*u for u in y.d))
        return AD(x.v*y.v,tuple(u*y.v+x.v*v for u,v in zip(x.d,y.d,strict=True)))
    def __truediv__(x,y):
        assert y.d is Z21 and not y.v.contains(0)
        return AD(x.v/y.v,tuple(u/y.v for u in x.d))
def unpack(v,mv,constants,wrap):
    lookup=dict(zip(mv,v,strict=True))
    return [lookup[i]if i in lookup else wrap(p) for i,p in enumerate(constants)]
def run(v,mv,constants):
    u=unpack([AD(x,e)for x,e in zip(v,Id,strict=True)],mv,constants,lambda a:AD(Q(a)))
    return core(u,lambda x:AD(KA(x)))
def contract(verbose=True):
    doc=json.loads((here/"root.json").read_text())
    mv=doc["moving"]; allvals=doc["value"]
    assert mv==sorted(set(mv)) and len(mv)==N and len(allvals)==23
    cen=[Q(allvals[i])for i in mv]
    rad=Q("1e-62")
    box=[arb(x,rad)for x in cen]
    Fc=run(cen,mv,allvals)[0]
    Fb=run(box,mv,allvals)[0]
    inv=fmpq_mat([[q.mid().fmpq()for q in row.d]for row in Fc]).inv()
    def apply(i,v):return sum((arb(inv[i,j])*x for j,x in enumerate(v)),z)
    delta=[abs(apply(i,[a.v for a in Fc])) for i in range(N)]
    cap=[sum((abs(Id[i][j]-apply(i,[a.d[j]for a in Fb]))for j in range(N)),z)for i in range(N)]
    assert all(a.v.contains(0)for a in Fb)
    assert max(delta)<Q("1e-100") and max(cap)<Q("1e-48")
    assert all(a+rad*b<rad for a,b in zip(delta,cap,strict=True))
    if verbose:
        print("Guarded real 22-dimensional contraction; exact rational preconditioner; radius 1e-62")
        print("Centre correction < 1e-100 and uniform derivative infinity norm < 1e-48")
    _,B,nu=core(unpack(box,mv,allvals,Q),KA)
    return B,nu
if __name__=="__main__":contract()
