"""Independent outward evaluation of the exported exact algebraic tableau."""
import gzip,json,sys
from fractions import Fraction as F
from alg import (here,mesh,sig,rb,tb,AD,I,arb,ctx,psi,Q,size,multi)
sys.set_int_max_str_digits(0)
ctx.prec=1450
P=[2800,-9600,12650,-8490,3115,-600,48]
def ev(p,x):
    v=x*0
    for a in reversed(p):v=v*x+a
    return v
l,r=map(F,tb);fl=ev(P,l);fr=ev(P,r)
assert fl*fr<0
for _ in range(399):
    m=(l+r)/2; fm=ev(P,m)
    if fl*fm<0:r=m
    else:l=m;fl=fm
def box(l,r):return arb(I((l+r)/2),I((r-l)/2))
t=box(l,r)
def kk(x):return ev(list(map(I,x)),t)
sg=kk(sig.pack())
l,r=map(F,rb)
assert mesh(I(l),sg)[0]<0<mesh(I(r),sg)[0]
assert mesh(AD(box(l,r),1),sg)[0].d>0
for _ in range(300):
    m=(l+r)/2; s=mesh(I(m),sg)[0]
    if s<0:l=m
    elif s>0:r=m
    else:break
assert r-l<F("1e-110")
rad0=box(l,r)
raw=json.loads(gzip.decompress((here/"literal.json.gz").read_bytes()))
assert raw["radius"]==[a.pack()for a in Q]
def coeff(x):return ev(list(map(kk,x)),rad0)
A=[[coeff(v)for v in row]for row in raw["A"]]
b=[coeff(v)for v in raw["b"]]
q=[coeff(v)for v in raw["q"]]
assert len(A)==len(b)==19 and [len(row)for row in A]==list(range(19))
_,X,lam,q0,ls=mesh(rad0,sg); Z=arb(0)
C=[sum(a,Z)for a in A]
assert all((u-v).contains(0)for u,v in zip(C[9:],X,strict=True))
assert all((u-v).contains(0)for u,v in zip(b[9:],lam,strict=True))
assert all((u-v).contains(0)for u,v in zip(q,q0,strict=True))
assert all(abs(w)>I("1/125")for w in b[9:])
assert abs(A[18][17])>6
for i,row in enumerate(A):
    for prev in A[:i]:
        assert any(not (v-(prev[j]if j<len(prev)else 0)).contains(0)for j,v in enumerate(row))
print("Refined two exact real brackets, original masses and clocks, 19 distinct strict exported rows")
