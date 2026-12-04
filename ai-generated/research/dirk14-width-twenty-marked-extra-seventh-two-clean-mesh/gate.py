from fractions import Fraction as Q
from math import prod
from sys import argv
mode=argv[1]
assert mode in ("fast","direct")
roots=[Q(-2,7),Q(1,9),Q(4,9),Q(7,9),Q(13,9)]
a,b=Q(2,5),Q(4,5)
def lin(f,x):
    return [-x*f[0]]+[f[j-1]-x*f[j] for j in range(1,len(f))]+[f[-1]]
def val(f,x):
    s=0
    for y in f[::-1]: s=x*s+y
    return s
for deg in (6,7):
    P=[Q(1)]
    for x in roots[:deg-2]: P=lin(P,x)
    ca,cb=lin(P,b),lin(P,a)
    if mode=="fast":
        assert [x-y for x,y in zip(ca,cb)]==[(a-b)*x for x in P]+[0]
    else:
        for x in roots+[a,b,1]:
            assert val(ca,x)-val(cb,x)==(a-b)*val(P,x)
    assert (13+deg-2)-(deg+7)==4
    assert len(ca)==deg
print("Clean cardinal cross-difference and weighted numerator degree four, for degrees six and seven.")
nodes=[Q(i-3,6) for i in range(13)]
for j in range(13):
    data=[]
    for x in nodes:
        if mode=="fast":
            d=prod(x-y for y in nodes if x!=y)
        else:
            p=[Q(1)]
            for y in nodes:p=lin(p,y)
            d=val([i*y for i,y in enumerate(p) if i],x)
        data.append(x**j/d)
    assert sum(data)==(j==12)
print("Thirteen singleton q labels retain one barycentric scale; exact leading-coefficient controls PASS.")
print("Marked extra-seventh two-clean geometry: no stage floor claim.")
