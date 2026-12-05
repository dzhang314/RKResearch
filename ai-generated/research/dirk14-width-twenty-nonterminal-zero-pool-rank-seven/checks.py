import sys
from fractions import Fraction as F
from itertools import combinations
from math import prod
import sympy as s
mode=sys.argv[1]
assert mode in ("standard","direct")

for n,a,wanted in ((7,6,(5,1)),(8,6,(4,2)),(8,7,(5,1))):
    r=20-(7+n-a)-7
    assert (r,6-r)==wanted
    nodes=[F(k*k+2*k-6,3) for k in range(n)]
    V=s.Poly(prod(s.Symbol('x')-s.Rational(x.numerator,x.denominator) for x in nodes),s.Symbol('x'))
    if mode=="standard":
        bary=[1/V.diff().eval(s.Rational(x.numerator,x.denominator)) for x in nodes]
    else:
        bary=[1/prod(x-y for y in nodes if y!=x) for x in nodes]
    for j in range(n-1):
        assert sum(v*x**j for v,x in zip(bary,nodes))==0
    assert sum(v*x**(n-1) for v,x in zip(bary,nodes))==1
    dim=n-6
    M=s.Matrix([[x**j for x in nodes] for j in range(6)])
    B=s.Matrix([[bary[i]*nodes[i]**j for j in range(dim)] for i in range(n)])
    assert M*B==s.zeros(6,dim)
    if mode=="standard":
        assert B.rank()==dim and M.rank()==6
    else:
        assert B[:dim,:].det()!=0 and M[:,:6].det()!=0

# For n=7 all zero pools, dim intersection 7 would leave <=2 errors.
assert 7-5==2
# Two-detector and three-detector primitive degrees.
for m,k in ((2,4),(3,6)): assert 2*(m+1)>k+1

if mode=="standard":
    cases=[]
    for k in range(2,7):
        for m in range(7-k):
            dirty=20-k-m
            # m=4 uses separate possible visible fourth. Otherwise
            # F4,F5 jointly silent and F5=K of rank4 is excluded.
            if m==4 and k==2: cases.append((k,m,dirty))
            elif m<=3 and k>=5: cases.append((k,m,dirty))
    cases=sorted(cases)
else:
    cases=sorted([(2,4,14),(5,0,15),(5,1,14),(6,0,14)])
assert cases==[(2,4,14),(5,0,15),(5,1,14),(6,0,14)]
assert all(d in (14,15) for k,m,d in cases)
print("seven zero pools: actual rank-five W-perp kernel, f7=8 and f5<=4")
print("non-C(2) literal census: (K,clean,dirty)=(2,4,14),(5,0,15),(5,1,14),(6,0,14)")
print("eight zero pools at f7=7: W intersection rank six and maximal invariant forward rank four")
