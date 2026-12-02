#!/usr/bin/env python3
"""The exact cardinal integral and triangularity of an adjacent zero-coupling swap."""
from fractions import Fraction as Q
from itertools import product
from sys import argv
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
if not direct:
    from flint import fmpq_mpoly_ctx
    C=fmpq_mpoly_ctx.get(("a","b","z","y"))
    a,b,z,y=C.gens()
    f=y*(y-a)*(y-b)*(y-z)
    # Coalesce the coincident resulting powers, not overwrite.
    ans=C.constant(0)
    for (i,j,k,n),v in f.to_dict().items():
        ans+=a**i*b**j*z**(k+n+1)*(v/(n+1))
    assert ans*60==z**3*(-3*z**2+5*(a+b)*z-10*a*b)
else:
    # Choose either the variable or the knot from each factor.
    d={}
    for i,j,k in product((0,1),repeat=3):
        n=4-i-j-k
        m=(i,j,k+n+1)
        d[m]=d.get(m,0)+(-1)**(i+j+k)*Q(60,n+1)
    assert {m:v for m,v in d.items() if v}=={
           (0,0,5):-3,(1,0,4):5,(0,1,4):5,(1,1,3):-10}
for i in range(18):
    swap=lambda k:2*i+1-k if k in (i,i+1) else k
    if direct:
        a=list(range(19))
        a[i],a[i+1]=a[i+1],a[i]
        assert [(j,k) for j in range(19) for k in range(j+1,19)
                if a[j]>a[k]]==[(i,i+1)]
    else:
        assert [(j,k) for j,k in product(range(19),repeat=2)
                if j<k and swap(j)>swap(k)]==[(i,i+1)]
print("Cardinal integral exact; all 18 adjacent swaps reverse only their own strict pair.")

