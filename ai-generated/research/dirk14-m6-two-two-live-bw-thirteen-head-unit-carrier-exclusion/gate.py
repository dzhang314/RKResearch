from fractions import Fraction as Q
from itertools import product
from sys import argv
mode=argv[1]
assert mode in ("fast","direct")
clock=(Q(1),Q(2),Q(1),Q(-3),Q(1))
u=(Q(2),Q(0),Q(1),Q(0),Q(-3))
for pivot,a,b in product((0,1,2,3,4),(Q(-1),Q(0),Q(2)),(Q(-3),Q(1),Q(7))):
    d=tuple(Q(i==pivot) if clock[i]!=clock[pivot] else Q(i+1) for i in range(len(clock)))
    assert d[pivot]
    if mode=="fast":
        v=tuple(u[i]-u[pivot]*d[i]/d[pivot] for i in range(len(u)) if i!=pivot)
    else:
        v=tuple(sum(u[j]*(Q(j==i)-Q(j==pivot)*d[i]/d[pivot]) for j in range(len(u))) for i in range(len(u)) if i!=pivot)
    c=tuple(clock[i] for i in range(len(u)) if i!=pivot)
    assert all((1-x)*w==0 for x,w in zip(c,v,strict=True))
    v=list(v)
    for i in range(len(v)):
        for j in range(i):
            if c[i]==c[j]:v[i]+=v[j]*(a if (i+j)%2 else b)
    assert all((1-x)*w==0 for x,w in zip(c,v,strict=True))
print("45 rational endpoint controls: original numeric-one support remains oriented zero under every tested projection and shear.")
