"""Independent rational check of the displayed density-polynomial identities."""
from fractions import Fraction as Q
from math import comb
def add(p,q):
    out=[Q(0)]*max(len(p),len(q))
    for i,a in enumerate(p):out[i]+=a
    for i,a in enumerate(q):out[i]+=a
    return out
def sc(a,p):return [a*x for x in p]
def mul(p,q):
    o=[Q(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):o[i+j]+=a*b
    return o
def T(m,j):
    # j is the exponent t^j, as in T_{j+1}.
    o=[]
    for k in range(j+1):
        a=Q((-1)**k*comb(j,k),m+k+1)
        o=add(o,[a*(-1)**i*comb(k+1,i)for i in range(k+2)])
    return o
for j in (0,1):
    f=T(1,j)
    D=add(T(1,j+1),sc(-1,[Q(0)]+f))
    for k,a in enumerate(f):D=add(D,sc(-a,T(1,k)))
    assert not any(D)
    L=sc(Q(1,2),add(T(1,j),sc(-1,T(1,j+1))))
    R=mul([Q(1,2),Q(-1,2)],T(2,j))
    assert not any(add(L,sc(-1,R)))
print('Exact rational true Beta adjoint polynomial identities hold.')
