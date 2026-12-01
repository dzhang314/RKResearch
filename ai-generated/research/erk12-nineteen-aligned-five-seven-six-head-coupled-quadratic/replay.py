from itertools import combinations
from math import prod

p = 479
D = (-1,20,-120,300,-330,132)
roots=(64,163,240,317,416)


def mul(a,b):
    return tuple(sum(a[i]*b[j-i] for i in range(len(a)) if 0<=j-i<len(b))
                 for j in range(len(a)+len(b)-1))


def hull(xs):
    a=(1,)
    for x in xs:
        a=mul(a,(-x,1))
    return a


def I(a,x,j):
    assert all(60%(k+j+1)==0 for k in range(len(a)))
    return sum(c*pow(x,k+j+1,p)*(60//(k+j+1)) for k,c in enumerate(a))%p


assert all(p%i for i in range(2,22))
assert [d%p for d in D]==[(132*d)%p for d in hull(roots)]
assert len(set(roots))==5 and 0 not in roots and 1 not in roots

gates=[]
for a in roots:
    factors=[r for r in (0,)+roots if r!=a]
    for x in roots+(1,):
        for k in range(3):
            for rs in combinations(factors,k):
                P=hull(rs)
                A=mul(P,(-a,1))
                b0,b1=I(A,x,1),I(A,x,2)
                assert all(12%(j+2)==0 for j in range(k+1))
                gates.append(sum((12//(j+2))*c*pow(b1,j,p)*pow(b0,k-j,p)
                                 for j,c in enumerate(P))%p)
assert len(gates)==480 and prod(gates)%p==326
print("EXACT: 480 homogeneous factor/clock gates, nonzero product 326 modulo 479")
