#!/usr/bin/env python3
"""Exact rational sign guards and fixed Gaussian specialization."""
from fractions import Fraction as Q
from functools import reduce
from itertools import combinations
from math import comb
import sys

INTERVALS = (
    (-4, 1, (4,6,3), (69426261205175,220610775383920,425744629058783,647000204726363,841591603970094,968100906806004,1627525618849657), 1, "right-outside"),
    (-7, 2, (4,6,3), (69025354990281,219417161934677,423721274642368,644614868267128,839780722333392,967578924397338,1502528360101478), -1, "right-outside"),
    (2, 1, (4,6,3), (-146835312264080,89107392089373,260865011529038,473254286338459,686770209079624,863683761562466,973154651665116), 1, "left-outside"),
    (4, 1, (4,6,3), (-622285339190192,78978478998593,244465264950928,457968529794134,676455002280151,858900040503739,972184689329309), -1, "left-outside"),
    (-1, 2, (5,7,1), (61348291870276,195351395603973,378530788390096,579590097296056,764741995175890,904658784345288,982445313985085), 1, "interior"),
    (-2, 5, (5,7,1), (60580881558647,192967667393667,374133610940644,573470124256005,758116801664631,899725243662734,981005670523668), -1, "interior"),
)

def leg(n):
    return [(-1)**(n+j)*comb(n,j)*comb(n+j,j) for j in range(n+1)]

def jac(n):
    a,b=leg(n+1),leg(n)+[0]
    assert a[0]+b[0]==0
    return [Q(x+y,2) for x,y in zip(a[1:],b[1:])]

def val(f,r):
    return reduce(lambda u,c:u*r+c,reversed(f),0)

J6,J7=jac(6),jac(7)

def hull(t):
    return [a+t*b for a,b in zip(J7,J6+[0])]

def scaled_primitive(W,r,tau,ops,direct):
    """The integral divided by r of the divided-difference full hull."""
    add,mul,sc,power,point=ops
    if not direct:
        y=point(0)
        for n,c in enumerate(W,1):
            for j in range(n):
                y=add(y,sc(c/(n-j),mul(power(r,n-1-j),power(tau,j))))
        return y
    # Synthetic division of xW(x)-tau W(tau), then termwise primitive.
    q=point(0)
    coeffs=[]
    for c in reversed(W):
        q=add(point(c),mul(tau,q))
        coeffs.append(q)
    y=point(0)
    for j,q in zip(range(len(W),0,-1),coeffs):
        y=add(mul(r,y),sc(Q(1,j),q))
    return y

def box(x):return (x,x)
def plus(a,b):return (a[0]+b[0],a[1]+b[1])
def times(a,b):
    es=[x*y for x in a for y in b]
    return (min(es),max(es))
def sc(c,x):return times(box(c),x)
def power(a,n):return reduce(times,[a]*n,box(1))
def val_i(W,r):
    return reduce(lambda u,a:plus(times(u,r),box(a)),reversed(W),box(0))
iv=(plus,times,sc,power,box)

def interval_tests(direct):
    unit=10**15
    print("Exact sign brackets on the actual normalized one-parameter hull:")
    for n,d,inds,ints,sign,regime in INTERVALS:
        t=Q(n,d)
        W=hull(t)
        assert len(W)==8 and W[-1]
        boxes=[(Q(i,unit),Q(i+1,unit)) for i in ints]
        assert all(boxes[i][1]<boxes[i+1][0] for i in range(6))
        assert all(val(W,a)*val(W,b)<0 for a,b in boxes)
        assert all(a*b>0 for a,b in boxes)
        assert t not in (Q(7,8),Q(8,7))
        b0=(8*t-7)/(56*(7*t-8))
        assert b0>0
        if regime=="left-outside":
            assert t>Q(8,7) and boxes[0][1]<0 and 0<boxes[1][0]<boxes[-1][1]<1
        elif regime=="right-outside":
            assert t< -1 and 0<boxes[0][0]<boxes[5][1]<1<boxes[-1][0]
        else:
            assert -1<t<Q(8,7) and 0<boxes[0][0]<boxes[-1][1]<1
        r,s,tau=[boxes[i-1] for i in inds]
        J_r,J_s=val_i(J6,r),val_i(J6,s)
        assert J_r[0]*J_r[1]>0 and J_s[0]*J_s[1]>0
        delta=plus(times(scaled_primitive(W,r,tau,iv,direct),J_s),
                   sc(-1,times(scaled_primitive(W,s,tau,iv,direct),J_r)))
        assert min(sign*d for d in delta)>0
        print(f"theta={t}, role={inds}: {'positive' if sign>0 else 'negative'} ({regime}).")

def gaussian_test(direct):
    p=643
    rmod=lambda c:(c.numerator*pow(c.denominator,-1,p))%p if isinstance(c,Q) else c%p
    plus=lambda a,b:(a+b)%p
    times=lambda a,b:(a*b)%p
    sc=lambda c,a:rmod(c)*a%p
    power=lambda a,n:pow(a,n,p)
    ops=(plus,times,sc,power,rmod)
    W=hull(Q(7,8))
    assert W==[Q(15,8)*a for a in leg(7)]
    nodes=[r for r in range(p) if rmod(val(W,r))==0]
    assert len(nodes)==7 and 0 not in nodes and all(rmod(val(J6,r)) for r in nodes)
    prod=1
    count=0
    for r,s in combinations(nodes,2):
        for tau in nodes:
            if tau in (r,s):continue
            u=scaled_primitive(W,r,tau,ops,direct)
            v=scaled_primitive(W,s,tau,ops,direct)
            delta=(u*rmod(val(J6,s))-v*rmod(val(J6,r)))%p
            assert delta
            prod=prod*delta*pow(r-s,-1,p)%p
            count+=1
    assert count==105 and prod!=0
    print(f"Gaussian specialization at 643: 105 nonzero factors; symmetric product {prod}.")

if __name__=="__main__":
    assert sys.argv[1:] in ([],["direct"])
    direct=bool(sys.argv[1:])
    assert (J6[0],J7[0],val(J6,1),val(J7,1))==(7,-8,1,1)
    assert sum(a/(k+1) for k,a in enumerate(J6))==Q(1,7)
    assert sum(a/(k+1) for k,a in enumerate(J7))==Q(-1,8)
    for J,n in ((J6,6),(J7,7)):
        assert all(sum(a/(i+k+2) for i,a in enumerate(J))==0 for k in range(n))
    assert len(list(combinations(range(6),2)))*4==60
    assert len(list(combinations(range(6),2)))==15
    assert 6*5==30 and 0*60-15+6*30==165
    interval_tests(direct)
    gaussian_test(direct)
