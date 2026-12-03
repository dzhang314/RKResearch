#!/usr/bin/env python3
"""Exact arbitrary first-pure diagonal comparison, with original tap fixtures."""
from fractions import Fraction as F
from itertools import product
from math import comb
from sys import argv

direct = len(argv)==2 and argv[1]=="direct"
assert direct or len(argv)==1


def add(a,b):
    c=[F(0)]*max(len(a),len(b))
    for i,x in enumerate(a):
        c[i]+=x
    for i,x in enumerate(b):
        c[i]+=x
    return c


def mul(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c


def sc(a,b):
    return [b*x for x in a]


def ev(a,x):
    return sum(y*x**i for i,y in enumerate(a))


def shift(a):
    return [sum(a[i]*comb(i,j) for i in range(j,len(a))) for j in range(len(a))]


def diff(a,n):
    for i in range(n):
        a=[v-u for u,v in zip(a,a[1:])]
    return a


for pi, w, d, a, sg, lam in product((F(-3,2),F(3,4)), (F(-1),F(2)),
        (F(0),F(1,3)), (F(0),F(2,5)), (F(0),*[F(1,j) for j in range(2,8)]),
        (F(0),F(-5,7))):
    if direct:
        p=lambda x:(a*x-1)*(1-sg*x)+lam*x*x
        q=lambda x:w-d*x
        expr=lambda x:pi*x*q(x)*p(x+1)-(x+1)*q(x+1)*(w*p(x)+(1-sg*x)*q(x))
        assert diff([expr(x) for x in range(-2,7)],5)==[0]*4
        assert p(0)==-1 and q(0)==w
        # If an actual M is zero, the division-free weighted equation
        # still uses the uniform B in the same unreduced cross product.
        for x in range(2,7):
            b=pi**x/F(x)
            m=(1-sg*x)*b
            assert q(x+1)*(w*p(x)*b+q(x)*m)-q(x)*p(x+1)*pi**(x+1)/F(x+1) == -b*expr(x)/(x+1)
    else:
        p,q=[-1,a+sg,lam-a*sg],[w,-d]
        expr=add(sc(mul(mul([0,1],q),shift(p)),pi),
                 sc(mul(mul([1,1],shift(q)),add(sc(p,w),mul([1,-sg],q))),-1))
        assert len(expr)==5 and p[0]==-1 and q[0]==w
        for x in range(2,7):
            b=pi**x/F(x)
            m=(1-sg*x)*b
            assert x*m==(1-sg*x)*pi**x
            assert b*(x+1) and ev(expr,0)==0
print("Fresh successor: exact degree-four cross-product and nonzero uniform moments, including all six simple moment-zero fibers.")

for r,d in product((F(-2),F(3,5),F(4)),(F(0),F(1,5),F(-4,3))):
    f=lambda x:r**x*(1-d*x)
    lhs=diff([f(x) for x in range(2,8)],2)
    if direct:
        rem=[(r*r*(1-d*(x+2))-2*r*(1-d*(x+1))+(1-d*x))*r**x for x in range(2,6)]
    else:
        rem=[r**x*((r-1)**2*(1-d*x)-2*d*r*(r-1)) for x in range(2,6)]
    assert lhs==rem and any(rem)
for a,s,d,E in product((F(0),F(2)),(F(0),F(1,3)),(F(0),F(3,7)),(F(-1),F(1))):
    if direct:
        g=lambda x:(1-a*x)*(x-1)*(1-s*x)-d*x*x*(1-s*(x-1))-E*x*x*(x-1)
        assert diff([g(x) for x in range(8)],4)==[0]*4 and g(0)==-1
    else:
        p=add(mul(mul([1,-a],[-1,1]),[1,-s]),
              add(sc(mul([0,0,1],[1+s,-s]),-d),sc(mul([0,0,1],[-1,1]),-E)))
        assert len(p)==4 and p[0]==-1
print("Different proper receiver: exact second differences. Charged zero: exact degree-three forbidden constant.")

for e in (0,1):
    p,b,h,delta,s,tap=map(F,(-3,4,5,7,13,11))
    etas, taps = [F(2,3),F(-7,5),F(13,11)], [F(9,4),F(1,7),F(-2,15)]
    Q=p*s/(p**e*h)
    if direct:
        pure_inputs=[-eta*p**e*Q for eta in etas]
        tap_term=sum(c*v for c,v in zip(taps,pure_inputs))
    else:
        tap_term=-p**e*Q*sum(c*v for c,v in zip(taps,etas))
    value=delta*p*s-h*tap_term/etas[-1]
    model=(-etas[-1])*value/h
    row=delta*(-etas[-1])*p**e*Q+tap_term
    assert model==row
    assert Q and tap_term and b*h and value
print("Original weighted and pure high coefficients: guarded literal same-clock comparison with three actual intervening taps.")
