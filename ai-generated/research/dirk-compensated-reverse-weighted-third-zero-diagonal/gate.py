#!/usr/bin/env python3
from itertools import product
from fractions import Fraction as Q
from sys import argv
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
def I(p):return [Q(0)]+[Q(c,j+1) for j,c in enumerate(p)]
def ev(p,x):return sum(c*x**j for j,c in enumerate(p))
def mul_x(p):return [0,*p]
for a,b,z in product(range(-3,4),repeat=3):
    P=[0,a*b,-a-b,1]
    if direct:
        u=ev(I(P),z); v=ev(I(mul_x(P)),z)
        assert (u,v)==(Q(z*z,12)*(3*z*z-4*(a+b)*z+6*a*b),
                      Q(z**3,60)*(12*z*z-15*(a+b)*z+20*a*b))
        assert ev(mul_x(I(P)),z)-v==ev(I(I(P)),z)
    else:
        assert I(P)==[0,0,Q(a*b,2),-Q(a+b,3),Q(1,4)]
        assert I(mul_x(P))==[0,0,0,Q(a*b,3),-Q(a+b,4),Q(1,5)]
        c=[x-y for x,y in zip(mul_x(I(P)),I(mul_x(P)))]
        assert c==I(I(P))
    L=3*z*z-4*(a+b)*z+6*a*b
    M=12*z*z-15*(a+b)*z+20*a*b
    assert M-4*L==(a+b)*z-4*a*b
    assert L+4*((a+b)*z-4*a*b)==3*z*z-10*a*b
print("Exact weighted third-debut commutator and neutral primitive identities verified.")
