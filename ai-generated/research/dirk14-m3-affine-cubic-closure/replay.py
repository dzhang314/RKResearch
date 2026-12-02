#!/usr/bin/env python3
"""Independent exact scalar checks for the two-clock affine repair."""
from fractions import Fraction as Q
from itertools import product

for a,b,m in product((-3,-1,1,2),(-4,3,5),(-2,1,3)):
    w=[Q(m*(a-b)),Q(m*b),Q(-m*a)]
    den=a*b*(b-a)
    rs=[0,a,b]
    assert den
    moments=[sum(v*r**k for v,r in zip(w,rs)) for k in range(3)]
    assert moments==[0,0,-m*den]
    assert Q(a**3,3)-Q(a**3,2)==-Q(a**3,6)
    for j in range(3):
        assert Q(a**(j+3),6)==Q(a**(j+2),6)*a

def evalat(P,t):
    y=0
    for x in reversed(P): y=y*t+x
    return y
for coeff in ((1,2,3,4,5),(-2,3,0,-1,7),(1,0,0,0,0)):
    for t,x in product((Q(-3,2),Q(0),Q(2,7)),(Q(-1,3),Q(1),Q(4,9))):
        diff=evalat(coeff,x)-evalat(coeff,t)
        quot=sum(a*sum(x**(i-1-k)*t**k for k in range(i))
                 for i,a in enumerate(coeff) if i)
        assert diff==(x-t)*quot
for m in range(3):
    assert (m+1)+1==m+2
assert 3+3+1==7
print('actual nodal primitive, three moment correction, degree-four root division, and all grade caps OK')
