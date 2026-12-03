#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product
import sys
direct=sys.argv[1]=="direct"
n=0
for s,f in product([Q(-5,13),Q(-7,17),Q(11,13),Q(9,7)],[Q(-3,8),Q(4,7),Q(2),Q(9,5)]):
    z=s*f
    for c,h in [(Q(0),Q(0)),(s,s**3/6),(z,Q(0))]:
        u=c*c/2
        v=c**3/3+h
        if direct:
            b=(v-s*u)/(z*z-s*z)
            a=(u-z*b)/s
        else:
            det=s*z*z-z*s*s
            a=(u*z*z-z*v)/det;b=(s*v-u*s*s)/det
        assert a*s+b*z==u and a*s*s+b*z*z==v
        if c==0: assert a==b==0
        if c==s: assert a==s/2 and b==0
        if f==2 and c==s:
            assert (s+z)*h+s**3*(s-2*z)/12==3*s*h/2
        n+=1
assert n==48
print("48 exact causal aggregate controls, including both signed 2sigma fibres and the literal sigma repeat.")
