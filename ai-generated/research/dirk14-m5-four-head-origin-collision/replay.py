#!/usr/bin/env python3
from fractions import Fraction as F

P = [-F(4,35), F(6,7), -F(12,7), F(1)]
for j in range(3):
    assert sum(c/F(i+j+2) for i,c in enumerate(P)) == 0

def plus(f,g):
    return [(f[i] if i<len(f) else 0)+(g[i] if i<len(g) else 0)
            for i in range(max(len(f),len(g)))]
def times(f,g):
    r=[F(0)]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):r[i+j]+=a*b
    return r
def scale(f,s):return [s*a for a in f]

u=[F(12,7),F(-1)]
v=plus([F(6,7)],times([0,-1],u))
third=plus(times([0,1],plus(times(u,u),scale(v,-6))),times(u,v))
remainder=plus(third,scale(P,6))
assert remainder==[F(192,245),-F(6,7),0,0]
c=-remainder[0]/remainder[1]
assert c==F(32,35) and sum(x*c**i for i,x in enumerate(P))==F(4,6125)
print("three exact x-Jacobi moments; third-law remainder 192/245−6c/7; P(32/35)=4/6125")
