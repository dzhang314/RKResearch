#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import permutations,product
from sys import argv
assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
count=0
for s,t in permutations(map(Q,(-4,-1,1,2,4)),2):
    m1=t*t/2
    m2=t**3/3
    if direct:
        a=(t*t*m1-t*m2)/(s*t*(t-s))
    else:
        a=(m2-t*m1)/(s*(s-t))
    expected=t**3/(6*s*(t-s))
    assert a==expected and a
    h=s**3/6
    u=h*a
    assert u==s*s*t**3/(36*(t-s))
    x=2*t
    T=2*x/3
    diag=x/6
    assert all(T*t**j+diag*x**j==x**(j+1)/(j+1) for j in (1,2,3))
    B4=T*t**4+diag*x**4-x**5/5
    assert B4==x**5/120 and B4/(u*T)==x**4/(80*u)
    count+=1
seen=0
for a,b in permutations(map(Q,(-3,-1,1,3)),2):
    e=(b,-a)
    assert e[0]*a+e[1]*b==0
    direct_val=e[0]*a*a+e[1]*b*b
    factored=e[0]*a*(a-b)
    assert direct_val==factored and direct_val
    seen+=1
print("Actual h-silent first-mask / first-head scalar identities",count,seen)
