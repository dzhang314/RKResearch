#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import permutations
from sys import argv
assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"

def solve(a,b):
    a=[list(map(Q,row))+[Q(y)] for row,y in zip(a,b)]
    n=len(a)
    for j in range(n):
        i=next(i for i in range(j,n) if a[i][j])
        a[j],a[i]=a[i],a[j]
        den=a[j][j]
        a[j]=[x/den for x in a[j]]
        for i in range(n):
            if i==j: continue
            u=a[i][j]
            a[i]=[x-u*y for x,y in zip(a[i],a[j])]
    return [r[-1] for r in a]

def Ji(y,a,b,shift=0):
    if direct:
        return sum(c*y**(k+1+shift)/(k+1+shift)
                   for k,c in enumerate((Q(0),a*b,-(a+b),Q(1))))
    return y**(4+shift)/(4+shift)-(a+b)*y**(3+shift)/(3+shift)+a*b*y**(2+shift)/(2+shift)

def det3(M):
    a,b,c=M
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])

scout=0
for s,v,z in permutations(map(Q,(-5,-3,-1,1,2,4,7)),3):
    if z in (v/2,2*v): continue
    expected=z**3*(2*v-z)/(v**3*(2*z-v))
    ns=v**3/(6*s*(v-s))
    if direct:
        a,b,d,q=solve([[1,0,0,-ns],[s,v,z,0],[s*s,v*v,z*z,0],
                      [s**3,v**3,z**3,Ji(v,s,v)]],[0,z*z/2,z**3/3,z**4/4])
    else:
        q=expected; a=ns*q
        b=z**3*(v+z-3*s)/(6*v*(v-s)*(2*z-v))
        d=z*(z-v)/(2*(2*z-v))
    assert q==expected and q and a==ns*q
    assert d==z*(z-v)/(2*(2*z-v)) and d
    assert b==z**3*(v+z-3*s)/(6*v*(v-s)*(2*z-v))
    assert a*s+b*v+d*z==z*z/2 and a*s*s+b*v*v+d*z*z==z**3/3
    assert a*s**3+b*v**3+d*z**3-z**4/4==-q*Ji(v,s,v)
    # Intercept tests for a hypothetical repeated v, zero, or repeated z.
    assert -v**3*(z-s)/6-Ji(v,s,v)==v**3*(v-2*z)/12
    assert -z**3*(v-s)/6-Ji(z,s,z)==z**3*(z-2*v)/12
    scout+=1
print("Actual exterior raw16 ratio and raw15 repeat-rejection identities",scout)

tr=0
for v,z in permutations(map(Q,(-5,-3,-1,1,2,4,7)),2):
    if z in (v/2,2*v) or v+z==0:
        continue
    N=v*v+z*z-4*v*z
    if not N: continue
    t=-v*z*(v+z)/N
    if t in (0,v,z): continue
    xs=(v,z,t)
    assert det3([[Ji(x,v,z),x*Ji(x,v,z),Ji(x,v,z,1)] for x in xs])==0
    assert Ji(v,v,z) and Ji(z,v,z)
    assert Ji(z,v,z)/Ji(v,v,z)==z**3*(2*v-z)/(v**3*(2*z-v))
    tr+=1
print("Third exterior homogeneous cubic and exact primitive samples",tr)
