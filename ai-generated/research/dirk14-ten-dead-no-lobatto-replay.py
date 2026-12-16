#!/usr/bin/env python3
from math import prod
p=1237
assert all(p%d for d in range(2,36))
D=[1,-27,225,-825,1485,-1287,429]
L=[-1,56,-756,4200,-11550,16632,-12012,3432]
assert [j*L[j] for j in range(1,8)]==[56*d for d in D]
assert sum(L)==1
P=[210,-672,819,-460,100]
def ev(q,x):
    a=0
    for z in q[::-1]: a=(a*x+z)%p
    return a
roots=[184,435,507,731,803,1054]
assert len(set(roots))==6 and D[-1]%p and all(ev(D,r)==0 for r in roots)
assert all(ev(L,r)!=0 for r in roots)
def hom(s,u):
    return sum(c*s**(4-k)*u**k for k,c in enumerate(P))
def E(a,b):
    return (a**6*(5*b-2*a)*(7*b-6*a)*ev(L,b)
              + b**4*hom(a,b)*ev(L,a))%p
values=[E(a,b) for a in roots for b in roots if a!=b]
assert len(values)==30 and all(values) and prod(values)%p==1053
print("30 distinct Lobatto pairs: all residues nonzero; product 1053 mod 1237")
