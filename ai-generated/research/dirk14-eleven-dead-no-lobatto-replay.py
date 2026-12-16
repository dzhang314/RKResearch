#!/usr/bin/env python3
# Exact rational polynomial simplification and finite-free certificate.
from fractions import Fraction as F
from math import prod

def conv(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c
def add(a,b):
    return [x+y for x,y in zip(a+[0]*max(0,len(b)-len(a)),
                                b+[0]*max(0,len(a)-len(b)))]
def scale(a,m): return [x*m for x in a]
def ev(a,x):
    ans=0
    for v in a[::-1]: ans=ans*x+v
    return ans

D=[1,-27,225,-825,1485,-1287,429]  # normalized Jacobi sextic
Pc=[210,-672,819,-460,100]        # quartic P
G1=conv([-2,5],[-6,7])            # ratio denominator
assert add(conv([-60,225,-264,100],G1),
           scale(conv(conv([1,-2,1],[8,-35,30]),[-3,4]),-30))==[0]+scale(Pc,-1)

p=1237
assert all(p%d for d in range(2,36))
assert all(d%p for d in [*range(1,9),20,21,35,210,600,D[-1]])
roots=[184,435,507,731,803,1054]
assert len(set(roots))==6 and all(ev(D,r)%p==0 for r in roots)
Dprime=[i*D[i] for i in range(1,len(D))]
assert all(ev(Dprime,r)%p!=0 for r in roots)
F8=conv(D,[0,-1,1])
K=[sum(F(F8[i],i-k) for i in range(k+1,len(F8))) for k in range(8)]
Kmod=[c.numerator*pow(c.denominator,-1,p)%p for c in K]
assert Kmod==[994,552,48,1218,776,820,354,429]

def homogeneous(a,b):
    return sum(c*a**(4-k)*b**k for k,c in enumerate(Pc))

def E(a,b):
    return (a**6*(5*b-2*a)*(7*b-6*a)*ev(Kmod,a)
            + b**4*homogeneous(a,b)*ev(Kmod,b))%p

values=[E(a,b) for a in roots for b in roots if a!=b]
assert len(values)==30 and prod(values)%p==422
assert all(values)
print("W identity exact; sextic roots mod 1237:",roots)
print("K coefficient residues:",Kmod)
print("all 30 distinct ordered residues nonzero; product",prod(values)%p)
