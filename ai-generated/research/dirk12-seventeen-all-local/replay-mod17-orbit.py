#!/usr/bin/env python3
"""Seeded smooth-point image on the nodal special fiber, not all rational points."""
from fractions import Fraction as Q
from itertools import product
from runpy import run_path
from pathlib import Path

M=run_path(str(Path(__file__).resolve().with_name('rational-nodal-chords.py')))
p=17
def rd(z):
    z=Q(z)
    return z.numerator*pow(z.denominator,-1,p)%p
F=list(map(rd,M['F']))
assert F==[0,11,4,9,16]
assert pow(5,8,p)==p-1
def mul(x,y):
    a,b=x;c,d=y
    return ((a*c+5*b*d)%p,(a*d+b*c)%p)
def inv(z):
    a,b=z
    q=pow((a*a-5*b*b)%p,-1,p)
    return (a*q%p,-b*q%p)
one=(1,0)
def torus_uv(u,v):
    m=(v*pow((u-6)%p,-1,p))%p
    return mul((m,p-1),inv((m,1)))
def torus(t,y):
    if t==0:
        assert y==0
        return one
    u=11*pow(t,-1,p)%p
    v=11*y*pow(t*t%p,-1,p)%p
    assert (v*v-(u-1)*(u-6)**2)%p==0
    return torus_uv(u,v)

smooth=[(1,0),(3,1),(3,16)]
seeds=set()
for t in M['seed']:
    for sign in (-1,1):
        y=sign*M['sqrtq'](M['val'](M['F'],t))
        u=11*pow(rd(t),-1,p)%p
        v=11*rd(y)*pow(rd(t)**2%p,-1,p)%p
        assert (u,v) in smooth
        seeds.add(torus_uv(u,v))
assert len(seeds)==3
assert all(mul(a,inv(a))==one and inv(a) in seeds for a in seeds)
assert all(inv(mul(mul(a,a),b)) in seeds for a,b in product(seeds,repeat=2))
H={one}|seeds
while (B:=H|{mul(z,w) for z,w in product(H,repeat=2)})!=H:
    H=B
assert len(H)==6
S={(a,b) for a,b in product(range(p),repeat=2) if (a*a-5*b*b)%p==1}
assert len(S)==18 and H<=S
clean=set()
C={0,1,*[rd(t) for t in M['C']]}
for t,y in product(range(1,p),range(p)):
    # Quartic points with t=0 cannot separate from origin, so not a body triple.
    if (y*y-M['val'](F,t))%p or (t,y)==(11*pow(6,-1,p)%p,0):
        continue
    L=(33*t*t-40*t+4)%p
    if L==0:continue
    s=(33*t**3-36*t+4)*pow(L,-1,p)%p
    e=4*y*pow(33*L%p,-1,p)%p
    l,r=9*(s-t+e)%p,9*(s-t-e)%p
    if len(C|{t,l,r})==8:
        clean.add(t)
        assert torus(t,y) not in H
assert clean=={2,13,14}
U=M['points']()
T={M['split'](*pt) for pt in U}
assert len(U)==18 and len(T)==3
assert all(not all(x.denominator%p for x in t) or len(C|{rd(x) for x in t})<8 for t in T)
print('F17 quartic coefficients low to high:',F)
print('smooth cubic torus size',len(S),'seed closure',len(seeds),'generated subgroup',len(H))
print('all separated finite split first roots:',sorted(clean))
print('all separated roots outside the seeded subgroup; no claim about all rational quartic points')
print('independently replayed rational curve points / triples:',len(U),len(T))
