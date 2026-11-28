#!/usr/bin/env python3
"""Independent aggregate-quadrature replay of 42 literal mod-17 cuts."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod
p=17
def r(x):
    x=Q(x)
    return x.numerator*pow(x.denominator,-1,p)%p
def div(a,b):return a*pow(b%p,-1,p)%p
def mul_lin(f,a,b):
    return [(a*f[0])%p]+[(a*u+b*v)%p for v,u in zip(f,f[1:])]+[(b*f[-1])%p]
def poly(V):
    f=[1]
    for x in V:f=mul_lin(f,-x,1)
    return f
def I(f):return sum(div(a,i+1) for i,a in enumerate(f))%p
def ev(f,x):
    q=0
    for v in f[::-1]:q=(q*x+v)%p
    return q
def tap(base,x):
    z=[q for q in base if q!=x]
    return div(I(poly(z)),prod(x-y for y in z))
C=tuple(map(r,('1/18','1/6','1/4','1/3','1/2','2/3','5/6')))
R=[1,3,13,6,9,12,15]
assert list(C)==R
E=[r(x) for x in ('-59049/4743200','-15/1232','-256/121275','-117/15400','-391/110880','-87/84700','-27/215600')]
D=dict(zip(C,E,strict=True))
U=tuple(map(r,('1/18','1/6','1/4','5/6')))
assert all(D[q] for q in U)
pairs=list(combinations(U,2))
heads=[
 (('-1/2','-1/3','7/6','2'),'7/6'),
 (('-1/2','-1/6','1/12','3/4'),'-1/6'),
 (('-1/2','-1/6','7/18','7/6'),'-1/6'),
 (('-1/2','-1/6','3/4','7/6'),'-1/2'),
 (('-1/3','2/9','4/9','2'),'2/9'),
 (('-1/6','2/9','7/18','4/9'),'-1/6'),
 (('2/9','7/18','4/9','5/9'),'5/9'),
]
expected=[
 (1,0,4,12,14,5),(0,3,2,6,4,15),(2,14,6,1,7,12),
 (2,1,3,9,1,15),(1,0,4,12,14,5),(2,14,6,1,7,12),(2,14,6,1,7,12)]
print('proper residue sites',list(C),'scaled literal delta residues',E)
print('two-step slot pairs',pairs)
h=[]
for (raw,col),target in zip(heads,expected,strict=True):
    H=tuple(map(r,raw)); v=r(col)
    B=tuple((0,*C,*H))
    assert len(B)==len(set(B))==12 and 1 in B and v in H
    W={x:tap(B,x) for x in B}
    assert all(sum(w*pow(x,j,p) for x,w in W.items())%p==div(1,j+1) for j in range(12))
    assert W[v]==0
    q=poly((0,*[1-x for x in H if x!=v]))
    S=[]
    for g,k in pairs:
        assert (g-k)%p and D[g] and D[k]
        # C's first coordinate has the residue 1. Its aggregate score
        # may be transferred to the terminal or to C[0] because q(1-1)=0.
        assert not ev(q,0)
        u=-div(W[g]*ev(q,1-g),D[g])
        t=-div(W[k]*ev(q,1-k),D[k])
        B1=div(t-u,k-g); A=u-B1*g
        f=poly((0,*[x for x in C if x not in (g,k)]))
        I0=[]
        for i in range(5):
            f=mul_lin(f,1,-1); I0.append(I(f))
        w4,w5=div(I0[3],24),div(I0[4],30)
        slack=(sum(div(a*m,i+1) for i,(a,m) in enumerate(zip(q,I0,strict=True)))
                  -A*w4-B1*(w4-w5))%p
        S.append(slack)
    assert tuple(S)==target
    h.append(S)
    print('head',raw,'vanishing weight',col,'slacks',S)
assert sum(v!=0 for arr in h for v in arr)==39 and sum(all(arr) for arr in h)==4
print('39 literal cut exclusions, including four complete listed head sets')
