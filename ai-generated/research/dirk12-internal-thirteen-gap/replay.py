#!/usr/bin/env python3
"""Independent exact internal-collision remainder and twelve-node scalar receipts."""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, factorial, prod
def mul(p,q):
    r=[Q(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):r[i+j]+=a*b
    return tuple(r)
def poly(zeros):
    p=(Q(1),)
    for y in zeros:p=mul(p,(-y,Q(1)))
    return p
def val(p,x):
    r=Q(0)
    for a in p[::-1]:r=r*x+a
    return r
def prim(p):return (Q(0),)+tuple(a/(i+1) for i,a in enumerate(p))
def integra(p):return val(prim(p),Q(1))
def card(xs):
    return tuple(tuple(a/prod(x-y for y in xs if y!=x)
              for a in poly(tuple(y for y in xs if y!=x))) for x in xs)
def unpaid(d):
    if d==0:return 0
    while (s:=gcd(d,factorial(12)))>1:d//=s
    return abs(d)
def paid(a):return unpaid(a.denominator)==1
def unit(a):return paid(a) and unpaid(a.numerator)==1
F=(Q(0),Q(1),Q(-3),Q(3),Q(-1))
R=tuple(map(Q,('1/6','1/4','1/2','2/3','5/6')))
P=mul(F,poly(R))
m0,m1,m2=(integra((Q(0),)*j+P) for j in range(3))
assert (m0,m1,m2)==(Q(-1,40320),Q(-1,332640),Q(-17,23950080))
D=m1*m1-m0*m2
assert D==Q(-13,1517477068800)
q=Q(1,9);t=(m2-q*m1)/(m1-q*m0)
assert t==Q(3,2)
C=tuple(sorted((q,t,*R)))
assert not integra(mul(F,poly(C)))
G=[-integra(mul(F,L))/(6*x) for x,L in zip(C,card(C),strict=True)]
assert G==list(map(Q,('-59049/1925000','519/24640','-9472/433125','-127/27720',
                       '-321/385000','-9/61600','1/46200000')))
assert all(map(paid,G)) and unit(G[C.index(q)]) and unit(G[C.index(t)])
assert all(sum(x**j*g for x,g in zip(C,G,strict=True))==
           -Q(1,prod(j+k for k in range(1,5))) for j in range(1,9))
Z=(Q(0),Q(1),*C)
collisions=[(x,y,unpaid((x-y).numerator)) for x,y in combinations(Z,2) if not unit(x-y)]
assert collisions==[(q,Q(5,6),13)]
print('one exact simple internal unpaid collision:',collisions)
print('8 exact weighted cubic moments and paid offsets at both moved sites')
mod=lambda a:Q(a).numerator*pow(Q(a).denominator,-1,13)%13
base={mod(x) for x in Z}
miss=tuple(sorted(set(range(13))-base))
rho=[sum(pow(x,k,13)*pow(k,-1,13) for k in range(1,13))%13 for x in range(13)]
pair=[(u,v) for u,v in combinations(miss,2) if rho[u]==rho[v]]
assert base=={0,1,3,5,7,8,10,11} and pair==[(2,12)]
assert {u for u in miss if u not in pair[0]}=={4,6,9} and -rho[2]%13==6
print('literal remaining residue sites',miss,'unique omitted pair',pair[0],'terminal residue',6)
for H0 in (('-1/3','-1/2','1/3'),('7/18','-1/2','1/3')):
    H=tuple(map(Q,H0))
    U=(*Z,*H)
    assert [(x,y,unpaid((x-y).numerator)) for x,y in combinations(U,2) if not unit(x-y)]==[(q,Q(5,6),13)]
    weights=dict(zip(U,map(integra,card(U)),strict=True))
    assert all(map(paid,weights.values()))
    assert all(sum(w*x**k for x,w in weights.items())==Q(1,k+1) for k in range(12))
    assert {mod(h) for h in H}=={4,6,9} and mod(weights[Q(1)])==6
    assert all(unit(1-h) and weights[h] and not paid(weights[h]/weights[Q(1)]) for h in H)
    print('paid scalar heads:',H0,'terminal',weights[Q(1)],'head scores',[weights[h] for h in H])
print('no chronological first trapezoid on either literal scalar lift')
