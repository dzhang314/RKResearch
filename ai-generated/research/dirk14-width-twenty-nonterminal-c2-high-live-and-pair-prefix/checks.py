from fractions import Fraction as Q
from math import prod
from itertools import product
from sys import argv
direct = argv[1]=='direct'
assert argv[1] in ('standard','direct')

xs=list(map(Q,range(17)))
mu=[1/prod(x-y for y in xs if x!=y) for x in xs]
for k in range(17):
    if direct:
        v=sum(mu[i]*xs[i]**k for i in reversed(range(17)))
    else:
        v=sum(t*x**k for x,t in zip(xs,mu))
    assert v==int(k==16)
print('Barycentric null moments through 15, degree-16 leading coefficient: exact')

shapes=[(h,d) for h,d in product((7,8),range(5)) if max(h,d+4)==8]
assert shapes==[(7,4),(8,0),(8,1),(8,2),(8,3),(8,4)]
for h,d in shapes:
    for j in range(7,12):
        i=max(0,min(j-h,j-4-d)+1)
        assert i==max(0,j-7) and (j+1)+(j-3)-i==j+5
    for r in range(2):
        assert max(2*h+r,d+13)<=17
        if d<=1:
            assert 2*h+r>d+13
        if d<=3 and r==0:
            assert max(2*h+r,d+13)<17
    if h==7:
        assert d==4 and 2*d+1+h-1==15
print('Six anchored numerator/denominator degree shapes; full rational filtration ranks 12..16')
print('H^2 R-D G hull degree <=17; zero-multiple and constant-small-denominator guards checked')

for j in (2,3):
    assert 2*(j+1)>2*j+1
assert 2*3+2>7
assert 3*2+2>7
assert 2*(4+1)>6
assert 4-2==2 and 3-2==1
for a,b in product(range(-3,4),repeat=2):
    if a==b: continue
    x,y=Q(b,b-a),Q(-a,b-a)
    assert x+y==1 and x*a+y*b==0
for k in range(8):
    assert Q(1,k+1)-Q(1,k+2)==Q(1,(k+1)*(k+2))
print('Actual prefix rank, pair-combined row, primitive and commutator thresholds: exact')
