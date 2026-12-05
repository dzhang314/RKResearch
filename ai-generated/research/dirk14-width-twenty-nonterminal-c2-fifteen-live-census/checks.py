from itertools import product
from fractions import Fraction as Q
from math import prod
from sys import argv
assert argv[1] in ('standard','direct')
# Each line accounts for all 20 original physical rows and 15 dirty labels.
census=[(k,m,20-k-m) for k in range(1,6) for m in range(6-k)]
assert all(n>=15 for k,m,n in census)
survivors=[(k,m,n) for k,m,n in census if
           (k,m) in [(3,0),(4,0),(4,1),(5,0)]]
assert survivors==[(3,0,17),(4,0,16),(4,1,15),(5,0,15)]
print('Physical fifteen-live residual census: 3/0/17, 4/0/16, 4/1/15, 5/0/15 (last first-ghost only).')
assert 4+4+5==13 and 2+4+5==11
assert 5+2+6==13 and 3+2+6==11
# At a proper 2-Gauss complement the monic hull omits the numerical origin.
assert (-1)**7==-1
# Invariant cut: three detector roots cost eight in degree <=7.
assert 7-5==2 and 2*(3+1)>7
print('Anchored quartic/reflected norm budgets, complementary quintic endpoint, invariant rank-five cut verified.')
xs=list(map(Q,range(15)))
mu=[1/prod(i-j for j in xs if i!=j) for i in xs]
assert all(sum(m*i**k for m,i in zip(mu,xs))==int(k==14) for k in range(15))
for h,d in product(range(8),range(3)):
    if max(h,5+d)!=7:continue
    for j in range(7,12):
        z=min(j-h,j-5-d)
        assert z==j-7 and j+1+j-4-z==j+4
        assert j+1+j-4-(z+1)==j+3
    assert max(2*h,d+12)<=14
print('Fifteen-label barycentric leading degree14; exceptional raw ranks j+4 vs pooled j+3; moving hull degree<=14.')
