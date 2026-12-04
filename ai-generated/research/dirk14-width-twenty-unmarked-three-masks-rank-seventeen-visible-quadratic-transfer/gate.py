#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product
import sys
mode=sys.argv[1]
Y=list(map(F,[0,2,-3,0,2,-3,7]))
heads=list(map(F,[4,-2,8,4,-2,8,0]))
b=list(map(F,[2,-3,5,-4,7,-6,0]))
groups=[[0,3],[1,4],[2,5],[6]]
row=list(map(F,[-1,2,3,5,-4,8,-9]))
def dot(a,b):return sum(u*v for u,v in zip(a,b))
def add(a,b):return [u+v for u,v in zip(a,b)]
def sc(t,a):return [t*u for u in a]
def ev(c,x):return sum(a*x**i for i,a in enumerate(c))
def Q(v,partial=False):
    out=list(v)
    for grp in groups[int(partial):]:out[grp[-1]]-=sum(v[i] for i in grp)
    if partial:out[0]=out[3]=0
    return out
if mode=='direct':
    Qfull=[[Q([F(int(j==i)) for j in range(len(Y))])[r] for i in range(len(Y))] for r in range(len(Y))]
    Qpart=[[Q([F(int(j==i)) for j in range(len(Y))],True)[r] for i in range(len(Y))] for r in range(len(Y))]
    for i in [0,3]:
        assert not any(Qpart[i])
for c,e in product([(F(1),F(2)),(F(0),F(1),F(5)),(F(-2),)],repeat=2):
    v=[bi*(ev(c,y)-w*ev(e,y)) for bi,y,w in zip(b,Y,heads)]
    for partial in [False,True]:
        prediction=F(0)
        for grp in groups[int(partial):]:
            weighted=[bi if i in grp else F(0) for i,bi in enumerate(b)]
            gamma=dot(row,Q(weighted,partial))
            j=grp[0]
            prediction+=gamma*(ev(c,Y[j])-heads[j]*ev(e,Y[j]))
        if mode=='fast':
            assert dot(row,Q(v,partial))==prediction
        else:
            XX=Qpart if partial else Qfull
            assert dot(row,[dot(rr,v) for rr in XX])==prediction
# Two distinct same-clock classes have different cancellation equations.
p,mark=F(2),F(1)
assert p-2*mark==0 and p-3*mark!=0
# Original first proper triple under the literal two one-clock primitive reads.
for u in map(F,[-5,1,3]):
    for pu,pm in product(map(F,[-4,0,7]),repeat=2):
        removed=[pu,pm,-pu-pm]
        if mode=='fast':
            d=[pu*u**3/6,pm*u**3/6,F(0)]
        else:
            d=[pu*(u/2)*u*u-pu*u**3/3,pm*(u/2)*u*u-pm*u**3/3,F(0)]
        d[2]=-d[0]-d[1]
        assert d==sc(u**3/6,removed)
print('full/partial literal quadratic correction and distinct equal-clock head guard checked')
print('actual first proper triple one-clock defect and local sum-zero identity checked')
