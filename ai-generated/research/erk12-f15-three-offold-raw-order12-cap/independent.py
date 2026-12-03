"""Separate exact checks of reflected moments, signs and physical strict swap."""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import prod

def mul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c
def poly(x):
    p=[Q(1)]
    for a in x:p=mul(p,[-a,Q(1)])
    return p
def ev(p,x):
    return sum(v*x**i for i,v in enumerate(p))
def ip(p):
    return [Q(0)]+[v/(i+1) for i,v in enumerate(p)]
def I(p):
    return sum(v/(i+1) for i,v in enumerate(p))
def card(c,i):
    p=poly(c[:i]+c[i+1:])
    return [v/ev(p,c[i]) for v in p]
def power(p,j):
    o=[Q(1)]
    for _ in range(j):o=mul(o,p)
    return o

old=list(map(Q,[0]))+[Q(-2,3),Q(1,5),Q(2,5),Q(3,5),Q(-1,3),Q(4,5),Q(6,5),Q(3,2)]
raw=[Q(-4,7),Q(5,7),Q(9,7),Q(1)]
labels=old+raw;x=Q(3,7)
weights=[I(card(labels,i))+Q(1,17)*card(labels,i)[-1] for i in range(len(labels))]
hq=lambda p:sum(w*ev(p,c) for w,c in zip(weights,labels))
assert all(hq([Q(0)]*j+[Q(1)])==Q(1,j+1) for j in range(12))
assert hq([Q(0)]*12+[Q(1)])==Q(1,13)+Q(1,17)
K=poly(old);K5=poly(old[:5])
T=[Q(1),Q(-1)];R=poly(old[:6]);P=poly(old[:7]);Ps=poly(old[:-1])
U=[sum(w*(1-c)**j*ev(K,c)/(c-x) for w,c in zip(weights[9:12],raw)) for j in range(1,9)]
count=0
for s in old[5:]:
    Pi=poly([r for r in old if r!=s])
    D=[hq(mul(power(T,j),Pi))-u for j,u in enumerate(U,1)]
    for j in range(1,8):
        assert (1-s)*D[j-1]-D[j]==(s-x)*U[j-1]
        count+=1
for f in (K5,R,P,Ps):
    for j in range(1,5):
        assert I(mul(power(T,j),ip(f)))==I(mul(power(T,j+1),f))/(j+1)
# Keep the sign of the independent degree twelve moment release, using
# two unrelated exact constructions of the continuous primitive integral.
g=ip(Ps);g=[u-v/9 for u,v in zip(g,K)][:-1]
lhs=I(mul(power(T,3),g))
rhs=hq(mul(power(T,4),Ps))/4-hq(mul(power(T,3),K))/9-Q(13,36*17)
assert lhs==rhs
print("signed/exterior scalar rule: reflected cardinal identities and exact degree-12 term",count)
r=poly(old[1:5])
p=mul([Q(0),Q(1)],mul(r,r))
for k in (1,2):
    assert I(mul(power(T,k),p))>0
print("both continuous T X and T^2 X positive quartic-square tests")

# Literal strict quotient-free stage permutation. A physical zero A[w,z]
# is what permits changing the last old chronology; no row is deleted.
n=8;z,w=3,4
A=[[Q((i+1)*(-1)**j,j+3) if j<i and (i,j)!=(w,z) else Q(0) for j in range(n)]for i in range(n)]
b=[Q((-1)**i,i+2) for i in range(n)];b[z]=Q(0)
p=list(range(n));p[z],p[w]=p[w],p[z]
Ap=[[A[i][j] for j in p] for i in p];bp=[b[i] for i in p]
assert all(Ap[i][j]==0 for i in range(n) for j in range(i,n))
@cache
def size(t):
    return 1+sum(map(size,t))
levels={1:[()]}
for k in range(2,9):
    pool=[t for j in range(1,k) for t in levels[j]]
    def fill(tail,remaining,start):
        if not remaining:
            yield tail
        else:
            for i in range(start,len(pool)):
                t=pool[i]
                if size(t)<=remaining:
                    yield from fill(tail+(t,),remaining-size(t),i)
    levels[k]=list(fill((),k-1,0))
def weights_of(A):
    @cache
    def rec(t):
        return [prod(sum(u*v for u,v in zip(row,rec(s))) for s in t) for row in A]
    return rec
v,vp=weights_of(A),weights_of(Ap)
count=0
for k in range(1,9):
    for t in levels[k]:
        v0,v1=v(t),vp(t)
        assert v1==[v0[i] for i in p]
        assert sum(x*y for x,y in zip(b,v0))==sum(x*y for x,y in zip(bp,v1))
        count+=1
assert count==200
print("actual zero-edge strict interchange: all 200 independently reconstructed tree profiles")
