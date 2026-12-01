"""Independent standard-library exact replay of the sharp eight-stage dense-five example."""
from fractions import Fraction as Q
from functools import lru_cache
from math import prod
raw=["","1/2","13/11 -13/11","-1/13 3/2 -11/26","37/156 2/3 -11/156 1/6",
     "76687/50625 18278/10125 -5291/1875 -212602/50625 275132/50625",
     "8021/16875 140608/374625 -12298/50625 -17576/16875 96668/50625 143/555",
     "113/507 64/111 -22/507 8/33 4/11 -16875/756613 13500/20449"]
A=[[Q(x)/2 for x in row.split()]for row in raw]
dot=lambda a,b:sum((x*y for x,y in zip(a,b)),Q(0))
c=[sum(row,Q(0))for row in A]
d=[dot(row,c)-x*x/2 for row,x in zip(A,c)]
M=[[x**j for j in range(5)]+[y*x**j for j in range(3)]for x,y in zip(c,d)]
def inverse(a):
    n=len(a)
    z=[list(row)+[Q(i==j)for j in range(n)]for i,row in enumerate(a)]
    for i in range(n):
        j=next(k for k in range(i,n)if z[k][i])
        z[i],z[j]=z[j],z[i]
        v=z[i][i]
        z[i]=[x/v for x in z[i]]
        for j in range(n):
            if j==i:continue
            y=z[j][i];z[j]=[a-y*b for a,b in zip(z[j],z[i])]
    assert all(x==int(i==j)for i,r in enumerate(z)for j,x in enumerate(r[:n]))
    return [r[n:]for r in z]
D=inverse(M)[:5]
assert [dot([Q(1,j+1)for j in range(5)],v)for v in zip(*D)]==A[-1]+[0]
@lru_cache(None)
def graft(t):
    return frozenset([tuple(sorted((*t,())))]+
        [tuple(sorted((*t[:i],v,*t[i+1:])))for i,u in enumerate(t)for v in graft(u)])
@lru_cache(None)
def order(t):return 1+sum(map(order,t))
@lru_cache(None)
def fact(t):return order(t)*prod(map(fact,t))
@lru_cache(None)
def phi(t):
    a=[Q(1)]*8
    for u in t:a=[x*dot(row,phi(u))for x,row in zip(a,A)]
    return a
s={()}; count=0
for k in range(1,6):
    for t in s:
        assert [dot(row,phi(t))for row in D]==[Q(k,fact(t)) if i==k-1 else Q(0)for i in range(5)]
        count+=1
    s={u for t in s for u in graft(t)}
assert count==17
print("Strict 8-stage, full-rank real dense-five example: all 17 exact literal low profiles and the literal terminal")
