"""Second enumeration: build rooted trees from all multisets of smaller children."""
from shifted6_tableau import A,b as wt,Q as QA
from functools import lru_cache
from itertools import combinations_with_replacement
from math import prod

Z,O=QA(0),QA(1)
T={1:[()]}
def partitions(n,lim):
    if n==0:yield ()
    else:
        for j in range(1,min(n,lim)+1):
            for v in partitions(n-j,j):yield (j,*v)
for n in range(2,13):
    all=[]
    for k in partitions(n-1,n-1):
        idx=set(k)
        M=[list(combinations_with_replacement(T[j],k.count(j)))for j in sorted(idx)]
        from itertools import product
        all.extend(tuple(a for r in rows for a in r)for rows in product(*M))
    T[n]=all
assert [len(T[j])for j in range(1,13)]==[1,1,2,4,9,20,48,115,286,719,1842,4766]
@lru_cache(None)
def size(t):
    s=1
    for u in t:s+=size(u)
    return s
@lru_cache(None)
def weight(t):
    f=size(t)
    for u in t:f*=weight(u)
    return f
@lru_cache(None)
def W(t,i):
    r=O
    for u in t:r*=prod0(u,i)
    return r
@lru_cache(None)
def prod0(t,i):
    return sum((a*W(t,j)for j,a in enumerate(A[i])),Z)
def error(t):
    return weight(t)*sum((q*W(t,i)for i,q in enumerate(wt)),Z)-O
N=0;bad=0
for k in range(1,13):
    for t in T[k]:
        x=error(t)
        if k<=11:
            assert 0 in x and abs(x)<QA("1e-35")
            N+=1
        elif 0 not in x:bad+=1
assert N==3047 and bad==1900
e=error(((),)*5+(((),)*5,))
assert -QA(".000021920")<e<-QA(".000021919")
print("independent partitions census: 3047 through 11; 1900 separated of 4766 at size 12")
print("specified 5+6 child tree normalized defect lies in (-.000021920,-.000021919)")
