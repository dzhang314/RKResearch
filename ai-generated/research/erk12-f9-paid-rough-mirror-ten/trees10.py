"""Two distinct literal original tree recursions on the certified real box."""
from functools import lru_cache
from math import prod
from literal import A,b,o,z,Q,eq
from model import multi,size,old_r
@lru_cache(None)
def density(t):return size(t)*prod(density(u)for u in t)
def dot(a,b):return sum((x*y for x,y in zip(a,b,strict=True)),z)
@lru_cache(None)
def original(t):
    xs=[original(u)for u in t]
    return [prod((dot(row,x[:len(row)])for x in xs),start=o)for row in A]
@lru_cache(None)
def normalized(t):
    out=[]
    for row in A:
        v=o
        for u in t:
            v*=size(u)*sum((x*normalized(u)[i]for i,x in enumerate(row)),z)
        out.append(v)
    return out
def grow(t):
    yield tuple(sorted(t+((),)))
    for i,u in enumerate(t):
        for v in grow(u):yield tuple(sorted(t[:i]+(v,)+t[i+1:]))
def graft(n):
    T=[[],[()]]
    for i in range(2,n+1):T.append(sorted({v for t in T[-1]for v in grow(t)}))
    return T
answers=[]
for name,f,T in (("Root multiset",original,multi(11)),
                 ("Leaf graft",normalized,graft(11))):
    assert [len(t)for t in T[1:]]==[1,1,2,4,9,20,48,115,286,719,1842]
    count=0; sep=None
    for n,L in enumerate(T[1:11],1):
        for t in L:
            v=f(t);e=dot(b,v)-(o/n if name=="Leaf graft"else o/density(t))
            assert e.contains(0)and abs(e)<Q("1e-30"),(name,t,e)
            if n<=9:assert (v[old_r]-v[-1]).contains(0)
            if n==10 and sep is None and not (v[-1]-v[old_r]).contains(0):
                sep=t,v[-1]-v[old_r]
                if name=="Leaf graft":sep=sep[0],sep[1]*size(t)/density(t)
            count+=1
    assert count==1205 and sep is not None
    failures=[]
    for t in T[11]:
        e=dot(b,f(t))-(o/11 if name=="Leaf graft"else o/density(t))
        if not e.contains(0):
            if name=="Leaf graft":e=e*size(t)/density(t)
            failures.append((t,e))
    assert failures
    answers.append((sep[0],failures[0][0],len(failures)))
    print(name+": 1205 original through-ten enclosures; size-ten mirror contrast",
          sep[0],sep[1].str(22))
    print(name+":",len(failures),"strict size-eleven failures; first ordinary",
          failures[0][0], failures[0][1].str(22))
assert answers[0]==answers[1]
