"""Independent literal rooted and blocked-transmission audits."""
from functools import lru_cache
from math import prod
from literal import A,Ab,b,o,z,ab as Q,eq,dot,old as old_r
@lru_cache(None)
def size(t):return 1+sum(size(u)for u in t)
def multi(n):
    def forests(nodes,r,j=0):
        if not r:yield ()
        for k in range(j,len(nodes)):
            t=nodes[k]
            if size(t)>r:break
            for u in forests(nodes,r-size(t),k):yield (t,)+u
    T=[[],[()]]
    for i in range(2,n+1):T.append(list(forests([t for L in T for t in L],i-1)))
    return T
@lru_cache(None)
def density(t):return size(t)*prod(density(u)for u in t)
def evaluator(A,normal):
    @lru_cache(None)
    def f(t):
        if normal:
            return [prod((size(u)*sum((a*f(u)[j]for j,a in enumerate(row)),z)for u in t),start=o)for row in A]
        children=[f(u)for u in t]
        return [prod((dot(row,x[:len(row)])for x in children),start=o)for row in A]
    return f
def grow(t):
    yield tuple(sorted(t+((),)))
    for i,u in enumerate(t):
        for v in grow(u):yield tuple(sorted(t[:i]+(v,)+t[i+1:]))
def graft(n):
    T=[[],[()]]
    for i in range(2,n+1):T.append(sorted({v for t in T[-1]for v in grow(t)}))
    return T
firsts=[]
for name,norm,T in (("Root multiset",False,multi(12)),("Leaf graft",True,graft(12))):
    assert [len(t)for t in T[1:]]==[1,1,2,4,9,20,48,115,286,719,1842,4766]
    phi=evaluator(A,norm); block=evaluator(Ab,norm)
    first=None; sep=None; count=0
    for n,shapes in enumerate(T[1:12],1):
        for t in shapes:
            v=phi(t)
            e=dot(b,v)-(o/n if norm else o/density(t))
            assert e.contains(0)and abs(e)<Q("1e-25"),(name,t,e)
            g=v[17]-v[old_r]
            if n<=9:assert g.contains(0)
            if n==10 and not g.contains(0)and sep is None:sep=t
            w=v[-1]-block(t)[-1]
            if n<=10:assert w.contains(0)
            if n==11 and not w.contains(0)and first is None:
                delta=b[-1]*w
                if norm:delta=delta*n/density(t)
                first=t,delta
            count+=1
    assert count==3047 and sep is not None and first is not None
    fail=[]
    for t in T[12]:
        z1=dot(b,phi(t))-(o/12 if norm else o/density(t))
        if not z1.contains(0):
            if norm:z1=z1*12/density(t)
            fail.append((t,z1))
    assert fail
    firsts.append((sep,first[0],fail[0][0],len(fail)))
    print(name+": all 3047 enclosed; blocking tap first changes size-eleven output",
          first[0],first[1].str(22))
    print(name+":",len(fail),"strict order-twelve failures; first",fail[0][0],fail[0][1].str(22))
assert firsts[0]==firsts[1]
