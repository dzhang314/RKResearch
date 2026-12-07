#!/usr/bin/env python3
"""Standalone exact order-eleven check of the nonunit-diagonal SDIRK witness.

Only Python standard library. No construction circuit, floating arithmetic,
linear solver, or prior tree generator. Elements (a,b,c,d) represent
a+b*tau+epsilon*(c+d*tau), tau^2=3, epsilon^2=0, all residues modulo 17.
"""
from pathlib import Path
from hashlib import sha256
from functools import cache
from math import prod, factorial, gcd
import json,sys,time,resource

EXPECTED="1542bbe94b15d4b54ec32b69a50d4fad7e53195bee3d6b6990ebd38e82011511"
P=17
ZERO=(0,0,0,0); ONE=(1,0,0,0); EPS=(0,0,1,0)

def add(x,y):return tuple((a+b)%P for a,b in zip(x,y))
def mul(x,y):
    a,b,c,d=x; e,f,g,h=y
    return ((a*e+3*b*f)%P,(a*f+b*e)%P,
            (a*g+3*b*h+c*e+3*d*f)%P,
            (a*h+b*g+c*f+d*e)%P)
def smul(n,x):return tuple(n*a%P for a in x)
def rsum(xs):
    z=ZERO
    for x in xs:z=add(z,x)
    return z
def rprod(xs):
    z=ONE
    for x in xs:z=mul(z,x)
    return z
def pair(v):
    assert len(v)==2 and all(type(a) is int and 0<=a<P for a in v)
    return tuple(v)
def dual(base,tangent):return pair(base)+pair(tangent)

@cache
def grow(t):
    # Add one leaf at every vertex and canonically sort the children.
    out={tuple(sorted(t+((),)))}
    for i,u in enumerate(t):
        for v in grow(u):
            out.add(tuple(sorted(t[:i]+(v,)+t[i+1:])))
    return frozenset(out)
@cache
def size(t):return 1+sum(map(size,t))
@cache
def tree_factorial(t):return size(t)*prod(map(tree_factorial,t))

def main(raw):
    start=time.monotonic()
    assert sha256(raw).hexdigest()==EXPECTED
    w=json.loads(raw)
    assert w["prime"]==P and w["field_extension"]=="tau^2=3"
    assert all(i*i%P!=3 for i in range(P))  # irreducible quadratic
    assert EPS!=ZERO and mul(EPS,EPS)==ZERO and gcd(factorial(11),P)==1
    s=w["stage_count"];assert s==17
    assert w["common_diagonal_tangent"]==[1,0]
    assert len(w["A"])==len(w["L"])==len(w["b"])==len(w["v"])==s
    A=[]
    for i,(ar,lr) in enumerate(zip(w["A"],w["L"])):
        assert len(ar)==len(lr)==i
        A.append([dual(a,l)for a,l in zip(ar,lr)]+[EPS])
    b=[dual(a,v)for a,v in zip(w["b"],w["v"])]
    assert all(row[i]==EPS and len(row)==i+1 for i,row in enumerate(A))
    # Unnormalized rooted profile F_t = product over child subtree A F,
    # empty product = one, tree-factorial condition tau(t)*b^T F_t=1.
    trees={()}; G={}; counts=[]
    expected=[1,1,2,4,9,20,48,115,286,719,1842]
    for n in range(1,12):
        assert len(trees)==expected[n-1] and all(size(t)==n for t in trees)
        for t in trees:
            f=[rprod(G[u][i]for u in t) for i in range(s)]
            lhs=smul(tree_factorial(t),rsum(mul(q,v)for q,v in zip(b,f)))
            assert lhs==ONE,("failed exact rooted order",n,t,lhs)
            if n<=10:G[t]=[rsum(mul(x,y)for x,y in zip(row,f))for row in A]
        counts.append(len(trees))
        if n<11:trees=set().union(*(grow(t)for t in trees))
    assert sum(counts)==3047
    # Exact next bush; this is not needed for order >=11, but distinguishes
    # an exact-order witness if any component is nonzero.
    c=G[()]
    f=[rprod([z]*11)for z in c]
    lhs=smul(12,rsum(mul(q,v)for q,v in zip(b,f)))
    defect=add(lhs,smul(-1,ONE))
    print("PASS",s,"stages; common nonzero square-zero diagonal",EPS,
          "tree counts",counts,"total",sum(counts))
    print("order-twelve bush normalized defect",defect)
    print("witness SHA-256",EXPECTED)
    print("elapsed",round(time.monotonic()-start,3),"s; max RSS",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,"KiB")

if __name__=="__main__":
    raw=globals().get("_WITNESS_JSON")
    if raw is None:raw=Path(sys.argv[1]).read_bytes()
    else:raw=raw.encode()
    main(raw)
