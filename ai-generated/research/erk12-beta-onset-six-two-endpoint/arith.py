"""Exact rational polynomials, an original forest catalogue, and chronological solve."""
from fractions import Fraction as Q
from functools import lru_cache
from math import prod

rows = ('', '1/3', '0 2/3', '1/12 1/3 -1/12',
        '-1/16 9/8 -3/16 -3/8', '0 9/8 -3/8 -3/4 1/2',
        '9/44 -9/11 63/44 18/11 0 -16/11')
weights = '11/120 0 27/40 27/40 -4/15 -4/15 11/120'

def ev(p, z):
    v = z*0
    for a in reversed(p): v = z*v + a
    return v

def add(a, b):
    return [x+y for x,y in zip(list(a)+[0]*max(0,len(b)-len(a)), list(b)+[0]*max(0,len(a)-len(b)), strict=True)]

def mul(a, b):
    v = [0]*(len(a)+len(b)-1)
    for i,a0 in enumerate(a):
        for j,b0 in enumerate(b): v[i+j] += a0*b0
    return v

def xy(a, s): return [x*s for x in a]

def nod(cs):
    a = [1]
    for c in cs: a = mul(a,[-c,1])
    return a

def deriv(a): return [j*v for j,v in enumerate(a) if j]
def dot(a, b): return sum(x*y for x,y in zip(a,b,strict=True))

def pdiv(a,b):
    a = list(a)
    assert b and b[-1]
    q = [0]*max(0,len(a)+1-len(b))
    for j in reversed(range(len(q))):
        v = a[j+len(b)-1]/b[-1]
        q[j] = v
        for i,w in enumerate(b): a[i+j] -= v*w
    assert not any(a[len(b)-1:])
    return q,a[:len(b)-1]

@lru_cache(None)
def size(t): return 1+sum(map(size,t))

def catalog(max_size):
    levels = [[()]]
    for n in range(2,max_size+1):
        older = [(t,j+1) for j,level in enumerate(levels) for t in level]
        def forests(k,i):
            if not k:
                yield (); return
            for j in range(i,len(older)):
                w,d = older[j]
                if d>k: break
                for f in forests(k-d,j): yield (w,*f)
        levels.append(sorted(tuple(sorted(f))for f in forests(n-1,0)))
    return [t for level in levels for t in level]

T6 = catalog(6)
T5 = [t for t in T6 if size(t)<=5]
assert len(T5)==17 and len(T6)==37

def shape(A,T):
    V,U={},{}
    for t in T:
        m=size(t)
        s=[prod(U[u][i]for u in t)for i in range(len(A))]
        V[t]=s
        U[t]=[m*dot(r,s[:i])for i,r in enumerate(A)]
    return V

def exact_solve(rows,rhs,rank):
    rows=[[Q(v) for v in r]+[Q(b)] for r,b in zip(rows,rhs,strict=True)]
    cols=[]; pivots=[]
    width=len(rows[0])-1
    for j in range(width):
        k=len(cols)
        i=max(range(k,len(rows)), key=lambda i:abs(rows[i][j]))
        pivot=rows[i][j]
        if not pivot: continue
        cols.append(j); pivots.append(pivot)
        rows[k],rows[i]=rows[i],rows[k]
        rows[k]=[v/pivot for v in rows[k]]
        for w in range(k+1,len(rows)):
            a=rows[w][j]
            if a: rows[w]=[b-a*c for b,c in zip(rows[w],rows[k],strict=True)]
        if len(cols)==rank: break
    assert len(cols)==rank
    x=[Q(0)]*width
    for k,j in reversed(list(enumerate(cols))): x[j]=rows[k][-1]-dot(rows[k][:-1],x)
    return x,pivots
