#!/usr/bin/env python3
"""Exact rooted-tree label masses and directional global-error calibration."""
from pathlib import Path
import sys,itertools,math
from fractions import Fraction as F
from collections import Counter
H=Path(__file__).resolve().parent
PREV=next(d for d in (H.parent/'finite-step',H.parent/'erk-accuracy-measures-linear-remainder-and-branch-geometry') if (d/'hierarchy.py').is_file())
sys.path.insert(0,str(PREV))
from hierarchy import Q,trees,fac,sym,branch,weights,size
from counterexamples import basis_tables,solve
def random_recursive():
    for n in range(1,10):
        assert sum(Q(n,fac(t)*sym(t)) for t in trees(n))==1
        assert min(Q(n,fac(t)*sym(t)) for t in trees(n))==Q(1,math.factorial(n-1))
        if n>7:continue
        # Independently enumerate all (n-1)! increasing labeled parent maps.
        ct=Counter()
        for parents in itertools.product(*(range(k) for k in range(1,n))):
            child=[[] for _ in range(n)]
            for j,k in enumerate(parents,1):child[k].append(j)
            def shape(i):return tuple(sorted((shape(j)for j in child[i]),key=repr))
            ct[shape(0)]+=1
        for t in trees(n):
            def sh(t):return tuple(sorted(map(sh,t),key=repr))
            assert ct[sh(t)]==math.factorial(n)//(fac(t)*sym(t))
    print('Recursive-tree probability normalization orders 1..9 and independent increasing-label enumeration orders 1..7 checked.')
def make_table(ts,basis,desired):
    n=len(basis[0]);bs=[[0]*(n-1)+[1]]*len(basis);WW=[weights((a,b))for a,b in zip(basis,bs)]
    coeff=solve([[w(t) for w in WW]for t in ts],desired)
    A=[];b=[]
    for z,c in zip(basis,coeff):
        k=len(b);A.extend([[Q(0)]*k+list(map(Q,row))for row in z]);b.extend([Q(0)]*(n-1)+[Q(int(c.numerator),int(c.denominator))])
    check=weights((A,b));assert all(check(t)==d for t,d in zip(ts,desired))
    return A,b
def system(ts,L):
    f=[]
    def alloc(t):
        cs=[alloc(c) for c in t];j=len(f);f.append([(Q(1),cs)]);return j
    children=[[alloc(c)for c in t]for t in ts]
    firstout=len(f)
    for row in L:f.append([(Q(fac(t))*a,cs)for t,a,cs in zip(ts,row,children)if a])
    return f,firstout
def polymul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c
def exact(f,y,s):
    polys=[]
    for row,x in zip(f,y):
        c=[Q(0)]
        for a,js in row:
            p=[a]
            for j in js:p=polymul(p,polys[j])
            if len(c)<len(p):c.extend([Q(0)]*(len(p)-len(c)))
            for i,v in enumerate(p):c[i]+=v
        polys.append([x]+[v/(i+1)for i,v in enumerate(c)])
    return tuple(sum(a*s**i for i,a in enumerate(p))for p in polys)
def rk(tab,f,y,h):
    A,b=tab;K=[];d=len(y)
    def rhs(x):return [sum(a*math.prod(x[j]for j in js)for a,js in row)for row in f]
    for row in A:
        z=[u+h*sum(a*K[j][k]for j,a in enumerate(row)if a)for k,u in enumerate(y)];K.append(rhs(z))
    return tuple(u+h*sum(a*K[j][k]for j,a in enumerate(b)if a)for k,u in enumerate(y))
def exact_directional_counterexample():
    n=5;ts,basis=basis_tables(n);T=trees(n);i,j=[k for k,t in enumerate(T)if branch(t)>0][:2]
    rA=[Q(int(k in (i,j)))for k in range(len(T))];rB=rA[:];rB[j]=-1
    make=lambda r:make_table(ts,basis,[(1+(r[T.index(t)]if size(t)==n else 0))/Q(fac(t))for t in ts])
    A,B=make(rA),make(rB);assert A[0]==B[0] and len(A[1])==len(B[1])==85
    assert list(map(abs,rA))==list(map(abs,rB))
    # All chain coefficients through n are exact; all higher ones zero because
    # the shared A is block diagonal with n strictly triangular stages.
    chain=()
    for k in range(1,2*n+1):
        for tab in (A,B):assert weights(tab)(chain)==(Q(1,math.factorial(k))if k<=n else 0)
        chain=(chain,)
    L=[[Q(int(k in (i,j)))for k in range(len(T))],
       [Q(1)if k==i else Q(-1)if k==j else Q(0)for k in range(len(T))],
       [Q((-1)**k*(k+2),k+5)for k in range(len(T))]]
    f,cut=system(T,L);h=Q(1,7)
    # Starting from zero AND arbitrary nonzero states tests the exact global claim.
    for initial in ([Q(0)]*len(f),[Q(k%5-2,k+7)for k in range(len(f))]):
        for tab,r in ((A,rA),(B,rB)):
            yy=tuple(initial)
            for N in range(1,4):
                yy=rk(tab,f,yy,h);truth=exact(f,initial,N*h);e=[a-b for a,b in zip(yy,truth)]
                assert e[:cut]==[0]*cut
                assert e[cut:]==[N*h**n*sum(a*b for a,b in zip(row,r))for row in L]
    print('Two 85-stage order-four ERK tableaux, identical A and stability P5, every unsigned principal tree defect identical. Exact opposite cancellation on two output combinations at each of 1..3 steps, zero and nonzero initial states; arbitrary third Gram direction verified.')
if __name__=='__main__':random_recursive();exact_directional_counterexample()
