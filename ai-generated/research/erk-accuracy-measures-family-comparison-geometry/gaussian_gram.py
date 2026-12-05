#!/usr/bin/env python3
"""Exact finite-dimensional isotropic Gaussian elementary-differential Gram.

Wick pairings plus integer color identifications; no random fitting.
For degree n, entries are polynomials in 1/d with nonnegative integer
coefficients, multiplying conventional signed principal coefficients.
"""
from pathlib import Path
import sys,os,json,math,itertools
from collections import Counter,defaultdict
from functools import lru_cache
from fractions import Fraction as F
import sympy as S
import numpy as np
B=Path(__file__).resolve().parent
sys.path.insert(0,os.environ.get('RK_FINITE_STEP',str(B.parent/'finite-step')))
from hierarchy import trees,fac,sym
def flatten(t):
    C=[]
    def add(u):
        j=len(C);C.append(None);C[j]=tuple(add(v)for v in u);return j
    assert add(t)==0;return C
def union(P,a,b):
    x,y=P[a],P[b]
    if x==y:return P
    if x>y:x,y=y,x
    return tuple(x if i==y else i for i in P)
def gram(t,u):
    T=flatten(t);n=len(T);U=flatten(u);assert len(U)==n
    C=T+[tuple(n+j for j in row)for row in U]
    by=defaultdict(list)
    for j,row in enumerate(C):by[len(row)].append(j)
    if any(len(v)%2 for v in by.values()):return (0,)*n
    groups=tuple(tuple(by[k])for k in sorted(by,reverse=True))
    initial=union(tuple(range(2*n)),0,n)
    # Output index at both roots fixed to the same coordinate; every other
    # independent color class is summed over. Total covariance factor d^-(n-1).
    @lru_cache(None)
    def solve(rem,P):
        if not rem:
            k=n-len(set(P));assert 0<=k<n
            v=[0]*n;v[k]=1;return tuple(v)
        L=rem[0];v=L[0];out=[0]*n
        for j,w in enumerate(L[1:],1):
            rest=L[1:j]+L[j+1:];rem1=((rest,)+rem[1:])if rest else rem[1:]
            Z=union(P,v,w)
            for pp in itertools.permutations(C[w]):
                X=Z
                for a,b in zip(C[v],pp):X=union(X,a,b)
                a=solve(rem1,X)
                out=[x+y for x,y in zip(out,a)]
        return tuple(out)
    return solve(groups,initial)
def scalar(t,u):
    counts=Counter(len(v)for v in flatten(t)+flatten(u));z=1
    for k,q in counts.items():
        if q%2:return 0
        z*=math.factorial(k)**(q//2)*math.prod(range(1,q,2))
    return z
def generate(n):
    T=trees(n);C=[[None]*len(T)for _ in T]
    for i,t in enumerate(T):
        for j in range(i,len(T)):
            p=gram(t,T[j]);C[i][j]=p;C[j][i]=p
            assert p[0]==(sym(t)if i==j else 0)
            assert sum(p)==scalar(t,T[j])
    print('grade',n,'trees',len(T),'off-diagonal nonzero',sum(any(C[i][j])for i in range(len(T))for j in range(i+1,len(T))),flush=True)
    for d in (1,2,3,4,8):
        Z=S.Matrix([[sum(S.Rational(a,d**k)for k,a in enumerate(p))for p in row]for row in C])
        assert Z==Z.T
        eig=np.linalg.eigvalsh(np.array(Z,float));assert min(eig)>-1e-10*max(eig)
        print(' d',d,'exact rank',Z.rank(),'largest diagonal',float(max(Z[i,i]for i in range(Z.rows))),flush=True)
    return {'trees':list(map(repr,T)),'coefficients':C}
def evaluate(C,d):
    return sum(np.array(C,dtype=float)[:,:,k]*(0. if d==math.inf and k else (1. if k==0 else d**(-k)))for k in range(len(C[0][0])))
def replay():
    d={}
    for n in (5,6):d[str(n)]=generate(n)
    (B/'gaussian-grams.json').write_text(json.dumps(d,separators=(',',':'))+'\n')
if __name__=='__main__':replay()
