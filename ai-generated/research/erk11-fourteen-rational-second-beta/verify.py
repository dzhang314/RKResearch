#!/usr/bin/env python3
"""Independent exact integer leaf-growth verification; reads only the A,b literals."""
from fractions import Fraction as Q
from math import prod,lcm
from functools import cache
from pathlib import Path
import json
HERE=Path(__file__).resolve().parent
@cache
def grow(t):
    # Every n+1-vertex rooted tree has a terminal leaf that can be removed.
    out={tuple(sorted((*t,())))}
    for i,ch in enumerate(t):
        out|={tuple(sorted((*t[:i],u,*t[i+1:])))for u in grow(ch)}
    return out
@cache
def order(t):return 1+sum(map(order,t))
@cache
def fac(t):return order(t)*prod(map(fac,t))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def read(name,inside):
    d=json.loads((HERE/(name+'.json')).read_text());A=[list(map(Q,r))for r in d['A']];b=list(map(Q,d['b']))
    m=14;assert len(A)==len(b)==m and [len(r)for r in A]==list(range(m))
    D=lcm(*(u.denominator for r in A+[b]for u in r))
    M=[tuple(int(D*x)for x in r)+(0,)*(m-i)for i,r in enumerate(A)]
    assert len(set(M))==14
    c=[sum(r) for r in M]
    if inside:assert all(0<=u<=D for u in c)
    B=[tuple(int(D*w)for w in b)]
    for j in range(8):B.append(tuple(sum(B[-1][h]*M[h][i] for h in range(m))for i in range(m)))
    for j,r in enumerate(B):assert not any(r[m-j:])
    @cache
    def v(t):return tuple(prod(ax[ch][i]for ch in t)for i in range(m))
    ax={}
    layer={()};num=[];status=[]
    for n in range(1,10):
        assert all(order(t)==n for t in layer);num.append(len(layer))
        for t in layer:
            vec=v(t);ax[t]=tuple(dot(row,vec)for row in M)
            for j,row in enumerate(B):
                if n+j<=9:
                    g=prod(range(n+1,n+3+j))
                    assert g*fac(t)*dot(row,vec)==D**(n+j),(name,n,j,t)
        layer=set().union(*(grow(t)for t in layer))
    assert num==[1,1,2,4,9,20,48,115,286] and len(layer)==719
    # Optional second fourteen-row output: multiplication by (I-C)/3 appends a root leaf.
    Y=[D-x for x in c];ww=[B[0][i]*Y[i]for i in range(m)]
    for t in ax:
        n=order(t)
        if n<=8:
            assert prod(range(n+1,n+4))*fac(t)*dot(ww,v(t))==3*D**(n+1)
    tt=();bush=((),)*9
    for i in range(9):tt=(tt,)
    delta=lambda t:Q(prod(range(11,13))*fac(t)*dot(B[0],v(t)),D**10)-1
    print(name,'D',D,'physical clocks',tuple(str(Q(x,D))for x in c))
    print('exact conditions per size',num,'j=0,…,8 true tap rows tested down to sizes 9,…,1; weighted size-ten normalized bush/tall failures:',delta(bush),delta(tt))
    assert delta(bush) and delta(tt)
if __name__=='__main__':
    for name,inside in [('compact',False),('interval',True)]:read(name,inside)
