#!/usr/bin/env python3
"""Generate reviewed sufficient modular flags from the literal DIRK11 tableau."""
import json,sys
from pathlib import Path

m,n,p=331,13,11
J=json.loads(Path(sys.argv[1]).read_text())
A,b,c=(J[k] for k in ('A','b','c'))
assert J['field']==m and J['stages']==n
assert len(A)==len(b)==len(c)==n and all(len(row)==n for row in A)
assert all(0<=v<m for seq in [*A,b,c] for v in seq)
assert A[0][0]==0 and A[1][1]==89 and all(not any(row[i+1:]) for i,row in enumerate(A))
def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))%m
def act(v):return [dot(r,v) for r in A]
def cw(a,b):return [x*y%m for x,y in zip(a,b,strict=True)]
def scalar(d):return [pow(x,d,m) for x in c]
def rref(V):
    B={}
    for v in V:
        v=v[:]
        for i,w in sorted(B.items()):
            if v[i]:v=[(x-v[i]*z)%m for x,z in zip(v,w,strict=True)]
        k=next((i for i,x in enumerate(v) if x),None)
        if k is None:continue
        u=pow(v[k],-1,m)
        v=[x*u%m for x in v]
        for i,w in list(B.items()):
            if w[k]: B[i]=[(x-w[k]*z)%m for x,z in zip(w,v,strict=True)]
        B[k]=v
    return dict(sorted(B.items()))
assert act([1]*n)==c
D=[{}]
for d in range(1,p):
    seeds=[[(d*x-y)%m for x,y in zip(act(scalar(d-1)),scalar(d),strict=True)]]
    seeds += [act(v) for v in D[-1].values()]+[cw(c,v) for v in D[-1].values()]
    for e in range(1,d):
        seeds += [cw(v,w) for v in D[e].values() for w in D[d-e].values()]
    B=rref(seeds)
    assert all([sum(v[i]*w[j] for i,w in B.items())%m for j in range(n)]==v for v in seeds)
    assert all(dot(b,w)==0 for w in B.values())
    D.append(B)
assert all((d+1)*dot(b,scalar(d))%m==1 for d in range(p))
e=((p+1)*dot(b,scalar(p))-1)%m
assert e==125 and e*143%m==1
def arr(x):
    return '#['+', '.join(arr(y) if isinstance(y,list) else str(y) for y in x)+']'
data=[('rows','Array (Array Nat)',A),('weights','Array Nat',b),('clocks','Array Nat',c),
      ('sizes','Array Nat',list(map(len,D))),('pivots','Array (Array Nat)',[list(d) for d in D]),
      ('basisRows','Array (Array (Array Nat))',[list(d.values()) for d in D])]
Path(sys.argv[2]).write_text('\n'.join(f'def {k} : {t} := {arr(v)}\n' for k,t,v in data).rstrip()+'\n')
print('actual flag ranks',list(map(len,D)),'next bush defect',e,'inverse',pow(e,-1,m))
