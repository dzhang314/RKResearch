#!/usr/bin/env python3
"""Independent exact literal rooted-tree replay for the 13-stage F331 tableau.

The catalogue enumerates multisets of children by a nondecreasing type
index; build.py's separate catalogue instead uses binary graft layers.
"""
from functools import lru_cache
from pathlib import Path
import json
from math import isqrt
R=json.loads(Path(__file__).with_name('tableau.json').read_text())
p=R['field'];s=R['stages']; A=R['A']; b=R['b']; c=R['c']
assert p==331 and all(p%i for i in range(2,1+isqrt(p))) and s==13
assert len(A)==len(b)==len(c)==s and all(len(row)==s for row in A)
assert all(0<=x<p for row in A for x in row) and all(0<=x<p for x in b+c)
assert all(A[i][j]==0 for i in range(s) for j in range(i+1,s))
assert c==[sum(row)%p for row in A]
diag=[A[i][i] for i in range(s)]; assert any(diag) and len(set(diag))>1
def child_multisets(known,need,start=0,prefix=()):
    if need==0:
        yield prefix
    else:
        for j in range(start,len(known)):
            d,ch=known[j]
            if d>need:break
            yield from child_multisets(known,need-d,j,prefix+(ch,))
layers=[[],[()]]
known=[(1,())]
for n in range(2,13):
    tr=list(child_multisets(known,n-1))
    assert len(set(tr))==len(tr)
    layers.append(tr)
    known.extend((n,t) for t in tr)
counts=list(map(len,layers[1:]))
assert counts==[1,1,2,4,9,20,48,115,286,719,1842,4766]

@lru_cache(None)
def eval_tree(t):
    deg=1; gamma=1; v=[1]*s
    for ch in t:
        n,d,u=eval_tree(ch);deg+=n;gamma=gamma*d%p
        Au=[sum(a*x for a,x in zip(row,u))%p for row in A]
        v=[a*x%p for a,x in zip(v,Au)]
    return deg,deg*gamma%p,tuple(v)
for d in range(1,12):
    for t in layers[d]:
        e,g,v=eval_tree(t)
        assert e==d and (g*sum(x*y for x,y in zip(b,v))-1)%p==0, (d,t)
s12=((),)*11
d,fg,phi=eval_tree(s12)
delta=(fg*sum(v*w for v,w in zip(phi,b))-1)%p
assert d==12 and delta==125
assert (12*sum(w*pow(x,11,p) for x,w in zip(c,b))-1)%p==delta
unit=pow(delta,-1,p)
assert (unit*delta)%p==1
print('F331 literal triangular tableau; diagonal',diag)
print('Independent rooted counts',counts[:11],'; total',sum(counts[:11]))
print('Order-12 star factorial-scaled defect',delta,'unit inverse',unit)
