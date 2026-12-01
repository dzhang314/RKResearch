"""Independent rational leaf-graft check of all low forward source spans."""
from fractions import Fraction as F
from functools import cache
from math import prod
from pathlib import Path
from os import environ
from hashlib import sha256
import json
R=Path(environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
file=R/'erk-continuous-five-eight'/'prefix.json'
assert sha256(file.read_bytes()).hexdigest()=='85fbafc9838442945fef8129d1899921b1f0f82a044c255f870061f7cda87f5c'
data=json.loads(file.read_text())
A,D=([[F(q)for q in r]for r in data[key]]for key in ('A','Pi'))
assert list(map(len,A))==list(range(8)) and len(D)==5 and all(len(r)==8 for r in D)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def I1(f):return sum(x/(i+1)for i,x in enumerate(f))

@cache
def sz(t):return 1+sum(map(sz,t))
@cache
def tf(t):return sz(t)*prod(map(tf,t))
@cache
def graft(t):
    return {tuple(sorted((*t,())))}|{tuple(sorted((*t[:j],q,*t[j+1:])))for j,v in enumerate(t)for q in graft(v)}
@cache
def value(t):return tuple(dot(r,phi(t))for r in A)
@cache
def phi(t):
    return tuple(prod(z)for z in zip(*[value(v)for v in t],strict=True))if t else (F(1),)*8
def h(t):
    m=sz(t)
    return [dot(r,phi(t))-F(m,tf(t))*int(i==m-1)
            for i,r in enumerate(D+[[F(0)]*8]*3)]
def rank(V):
    M={}
    for r in V:
        r=list(r)
        for j in range(len(r)):
            x=r[j]
            if not x:continue
            if j not in M:M[j]=[v/x for v in r];break
            r=[a-x*b for a,b in zip(r,M[j],strict=True)]
    return len(M)
def wrap(t,k):
    return tuple(sorted((t,)+ ((),)*k))
def run():
    assert [I1(u)for u in zip(*D,strict=True)]==A[-1]+[0]
    assert D[0]==[1,0,0,0,0,0,0,0]
    assert [sum(v)for v in zip(*D,strict=True)]==[0,0,0,0,0,0,0,1]
    layer={()};shapes={}
    for k in range(1,9):
        shapes[k]=layer
        if k<=5:assert all(not any(h(t))for t in layer)
        layer={w for t in layer for w in graft(t)}
    assert list(map(len,shapes.values()))==[1,1,2,4,9,20,48,115]
    H=[h(t)for t in sorted(shapes[6])]
    U=[h(t)for t in sorted(shapes[7])if all(sz(u)<=5 for u in t)]
    B=[h(((),)*7)]
    assert [len(H),len(U),len(B)]==[20,28,1]
    assert all(v[0]==0 and sum(v)==0 for v in H+U+B)
    assert [rank(H),rank(H+U),rank(H+U+B)]==[4,5,6]
    assert any(I1(v) for v in H)
    for t in shapes[6]:
        assert all(sum(h(wrap(t,j)))==I1(h(t))for j in (0,1))
        assert (sz(wrap(wrap(t,0),3)),sz(wrap(wrap(t,1),3)))==(11,12)
        for j in range(4):
            # Clocked actual quadratic-defect power: X^j L{1,X} and X^j{1,X,X²}.
            assert all(sz(wrap(wrap(t,j),n))==8+j+n<=12 for n in (0,1))
            assert all(sz(wrap(t,j+n))==7+j+n<=12 for n in (0,1,2))
    print('forward leaf-graft actual ranks: U6=4, U6 plus 28 nonunary U7=5, add the size8 bush=6')
    print('17 dense-five rooted profiles; actual endpoint and nonzero I1(U6) confirmed')
    print('all 20 literal size6 hosts: both larger source traces, and every clocked-defect tree size verified')
    print('PASS: exact forward source hypotheses, not a numerical residual argument')
if __name__=='__main__':run()
