#!/usr/bin/env python3
"""Genuine low-order nonsparse three-port tableau; explicitly not order ten."""
from functools import lru_cache
from math import isqrt
from pathlib import Path
from runpy import run_path

assert __debug__
base=Path(__file__).resolve().parent
head=run_path(str(base/"sdirk16-triple-port.py"))
head["triple"].setup()
from witness import (Ball,card,dot,factorial,forward,hull,integ,matmul,matvec,
                     peval,powers,powers0,prod,replay_root,shift,transpose,trees)

d,v,w,p,G,_,_=replay_root(head["packet"]/"root.json")
zero,one=Ball.fromval(0),Ball.fromval(1)
assert G.lo>0
ports=[1-G*x for x in (v,w,p)]
P=hull(ports)
moments=[integ(P,j)/G**j for j in range(7)]
def M(f):
    assert len(f)<=len(moments)
    return dot(moments,f)
def sep(x):
    assert not x.contains0()
    return x

r=isqrt(2*Ball.unit**2)
assert r*r<2*Ball.unit**2<(r+1)*(r+1)
a,b=2-Ball(r,r+1),2+Ball(r,r+1)
first=[one,a,2*one,zero,b]
B5=hull(first)
T=M([zero]+B5)/sep(M(B5))
labels=first+[T]+[p/G for p in ports]
Y=[G*x for x in labels]
for j,x in enumerate(Y):
    for y in Y[:j]:sep(x-y)
assert integ(hull(Y)).contains0()
W=[sep(integ(card(Y,i)))for i in range(9)]
assert all((dot(W,[y**j for y in Y])-one/(j+1)).contains0()for j in range(10))

sites=[0,1,2]+list(range(9))
x=[labels[i] for i in sites]
weights=[W[i]/2 if i<3 else W[i] for i in sites]
n=len(x)
assert n==12
L=[[one if i==j else x[i]-1 if j==0 and i>0 else zero
    for j in range(n)]for i in range(n)]
assert all((sum(row)-c).contains0()for row,c in zip(L,x))
g=[s-c*c/2 for s,c in zip(matvec(L,x),x)]
assert (g[0]-one/2).contains0() and g[1].contains0() and (g[2]-one).contains0()
assert (g[0]+g[3]-one).contains0()
sq=dot(weights,[(G*G*z)**2 for z in g])
assert sq.lo>0

_,A6,D4,_=forward(3*one/5,d,v,w,True)
jp=hull([zero,v,v,w,w])
pir=[(i+1)*u for i,u in enumerate(jp[1:])]
z0=sep(peval(pir,p))
pr=[u/z0 for u in pir]
old_col=matvec(transpose(D4),powers(p,4))
new_row=matvec(transpose(D4),[shift(powers0(p,j),p)for j in range(4)])
F=[row+[zero]for row in A6]+[new_row+[one]]
D7=[[(D4[j][k] if j<4 else zero)-pr[j]*old_col[k] for k in range(6)]+[pr[j]]
    for j in range(5)]
for i,y in ((4,v),(5,w),(6,p)):
    e=matvec(transpose(D7),powers(y,5))
    m=matvec(transpose(D7),[shift(powers0(y,j),y) for j in range(5)])
    assert all((z-(one if i==j else zero)).contains0()for j,z in enumerate(e))
    assert all((z-(F[i][j] if i!=j else zero)).contains0()for j,z in enumerate(m))

B=[[weights[n-1-j]/weights[n-1-i]*L[n-1-j][n-1-i]
    for j in range(n)] for i in range(n)]
forwardClocks=[1/G-k for k in x[::-1]]
Ex=[powers(k,5)for k in forwardClocks]
EJ=[[k**(j+1)/(j+1)for j in range(5)]for k in forwardClocks]
C=matmul([[a-b for a,b in zip(s,t)]for s,t in zip(EJ,matmul(B,Ex))],D7)
Av=[row+[zero]*n for row in F]+[s+t for s,t in zip(C,B)]
bv=[zero]*7+weights[::-1]
target={4:9,5:8,6:7}
for i,j in target.items():
    assert all((Av[i][k]-Av[j][k]).contains0()
               for k in range(len(Av)) if k not in (i,j))
    assert not Av[i][j].bound() and Av[j][i].contains0()
keep=[*range(7),*range(10,len(Av))]
A=[[(Av[i][j]+(Av[i][target[j]] if j in target else zero))*G
    for j in keep]for i in keep]
b=[bv[j]+(bv[target[j]] if j in target else zero)for j in keep]
assert len(A)==16
for i,row in enumerate(A):
    assert (row[i]-G).contains0() and all(not y.bound() for y in row[i+1:])
    row[i]=G
c=matvec(A,[one]*16)
d=[x-y*y/2 for x,y in zip(matvec(A,c),c)]
assert all(not w.bound() or x.contains0() for w,x in zip(b,d))
assert (dot(b,c)-one/2).contains0()
assert dot(b,[x*x for x in d]).contains0()

@lru_cache(None)
def weight(t):
    if not t:return [one]*16
    return [prod(col)for col in zip(*(matvec(A,weight(k))for k in t))]
cts=[]
for n in range(1,8):
    bad=0
    for t in trees(n):
        if not (dot(b,weight(t))-one/factorial(t)).contains0():
            bad+=1
    cts.append((len(trees(n)),bad))
print("Actual rooted order rows and separated failures:",cts)
assert cts[:6]==[(1,0),(1,0),(2,0),(4,0),(9,0),(20,0)]
assert cts[6]==(48,18)
print("Nonzero reverse squared-defect interval in 1e-12 units:",head["enclose"](sq,12))
