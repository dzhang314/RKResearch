#!/usr/bin/env python3
"""Ordinary order eight with nonzero mean and no length-three kernel."""
from functools import lru_cache
from pathlib import Path
from runpy import run_path

assert __debug__
base=Path(__file__).resolve().parent
seal=run_path(str(base/"sdirk16-triple-port.py"))
seal["triple"].setup()
from witness import (Ball,replay_root,hull,integ,peval,matvec,inverse,dot,forward,matmul,transpose,powers0,powers,shift,prod,trees,factorial)

de,v,w,p,G,_,_=replay_root(seal["packet"]/"root.json")
zero,one=Ball.fromval(0),Ball.fromval(1)
ports=[1-G*x for x in (v,w,p)]
P=hull(ports)
moments=[integ(P,j)/G**j for j in range(7)]
def M(f):
    assert len(f)<=len(moments)
    return sum(x*y for x,y in zip(moments,f))
def sep(x):
    assert not x.contains0()
    return x

six=[one,zero,4*one,2*one,3*one]
B5=hull(six)
T=M([zero]+B5)/sep(M(B5))
six.append(T)
sites=[0,1,2,3,0,1,2,4,5,6,7,8]
labels=six+[x/G for x in ports]
physical=[G*x for x in labels]
for j,x in enumerate(physical):
    for y in physical[:j]:sep(x-y)
B9=hull(physical)
assert integ(B9).contains0()
W=[]
for i,x in enumerate(physical):
    C=hull(physical[:i]+physical[i+1:])
    W.append(sep(integ(C)/sep(peval(C,x))))
assert all((sum(w*x**j for w,x in zip(W,physical))-one/(j+1)).contains0()
           for j in range(10))
D=[sep(M(hull(six[:i]+six[i+1:])))for i in range(6)]
lam=sep(D[3]/5)
U=[lam/d for d in D]

x=[labels[i]for i in sites]
old=[one/2,-one,-one]
g=old+[one/5]+[2*U[j]-old[j] for j in (0,1,2)]+[U[4],U[5]]+[zero]*3
h=[(3-xi)*gi/2 for xi,gi in zip(x,g)]
d=[(3+xi)*gi/3 for xi,gi in zip(x,g)]
L=[
 [one]+[zero]*11,
 [-one,one]+[zero]*10,
 [3*one,zero,one]+[zero]*9,
 [3*one/5,one/2,-one/10,one]+[zero]*8,
]
basis=[[one]*4,x[:4],[v*v for v in x[:4]],g[:4]]
det=seal["det"]
sep(det(basis))
solve=inverse(basis)
for i in range(4,12):
    xi=x[i]
    c=[xi-one,g[i]+xi*xi/2-xi,d[i]+xi**3/3-xi*xi,h[i]-g[i]]
    taps=matvec(solve,c)
    L.append(taps+[zero]*(i-4)+[one]+[zero]*(11-i))
assert all((sum(row)-xi).contains0()for row,xi in zip(L,x))
assert all((t-xi*xi/2-gi).contains0()for t,xi,gi in zip(matvec(L,x),x,g))
assert all((t-xi**3/3-di).contains0()for t,xi,di in zip(matvec(L,[u*u for u in x]),x,d))
assert all((t-hi).contains0()for t,hi in zip(matvec(L,g),h))
assert all(not L[i][j].bound()for j in range(9,12)for i in range(12)if i!=j)
def mean(v):
    return [(v[i]+v[i+4])/2 for i in range(3)]+[v[i]for i in (3,7,8)]
assert all((u-v).contains0()for u,v in zip(U,mean(g)))
sep(U[0]); sep(U[1]); sep(U[0]*U[1]*(six[1]-six[0]))
q=[v*peval(P,G*x)for v,x in zip(W[:6],six)]
assert all(sum(v*t**j*u for v,t,u in zip(q,six,U)).contains0()for j in range(5))

# The stronger four-dimensional zero-model assertion does not hold here.
Xg=[t*v for t,v in zip(x,g)]
X2g=[t*v for t,v in zip(x,Xg)]
LXg=matvec(L,Xg)
e3=[v-t**4/4 for t,v in zip(x,matvec(L,[u**3 for u in x]))]
ix=(2,4,5,6,8)
value=sep(det([[u[i]for u in (g,Xg,X2g,LXg,e3)]for i in ix]))
es=seal["enclose"](value,8)
assert es==(-265366731871,-265366731870)
print("Nonzero constant-cardinal mean with no length-three mean kernel.")
print("Five-dimensional length-four zero-model obstruction:",ix,es,"in 1e-8 units.")
weights=[W[i]/2 if i<3 else W[i]for i in sites]
n=len(sites)
_,A6,D4,_=forward(3*one/5,de,v,w,True)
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
failures=[]
for n in range(1,10):
    bad=0
    for t in trees(n):
        remainder=dot(b,weight(t))-one/factorial(t)
        if not remainder.contains0():
            bad+=1
            failures.append((t,remainder))
    cts.append((len(trees(n)),bad))
print("Actual rooted order rows and separated failures:",cts)
assert cts==[(1,0),(1,0),(2,0),(4,0),(9,0),(20,0),(48,0),(115,0),(286,117)]
tree,rem=max(failures,key=lambda item:min(abs(item[1].lo),abs(item[1].hi)))
print("Order-nine witness tree, residual interval in 1e-12 units:",
      tree,seal["enclose"](rem,12))
