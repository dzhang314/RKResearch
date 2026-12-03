"""Separate literal primal-X adjoint and physical tree preparation."""
from build import A,b,xx,X,T,B,nu,la,L,ab,z,o,r,tap,eq,dot,old,cb,K3,H,K,J,integ,tmark,e
from itertools import product
Ab=[u[:]for u in A]
Ab[-1][old]+=tap
Ab[-1][-1]-=tap
def right(a,m):return [dot(a,w)for w in zip(*m,strict=True)]
def add(a,b,t=o):return [v+t*w for v,w in zip(a,b,strict=True)]
C=lambda a:[x*y for x,y in zip(xx,a,strict=True)]
theta=la[8]*tap
V=[add(right([w*x**j for w,x in zip(la,xx,strict=True)],B),nu,r**j)for j in range(5)]
def cont(f,w):
    for x in reversed(w):f=J(f)if x=="B"else [K(0)]+f
    return integ(f)
count=0
for d in range(1,6):
    F=[[K(0)]*j+K3 for j in range(8-d)]if d<5 else H
    for w in ("".join(a)+"B"for a in product("BC",repeat=d-1)):
        k=w.index("B"); a=V[k][:]
        if w.count("B")>1:
            s=w[k+1:];j=s.index("B")
            for _ in range(j):a=C(a)
            a=add(right(a,B),nu,-theta*r**j)
            for x in s[j+1:]:a=right(a,B)if x=="B"else C(a)
        for f in F:
            eq(dot(a,[e(f,x)for x in xx]),cb(cont(f,w)))
            count+=1
assert count==103
N=right(nu,B)
for j in range(5):
    f=[e([K(0)]*j+K3,x)for x in xx]
    eq(dot(nu,f),z)
    count+=1
    if j<4:
        eq(dot(N,f),z)
        count+=1
for h in H:
    f=[e(h,x)for x in xx]
    eq(dot(right(N,B),f),z)
    eq(dot(right([x*y for x,y in zip(nu,T,strict=True)],B),f),z)
    count+=2
assert count==116
print("All 103 original primal words and 13 genuine rough protection reads enclosed")
