#!/usr/bin/env python3
"""Exact fourth-row signed quadratics in the diagonal-second, exceptional-third case."""
from fractions import Fraction as F
from itertools import permutations
from math import comb, isqrt, lcm, prod
from sys import argv
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
D6=(1,-27,225,-825,1485,-1287,429)
assert tuple(sum((-1)**j*comb(k,j)*D6[k] for k in range(j,7)) for j in range(7))==D6
def raw(a):return F(a) if direct else a%p
def red(a):
    a=F(a)
    assert a.denominator%p
    return a.numerator*pow(a.denominator,-1,p)%p
def di(a,b):
    assert red(b)
    return F(a)/F(b) if direct else a*pow(b%p,-1,p)%p
def sf(a,b):return tuple(raw(v*b) for v in a)
def ad(*ps):
    return tuple(raw(sum(f[i] for f in ps if i<len(f))) for i in range(max(map(len,ps),default=0)))
def mo(a,b):
    ps=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):ps[i+j]=raw(ps[i+j]+u*v)
    return tuple(ps)
def pr(*ps):
    r=(raw(1),)
    for q in ps:r=mo(r,q)
    return r
def ip(ts,vs,x):
    return raw(sum(v*prod(di(x-w,t-w) for w in ts if w!=t) for t,v in zip(ts,vs)))
def row(nodes,rhs):
    if not direct:
        return [ad(*(sf(v,di(h,t*prod(t-y for y in nodes if y!=t))) for h,v in zip(
            pr(*[(-y,1) for y in nodes if y!=t]),rhs))) for t in nodes]
    n=len(nodes)
    A=[[t**k for t in nodes] for k in range(1,n+1)]
    B=list(rhs)
    for j in range(n):
        i=next(i for i in range(j,n) if red(A[i][j]))
        A[i],A[j],B[i],B[j]=A[j],A[i],B[j],B[i]
        inv=di(1,A[j][j])
        A[j]=[x*inv for x in A[j]]
        B[j]=sf(B[j],inv)
        for k in range(n):
            if k==j:continue
            v=A[k][j]
            A[k]=[x-v*y for x,y in zip(A[k],A[j])]
            B[k]=ad(B[k],sf(B[j],-v))
    assert A==[[int(i==j) for j in range(n)] for i in range(n)]
    return B
def det_mod(A):
    A=[list(v) for v in A];v=1
    for j in range(len(A)):
        i=next((i for i in range(j,len(A)) if A[i][j]%p),None)
        if i is None:return 0
        if i!=j:A[i],A[j],v=A[j],A[i],-v
        v=v*A[j][j]%p
        for i in range(j+1,len(A)):
            k=di(A[i][j],A[j][j])
            A[i]=[(a-k*b)%p for a,b in zip(A[i],A[j])]
    return v%p
def det_exact(A):
    ds=[lcm(*(F(t).denominator for t in r)) for r in A]
    B=[[int(F(t)*d) for t in r] for d,r in zip(ds,A)]
    n=len(B)
    v=[1]+[0]*((1<<n)-1)
    for mask in range(1,1<<n):
        k=mask.bit_count()-1
        inds=[i for i in range(n) if mask>>i&1]
        v[mask]=sum((-1)**(k-pos)*B[k][i]*v[mask^(1<<i)] for pos,i in enumerate(inds))
    return F(v[-1],prod(ds))
def calc(a,b,c,r):
    A,B=di(a**3,6),di(b**3,6)
    D=di(c*c*((a+b)*c-3*a*b),6*(3*c-2*a-2*b))
    assert red(D) and red(D-di(c**3,6))
    T=row((a,b,c),[(di(c*c,2),),(raw(di(c**3,3)+D),),(raw(di(c**4,4)+di(3*c*D,2)),)])
    assert red(T[-1][0]-di(c,4))==0
    Lc=di(sum(t**4*f[0] for t,f in zip((a,b,c),T))-di(c**5,5),D)
    Kc=di(sum(t*v*f[0] for t,v,f in zip((a,b,c),(A,B,D),T)),D)
    lr=ip((a,b,c),(di(9*a*a,5),di(9*b*b,5),Lc),r)
    kr=ip((a,b,c),(di(a*a,2),di(b*b,2),Kc),r)
    U=row((a,b,c,r),[(di(r*r,2),),(di(r**3,3),1),(di(r**4,4),di(3*r,2)),(di(r**5,5),lr)])
    P=ad(*(sf(s,v) for s,v in zip(U,(A,B,D))), (0,)+U[-1], (0,-di(r,2)))
    Q=ad(*(sf(s,v*t) for s,v,t in zip(U,(A,B,D),(a,b,c))), sf((0,)+U[-1],r),(0,-kr))
    assert len(P)==len(Q)==3 and red(P[-1]) and red(Q[-1])
    syl=((0,)+P,P+(0,),(0,)+Q,Q+(0,))
    n=red(det_exact(syl) if direct else det_mod(syl))
    assert n
    return (red(D),red(P[-1]),red(Q[-1]),n)
def at(cs,x,p):
    v=0
    for c in cs[::-1]:v=(v*x+c)%p
    return v
for p in (1237,202751,202987):
    assert all(p%i for i in range(2,isqrt(p)+1)) and p>13 and 429%p
    roots=tuple(t for t in range(p) if at(D6,t,p)==0)
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert tuple(red(429*t) for t in pr(*[(-a,1) for a in roots]))==tuple(t%p for t in D6)
    rows=[calc(*map(raw,ns)) for ns in permutations(roots,4)]
    assert len(rows)==360
    print(p,"360 ordered pure quads; exceptional cubic, two leading and resultant products",
          *(prod(ts)%p for ts in zip(*rows)))
