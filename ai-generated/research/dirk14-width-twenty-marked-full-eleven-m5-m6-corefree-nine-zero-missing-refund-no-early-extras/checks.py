#!/usr/bin/env python3
"""Two exact fixed-grid confluent-moment obstructions."""
import sys
from itertools import permutations,combinations
from math import isqrt
mode=sys.argv[1] if len(sys.argv)>1 else "standard"
assert mode in ("standard","direct")
D=[1,-27,225,-825,1485,-1287,429]

def ev(f,x,p):
    if mode=="direct":
        return sum(v*pow(x,k,p) for k,v in enumerate(f))%p
    a=0
    for v in reversed(f):a=(a*x+v)%p
    return a

def mul(f,g,p):
    h=[0]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):h[i+j]=(h[i+j]+a*b)%p
    return h

def log_derivative(x,nodes,p):
    if mode=="direct":
        f=[1]
        for y in nodes:f=mul(f,[-y,1],p)
        val=ev(f,x,p)
        assert val
        return ev([k*f[k] for k in range(1,len(f))],x,p)*pow(val,-1,p)%p
    return sum(pow((x-y)%p,-1,p) for y in nodes)%p

def roots(p):
    assert all(p%d for d in range(2,isqrt(p)+1))
    a=[r for r in range(p) if ev(D,r,p)==0]
    assert len(a)==6 and 0 not in a and 1 not in a and 429%p
    return a

def det(M,p):
    n=len(M)
    if mode=="direct":
        z=0
        for pi in permutations(range(n)):
            a=(-1)**sum(pi[i]>pi[j] for i in range(n) for j in range(i+1,n))
            for i in range(n):a=a*M[i][pi[i]]%p
            z=(z+a)%p
        return z
    M=[list(row) for row in M];z=1
    for i in range(n):
        j=next((j for j in range(i,n) if M[j][i]%p),None)
        if j is None:return 0
        if j!=i:
            M[j],M[i]=M[i],M[j];z=-z
        a=M[i][i]%p;z=z*a%p
        for j in range(i+1,n):
            c=M[j][i]*pow(a,-1,p)%p
            M[j]=[(u-c*v)%p for u,v in zip(M[j],M[i])]
    return z%p

for p,expected in [(1237,204),(2591,1110)]:
    r=roots(p);prod=1;count=0
    for t in permutations(r,4):
        vals=[]
        for i in range(2):
            x=t[i]
            nodes=[t[3]]+[y for j,y in enumerate(t[:3]) if j!=i for _ in range(2)]
            val=(x-t[3])*(2*pow(x,-1,p)+log_derivative(x,nodes,p))%p
            vals.append(val)
        diff=(vals[0]-vals[1])%p
        assert diff
        prod=prod*diff%p;count+=1
    assert count==360 and prod==expected
    print(f"Early confluent constant ratio: p={p}, roles={count}, product={prod}.")

for p,expected in [(1237,(500,165,117)),(1361,(8,48,422))]:
    r=roots(p);prod=[1,1,1];count=0
    for ts in combinations(r,4):
        Z=[(2*pow(x,-1,p)+log_derivative(x,[y for y in ts if y!=x for _ in range(2)],p))%p for x in ts]
        M=[[z,z*x%p,z*x*x%p,-1%p,-x%p] for z,x in zip(Z,ts)]
        n=[((-1)**j*det([row[:j]+row[j+1:] for row in M],p))%p for j in range(5)]
        assert all(sum(a*b for a,b in zip(row,n))%p==0 for row in M)
        p0,p1,p2,q0,q1=n
        r0=(q0-p1)%p;r1=(q1-2*p2)%p
        res=(p0*r1*r1-p1*r0*r1+p2*r0*r0)%p
        vals=(p2,r1,res)
        assert all(vals)
        prod=[a*b%p for a,b in zip(prod,vals)];count+=1
    assert count==15 and tuple(prod)==expected
    print(f"Gap confluent affine ratio: p={p}, roles={count}, products={tuple(prod)}.")
