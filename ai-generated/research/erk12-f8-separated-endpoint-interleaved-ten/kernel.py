"""Actual five-path chronological equations for the active separate endpoint."""
from itertools import combinations
from math import prod

def dot(u,v,z): return sum((a*b for a,b in zip(u,v)),z)
def ev(p,x,z):
    t=z
    for q in p[::-1]: t=t*x+q
    return t
def mul(p,q,z):
    r=[z]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q): r[i+j]+=x*y
    return r
def nodal(nodes,Q):
    p=[Q(1)]
    for x in nodes: p=mul(p,[-x,Q(1)],Q(0))
    return p
def integ(p,Q): return sum((x/(i+1) for i,x in enumerate(p)),Q(0))
def cards(x,Q,G):
    P=[nodal(x[:i]+x[i+1:],Q) for i in range(len(x))]
    out=[]
    for p,u in zip(P,x):
        v=ev(p,u,Q(0)); G(v)
        out.append([q/v for q in p])
    return out
def linterp(x,v,Q,G):
    return [dot(p,v,Q(0)) for p in zip(*cards(x,Q,G))]
def solve(rows,rhs,Q,G):
    a=[list(p)+[v] for p,v in zip(rows,rhs)]
    n=len(a)
    assert all(len(x)==n+1 for x in a)
    for i in range(n):
        j=max(range(i,n),key=lambda j:float(abs(getattr(a[j][i],"value",a[j][i]))))
        a[i],a[j]=a[j],a[i]
        t=a[i][i];G(t)
        a[i]=[x/t for x in a[i]]
        for j in range(i+1,n):
            t=a[j][i]
            a[j]=[y-t*x for x,y in zip(a[i],a[j])]
    v=[]
    for i in range(n-1,-1,-1): v=[a[i][-1]-dot(a[i][i+1:-1],v,Q(0))]+v
    return v

def mesh(x,Q,G):
    O,Z=Q(1),Q(0)
    a,u,S,T,H=Q(1,3),Q(1,2),Q(13,20),Q(43,100),Q(21,25)
    sites=[Z,O,a,a*u,S,T,H,x]
    V=nodal(sites,Q)
    m=[integ([Z]*j+V,Q) for j in range(4)]
    p,q=solve([[m[1],-m[0]],[m[2],-m[1]]],m[2:],Q,G)
    W=[q,-p,O]
    bare=lambda k:integ(mul(nodal(sites[:k]+sites[k+1:],Q),W,Z),Q)
    gs,gt=bare(4),bare(5)
    s,t=S/a,T/a
    rho=t*(4*s*t-6*s-3*t*t+4*t)/(s*s*(s-2))
    return gs-rho*gt,(a,u,S,T,H,W)
