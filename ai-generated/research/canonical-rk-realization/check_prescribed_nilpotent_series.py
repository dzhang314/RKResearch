"""Exact finite checks of the full-series nilpotent conversion over Z/5^r."""
from math import prod
from check_positive_diagonal_prefix import tree_types

TREES, _ = tree_types(8, False)

def profiles(A, b, mod):
    def act(x):
        return [sum(a*v for a,v in zip(row,x)) % mod for row in A]
    U, W, out = [], [], []
    for ch in TREES:
        v = [prod(U[j][i] for j in ch) % mod for i in range(len(A))]
        W.append(v)
        U.append(act(v))
        out.append(sum(a*v for a,v in zip(b,v)) % mod)
    return W, out

def fixture(A,b,r,short=False):
    mod=5**r; s=len(b); count=[r-int(short and i==0) for i in range(s)]
    ends=[sum(count[:i+1])-1 for i in range(s)]
    ns=sum(count); B=[[0]*ns for _ in range(ns)]; w=[0]*ns
    for i in range(s):
        start=ends[i]-count[i]+1
        for u in range(start,ends[i]+1):
            B[u][u]=5
            if u>start:B[u][u-1]=-5
            for j in range(i):B[u][ends[j]]=A[i][j]
        w[ends[i]]=b[i]
    W,f=profiles(A,b,mod); V,g=profiles(B,w,mod)
    assert (f==g) != short
    if short:return
    joint=[a+c for a,c in zip(W,V)]
    for i in range(s):
        F=[j for j in range(s+ns) if all(v[j]%5==v[i]%5 for v in joint)]
        assert F==[i]+list(range(s+ends[i]-r+1,s+ends[i]+1))
        mask=[1]*(s+ns)
        for j in range(s+ns):
            if j in F:continue
            u=next(v for v in joint if v[i]%5!=v[j]%5)
            inv=pow(prod(u[j]-u[k] for k in F),-1,mod)
            mask=[m*(1-inv*prod(x-u[k] for k in F))%mod for m,x in zip(mask,u)]
        assert mask==[int(j in F) for j in range(s+ns)]
    return len(TREES)

if __name__=='__main__':
    for r in (2,3,4):
        m=5**r; half=pow(2,-1,m); sixth=pow(6,-1,m)
        for name,A,b in (
            ('Euler',[[0]],[1]),
            ('midpoint',[[0,0],[half,0]],[0,1]),
            ('RK4',[[0,0,0,0],[half,0,0,0],[0,half,0,0],[0,0,1,0]],
             [sixth,2*sixth,2*sixth,sixth])):
            n=fixture(A,b,r);fixture(A,b,r,True)
            print(name,r,n,'all matched; shortened block detected; exact class masks verified')
