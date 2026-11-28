"""Padded finite polynomial norm by exact samples and balanced Lagrange."""
from flint import nmod_poly
from functools import lru_cache
from time import monotonic

@lru_cache(maxsize=1)
def interp_tree(d,p):
    X=nmod_poly([0,1],p)
    # Nodes are all constants 0,...,d; p>d, so all weights are units.
    facts=[1]
    for k in range(1,d+1):facts.append(int(facts[-1]*k%p))
    scale=[pow(((-1)**(d-j))*facts[j]*facts[d-j],-1,p) for j in range(d+1)]
    E={}
    def tree(l,r):
        if r==l+1:q=X-l
        else:
            m=(l+r)//2
            q=tree(l,m)*tree(m,r)
        E[l,r]=q
        return q
    tree(0,d+1)
    return scale,E

def recover(P,p):
    d=len(P)-1
    scale,E=interp_tree(d,p)
    def go(l,r):
        if r==l+1:return nmod_poly([(P[l]*scale[l])%p],p)
        m=(l+r)//2
        return go(l,m)*E[m,r]+go(m,r)*E[l,m]
    return go(0,d+1)

def polys(A,p,u,r,g):
    X=[[0]*(g+1) for _ in range(r+1)]
    for (i,j,k),q in A.items():
        X[i][j]=(X[i][j]+q*(u if k else 1))%p
    return [nmod_poly(a,p) for a in X]

def padded(a,b,u,v,m,n,p):
    if u<0 or v<0 or (u<m and v<n):return 0
    R=int(a.resultant(b))
    if u<m:return R*(-1)**((m-u)*n)*pow(int(b[v]),m-u,p)%p
    if v<n:return R*pow(int(a[u]),n-v,p)%p
    return R

def fast_resultant(A,B,p,m,n,d):
    S=[]
    assert p>d
    for x in range(d+1):
        a=nmod_poly([q(x) for q in A],p)
        b=nmod_poly([q(x) for q in B],p)
        S.append(padded(a,b,a.degree(),b.degree(),m,n,p))
    return recover(S,p)
