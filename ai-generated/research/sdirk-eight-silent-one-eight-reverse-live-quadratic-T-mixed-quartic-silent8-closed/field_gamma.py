"""Exact field arithmetic in Q(v,u)[gamma], with v^2=2 and the fixed gap cubic."""
from arith_norm import *
from residue_tools import mod
from collections import defaultdict

F=fmpq_mpoly_ctx.get(('v','u','g'),ordering='lex')
vf,uf,gf=F.gens()
V2=vf*vf-2;U3=uf**3-4*uf*uf-uf+2
f1=F.constant(1)

def redf(a):
    return (a%V2)%U3
def mul(a,b):
    return redf(a*b)
def power(a,n):
    q=f1
    while n:
        if n&1:q=mul(q,a)
        n>>=1
        if n:a=mul(a,a)
    return q
def liftf(A):
    return F.from_dict({e:v for e,v in A.to_dict().items()})
def tofield(A):
    assert A.degrees()[3:]==(0,0)
    return F.from_dict({(i,j,k):Q(z)/(2**i) for (i,j,k,_,_),z in A.to_dict().items()})
def top(A,n):
    return F.from_dict({e:q for e,q in A.to_dict().items() if e[2]<n})
def rev(A,n):
    D={(i,j,n-k):q for (i,j,k),q in A.to_dict().items()}
    assert all(k>=0 for _,_,k in D)
    return F.from_dict(D)
def mm(A,B,degree_check=True,logs=False):
    if not A:return A
    n,m=A.degrees()[2],B.degrees()[2]
    if n<m:return None
    b=rev(B,m)
    assert top(b,1)==1
    k=n-m+1
    h=f1;j=1
    while j<k:
        j=min(j*2,k)
        h=top(mul(h,2-top(mul(b,h),j)),j)
        if logs:print('inverse leading series order',j,'/',k,flush=True)
    x=rev(top(mul(top(rev(A,n),k),h),k),k-1)
    return x if mul(x,B)==A else None
def monic(A):
    n=A.degrees()[2]
    a=C.from_dict({(i,j,0,0,0):q*(2**i) for (i,j,k),q in A.to_dict().items() if k==n})
    q=tofield(inv_constant(a))
    R=mul(A,q)
    assert top(rev(R,n),1)==1
    return R
def fp(A,p,t0,u0):
    q=[0]*(A.degrees()[2]+1)
    v0=2*t0%p
    for (i,j,k),x in A.to_dict().items():
        q[k]=(q[k]+mod(Q(x),p)*pow(v0,i,p)*pow(u0,j,p))%p
    return nmod_poly(q,p)
