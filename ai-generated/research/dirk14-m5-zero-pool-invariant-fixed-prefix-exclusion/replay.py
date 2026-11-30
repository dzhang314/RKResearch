#!/usr/bin/env python3
"""Fixed-grid invariant prefix determinants; integer and modular paths."""
from itertools import combinations
from math import isqrt
try:
    from flint import nmod_mat,nmod_poly
except ImportError:
    nmod_mat=nmod_poly=None

D=(1,-27,225,-825,1485,-1287,429)
DEN=60
EXPECTED={1237:(1081,330),1361:(663,477),
          202751:(151411,73438),202987:(15831,78163)}

def horner(f,y):
    z=0
    for c in reversed(f):z=z*y+c
    return z
def mul_linear(f,k):
    r=[0]*(len(f)+1)
    for i,c in enumerate(f):
        r[i]-=k*c
        r[i+1]+=c
    return r
def hull(S):
    f=[0,1]
    for r in S:f=mul_linear(f,r)
    return f
def primitive_numer(f,y,p):
    z=[0]+[c*(DEN//(i+1)) for i,c in enumerate(f)]
    assert all(DEN%(i+1)==0 for i in range(len(f)))
    n=horner(z,y)
    M=sum((c%p)*pow(y,i+1,p)*pow(i+1,-1,p) for i,c in enumerate(f))%p
    assert n%p==DEN*M%p
    if nmod_poly is not None:assert int(nmod_poly(z,p)(y))==n%p
    return n,M
def bareiss(A):
    a=[r[:] for r in A]
    n=len(a);sgn=prev=1
    for i in range(n-1):
        j=next((j for j in range(i,n) if a[j][i]),None)
        if j is None:return 0
        if j!=i:
            a[j],a[i]=a[i],a[j];sgn=-sgn
        v=a[i][i]
        for j in range(i+1,n):
            for k in range(i+1,n):
                t=a[j][k]*v-a[j][i]*a[i][k]
                assert t%prev==0
                a[j][k]=t//prev
            a[j][i]=0
        prev=v
    return sgn*a[-1][-1]
def det3_mod(A,p):
    a,b,c=A
    return (a[0]*(b[1]*c[2]-b[2]*c[1])
          - a[1]*(b[0]*c[2]-b[2]*c[0])
          + a[2]*(b[0]*c[1]-b[1]*c[0]))%p
def run(p,want):
    assert p>DEN and all(p%k for k in range(2,isqrt(p)+1))
    roots=tuple(r for r in range(p) if not horner(D,r)%p)
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert all((1-r)%p in roots for r in roots)
    z=[429]
    for r in roots:z=mul_linear(z,r)
    assert [d%p for d in z]==[d%p for d in D]
    x1=x2=1;cnt1=cnt2=0
    for S in combinations(roots,3):
        f=hull(S);g=[0]+f
        A=[];B=[]
        for y in S:
            h,j=primitive_numer(f,y,p)
            k,l=primitive_numer(g,y,p)
            A.append([h,y*h,k])
            B.append([j,y*j%p,l])
        d=det3_mod(B,p)
        assert d and bareiss(A)%p==pow(DEN,3,p)*d%p
        if nmod_mat is not None:assert int(nmod_mat(B,p).det())==d
        x1=x1*d%p;cnt1+=1
    for S in combinations(roots,4):
        f=hull(S)
        for y in S:
            h,j=primitive_numer(f,y,p)
            assert j
            x2=x2*j%p;cnt2+=1
    assert (cnt1,cnt2)==(20,60) and (x1,x2)==want
    print(f"{p}: 20 active-zero triple determinants product {x1}; "
          f"60 repeated-clock primitive guards product {x2}.")
if __name__=="__main__":
    for p,want in EXPECTED.items():run(p,want)
    print("Exact integral Horner and integer Bareiss agree with modular arithmetic"
          + (" and FLINT." if nmod_mat is not None else "."))
