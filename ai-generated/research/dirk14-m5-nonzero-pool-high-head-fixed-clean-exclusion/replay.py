#!/usr/bin/env python3
"""Fixed terminal-only quartic matrix: separate integer and modular paths."""
from itertools import permutations
from math import comb,isqrt
try:
    from flint import nmod_mat,nmod_poly
except ImportError:
    nmod_mat=nmod_poly=None

D=(1,-27,225,-825,1485,-1287,429)
DEN=840
EXPECT={1237:(1160,1205),1361:(520,1192),
        202751:(156184,69227),202987:(180154,195793)}

def horner(f,x):
    v=0
    for c in reversed(f):v=v*x+c
    return v
def legendre(n):
    return [(-1)**(n+k)*comb(n,k)*comb(n+k,k) for k in range(n+1)]
L7=legendre(7)
H=[x+y for x,y in zip(legendre(6)+[0],L7)]
assert [k*L7[k] for k in range(1,8)]==[56*x for x in D]
assert horner(H,0)==0 and horner(H,1)==2

def bareiss(A):
    R=[r[:] for r in A];n=len(R);sign=prev=1
    for j in range(n-1):
        k=next((i for i in range(j,n) if R[i][j]),None)
        if k is None:return 0
        if k!=j:
            R[j],R[k]=R[k],R[j];sign=-sign
        z=R[j][j]
        for i in range(j+1,n):
            for k in range(j+1,n):
                q=R[i][k]*z-R[i][j]*R[j][k]
                assert q%prev==0
                R[i][k]=q//prev
            R[i][j]=0
        prev=z
    return sign*R[-1][-1]

def mod_gauss(A,p):
    R=[r[:] for r in A];n=len(R);d=1
    for j in range(n):
        k=next((i for i in range(j,n) if R[i][j]%p),None)
        if k is None:return 0
        if k!=j:
            R[j],R[k]=R[k],R[j];d=-d
        q=R[j][j]%p
        d=d*q%p
        qi=pow(q,-1,p)
        for i in range(j+1,n):
            z=R[i][j]*qi%p
            for k in range(j,n):R[i][k]=(R[i][k]-z*R[j][k])%p
    return d%p

def J(f,i,z,p):
    L=[0]*(i+1)+[c*(DEN//(j+i+1)) for j,c in enumerate(f)]
    assert all(DEN%(j+i+1)==0 for j in range(len(f)))
    num=horner(L,z)
    val=sum(c*pow(z,j+i+1,p)*pow(j+i+1,-1,p) for j,c in enumerate(f))%p
    assert num%p==DEN*val%p
    if nmod_poly is not None:assert int(nmod_poly(L,p)(z))==num%p
    return num,val

def run(p,want):
    assert p>8 and DEN%p and all(p%j for j in range(2,isqrt(p)+1))
    roots=tuple(x for x in range(p) if horner(D,x)%p==0)
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    A=B=1;c=0
    for a in roots:
        v=horner(H,a)%p
        assert v
        B=B*v%p
    for a,b in permutations(roots,2):
        rows=[([0,1],a,0),([0,0,1],a,0),([0,0,0,1],a,horner(H,a)),
              ([0,-a,1],b,0),([0,0,-a,1],b,horner(H,b)),
              ([0,a*b,-a-b,1],1,horner(H,1))]
        M,N=[],[]
        for f,z,l in rows:
            pairs=[J(f,i,z,p) for i in range(5)]
            M.append([x for x,y in pairs]+[DEN*l])
            N.append([y for x,y in pairs]+[l%p])
        q=mod_gauss(N,p)
        assert q and bareiss(M)%p==pow(DEN,6,p)*q%p
        if nmod_mat is not None:assert int(nmod_mat(N,p).det())==q
        A=A*q%p;c+=1
    assert c==30 and (A,B)==want
    print(f"{p}: 30 literal-terminal quartic matrices product {A}, six H8 guards product {B}.")
if __name__=="__main__":
    for p,want in EXPECT.items():run(p,want)
    print("Integer Horner/Bareiss agrees with modular elimination"
          + (" and FLINT." if nmod_mat is not None else "."))
