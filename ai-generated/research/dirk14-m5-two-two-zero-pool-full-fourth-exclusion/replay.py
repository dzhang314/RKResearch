#!/usr/bin/env python3
"""Fixed chronological six-head and quartic profile guards."""
from itertools import permutations
from math import lcm
from poly import *

try:
    from flint import fmpz_mat
except ImportError:
    fmpz_mat=None

MIXED_EXPECTED=(1071,416,47198,46676)
SELF_EXPECTED=(1016,1237,106759,39960)
UNEQUAL_EXPECTED=(263,141,119350,103991)
H8=tuple(L7[i]+((-1)**(6+i)*comb(6,i)*comb(6+i,i) if i<=6 else 0) for i in range(8))

def bareiss(A):
    a=[r[:] for r in A]
    n=len(a); prev,sgn=1,1
    for j in range(n-1):
        k=next((i for i in range(j,n) if a[i][j]),None)
        if k is None:
            return 0
        if j!=k:
            a[j],a[k]=a[k],a[j]
            sgn=-sgn
        for i in range(j+1,n):
            for k in range(j+1,n):
                a[i][k],rem=divmod(a[i][k]*a[j][j]-a[i][j]*a[j][k],prev)
                assert rem==0
            a[i][j]=0
        prev=a[j][j]
    return sgn*a[-1][-1]

def run(p,want,selfwant,unequalwant):
    roots,beta=grid(p)
    assert all(ev(H8,r,p) and ev(GP,r,p) for r in roots)
    def J(f,r,shift=0):
        return sum(t*pow(r,j+shift+1,p)*inv(j+shift+1,p) for j,t in enumerate(f))%p
    def det(m):
        A=[[x%p for x in row] for row in m]
        a=[row[:] for row in A]
        v=1
        for j in range(len(a)):
            i=next((k for k in range(j,len(a)) if a[k][j]),None)
            if i is None:
                v=0
                break
            if i!=j:
                a[i],a[j]=a[j],a[i]
                v=-v
            pivot=a[j][j]
            v=v*pivot%p
            for k in range(j+1,len(a)):
                u=a[k][j]*inv(pivot,p)
                for k1 in range(j+1,len(a)):
                    a[k][k1]=(a[k][k1]-u*a[j][k1])%p
        b=bareiss(A)
        assert b%p==v%p
        if fmpz_mat is not None:
            assert int(fmpz_mat(A).det())==b
        return v%p

    # True A-cardinals: self and unequal proper contacts checked independently
    # using both modular division and an integral common-denominator primitive.
    denom=lcm(*range(1,8))
    assert denom%p
    equal,unequal=[],[]
    for r in roots:
        f=scale(product(([-t,1] for t in (0,*roots) if t!=r),p),G[-1],p)
        assert mul(f,[-r,1],p)==[x%p for x in G]
        for a in roots:
            j=J(f,a)
            iv=ev([0]+[v*(denom//(i+1)) for i,v in enumerate(f)],a,p)
            assert iv==j*denom%p and j,(p,a,r,"cardinal")
            (equal if a==r else unequal).append(j)
    assert len(equal)==6 and len(unequal)==30
    assert prod(equal)%p==selfwant and prod(unequal)%p==unequalwant

    values=[]
    for a,b in permutations(roots,2):
        tests=(([0,1],a,0),([0,0,1],a,0),([0,0,0,1],a,ev(H8,a,p)),
               ([0,-a,1],b,0),([0,0,-a,1],b,ev(H8,b,p)))
        rows=[[J(f,r,j) for j in range(5)]+[z] for f,r,z in tests]
        co=[(-1)**j*det([r[:j]+r[j+1:] for r in rows])%p for j in range(6)]
        assert any(co[:5]) and all(sum(x*y for x,y in zip(row,co))%p==0 for row in rows)
        P,ell=co[:5],co[5]
        V={r:ev(P,r,p) for r in roots}
        assert all(V.values()),(p,a,b,"P unit at all heads")
        A3={r:(J(P,r,3)+ell*ev(H8,r,p))*inv(V[r],p)%p for r in roots}
        dd=sum(v*inv(prod(r-t for t in roots if t!=r),p) for r,v in A3.items())%p
        Vand=prod(roots[j]-roots[i] for i in range(6) for j in range(i+1,6))%p
        assert det([[pow(r,j,p) for j in range(5)]+[A3[r]] for r in roots])==dd*Vand%p
        assert dd,(p,a,b,"degree-five difference")
        values.append(dd)
    assert len(values)==30 and prod(values)%p==want
    print(f"{p}: 6 self / 30 unequal contacts {selfwant}/{unequalwant}; 30 rank-five cohorts and nonzero head differences {want}.")

for p,w,s,n in zip(PRIMES,MIXED_EXPECTED,SELF_EXPECTED,UNEQUAL_EXPECTED,strict=True):
    run(p,w,s,n)
print("Independent modular elimination and integral Bareiss agree"
      + ("; FLINT independently agrees." if fmpz_mat else "."))
