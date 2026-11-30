#!/usr/bin/env python3
"""Fixed six-row result for the active grid first-clean pocket."""
from itertools import permutations
from math import comb, isqrt
try:
    from flint import fmpz_mat
except ImportError:
    fmpz_mat = None

D = [1, -27, 225, -825, 1485, -1287, 429]
G = [0]+D
GP = [j*G[j] for j in range(1, 8)]


def leg(n, j):
    return (-1)**(n+j)*comb(n, j)*comb(n+j, j) if j <= n else 0


H8 = [leg(6,j)+leg(7,j) for j in range(8)]
EXPECTED = {1237:309,1361:528,202751:41913,202987:86642}


def bareiss(rows):
    a = [r[:] for r in rows]
    n = len(a)
    prev, sign = 1, 1
    for j in range(n-1):
        k = next((k for k in range(j,n) if a[k][j]), None)
        if k is None:
            return 0
        if k != j:
            a[j], a[k] = a[k], a[j]
            sign = -sign
        piv = a[j][j]
        for i in range(j+1,n):
            for t in range(j+1,n):
                a[i][t], rem = divmod(a[i][t]*piv-a[i][j]*a[j][t], prev)
                assert rem == 0
            a[i][j] = 0
        prev = piv
    return sign*a[-1][-1]


def run(p, wanted):
    assert p > 14 and all(p%n for n in range(2,isqrt(p)+1))

    def inv(x):
        x %= p
        assert x
        return pow(x,-1,p)

    def ev(a,x):
        y = 0
        for z in reversed(a):
            y = (y*x+z)%p
        return y

    def mul(a,b):
        c = [0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                c[i+j]=(c[i+j]+x*y)%p
        return c

    def prod(xs):
        v=1
        for x in xs:
            v=v*x%p
        return v

    def hull(xs):
        f=[1]
        for x in xs:
            f=mul(f,[-x,1])
        return f

    def deriv(xs,r):
        return prod(r-x for x in xs if x!=r)

    def J(f,x,k=0):
        return sum(z*pow(x,i+k+1,p)*inv(i+k+1)
                   for i,z in enumerate(f))%p

    checks=0

    def det(m):
        nonlocal checks
        A=[[v%p for v in row] for row in m]
        a=[r[:] for r in A]
        n=len(a); out=1
        assert all(len(r)==n for r in a)
        for j in range(n):
            i=next((i for i in range(j,n) if a[i][j]),None)
            if i is None:
                out=0
                break
            if i!=j:
                a[j],a[i]=a[i],a[j]
                out=-out
            x=a[j][j];out=out*x%p;rx=inv(x)
            for i in range(j+1,n):
                t=a[i][j]*rx%p
                for k in range(j+1,n):
                    a[i][k]=(a[i][k]-t*a[j][k])%p
                a[i][j]=0
        independent=bareiss(A)
        assert independent%p==out%p
        if fmpz_mat is not None:
            assert int(fmpz_mat(A).det())==independent
        checks+=1
        return out%p

    roots=tuple(r for r in range(p) if ev(D,r)==0)
    assert len(roots)==6 and {0,1}.isdisjoint(roots)
    assert [D[-1]*t%p for t in hull(roots)]==[t%p for t in D]
    assert all((1-r)%p in roots for r in roots)
    grid=(0,1,*roots)
    beta={r:J(hull(t for t in grid if t!=r),1)*inv(deriv(grid,r))%p
          for r in grid}
    assert all(beta.values())
    assert all(sum(b*pow(r,k,p) for r,b in beta.items())%p==inv(k+1)
               for k in range(14))
    weight={r:beta[r]*ev(GP,r)%p for r in roots}
    assert all(ev(H8,r) and weight[r] for r in roots)


    values=[]
    for a,b,c in permutations(roots,3):
        items=[([0,-a,1],r,0) for r in (a,b,c)]
        items += [([0,0,-a,1],r,ev(H8,r)) for r in (a,b,c)]
        A=[[J(f,r,k) for k in range(5)]+[h] for f,r,h in items]
        v=det(A)
        assert v, (p,a,b,c)
        values.append(v)
    assert len(values)==checks==120
    assert prod(values)==wanted
    print(f"{p}: all 120 first-clean determinants are units; product {wanted}.")


if __name__=="__main__":
    for prime,result in EXPECTED.items():
        run(prime,result)
    print("Finite elimination agrees with integral Bareiss"
          + (" and independent FLINT." if fmpz_mat is not None else "."))
