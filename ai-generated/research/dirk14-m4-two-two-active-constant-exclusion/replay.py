#!/usr/bin/env python3
"""Fixed six-row ranks and affine mixed tests for an active constant remainder."""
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
PRIMES = (1237,1361,202751,202987)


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


def run(p):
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


    diffs=[]
    minors=0
    for a,b in permutations(roots,2):
        rows=[]
        tests=[([0,1],r,0,[0]) for r in (a,b)]
        tests += [([0,0,1],r,0,G) for r in (a,b)]
        tests += [([0,0,-a,1],r,ev(H8,r),[0]+G) for r in (a,b)]
        for f,r,l,g in tests:
            row=[J(f,r,k) for k in range(6)]+[l]
            row[5]=(row[5]-inv(429)*J(g,r))%p
            rows.append(row)
        Q=[(-1)**j*det([row[:j]+row[j+1:] for row in rows])%p
           for j in range(7)]
        minors+=7
        assert any(Q[:6]),(p,a,b,"nonzero rank-six polynomial cofactor")
        assert all(sum(q*x for q,x in zip(Q,row))%p==0 for row in rows)

        ys=tuple((1-r)%p for r in roots if r not in (a,b))
        V={y:weight[(1-y)%p]*ev(Q[:6],(1-y)%p)%p for y in ys}
        assert len(ys)==4 and all(V.values()),(p,a,b,"fixed mixed division")
        poly=[0]*5
        for y in ys:
            z=inv(y*V[y]*deriv(ys,y))
            for j,val in enumerate([0]+hull(t for t in ys if t!=y)):
                poly[j]=(poly[j]+val*z)%p
        assert poly[0]==0 and all(ev(poly,y)*V[y]%p==1 for y in ys)
        data={y:V[y]*J(poly,y)%p for y in ys}
        dd=sum(data[y]*inv(deriv(ys,y)) for y in ys)%p
        vanish=prod(ys[j]-ys[i] for i in range(4) for j in range(i+1,4))
        assert det([[1,y,y*y,data[y]] for y in ys])==vanish*dd%p
        assert dd,(p,a,b,"degree-three divided difference")
        diffs.append(dd)
    assert minors==210 and len(diffs)==30
    print(f"{p}: 30 rank-six cofactors and nonzero cubic mixed differences; product {prod(diffs)}; {checks} cross-checked determinants.")
    return prod(diffs)


if __name__ == "__main__":
    for prime in PRIMES:
        run(prime)
    print("Finite elimination equals integral Bareiss"
          + (" and independent FLINT." if fmpz_mat is not None else "."))
