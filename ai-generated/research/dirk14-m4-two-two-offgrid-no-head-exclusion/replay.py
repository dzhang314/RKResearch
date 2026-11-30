#!/usr/bin/env python3
"""Fixed arithmetic for the original M4 (2,2) nonhead extra-block exit."""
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
EXPECTED = {
    1237: (615, 153, 380),
    1361: (1320, 388, 527),
    202751: (124749, 8012, 121176),
    202987: (33195, 102074, 114550),
}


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

    def rows(items):
        return [[J(f,r,k) for k in range(5)]+[h] for f,r,h in items]

    zero=[]
    for a,b in permutations(roots,2):
        form=rows([([0,1],r,0) for r in (a,b)]
                  +[([0,0,1],r,0) for r in (a,b)]
                  +[([0,0,-a,1],r,ev(H8,r)) for r in (a,b)])
        w=det(form)
        assert w, (p,a,b,"zero-diagonal")
        zero.append(w)

    pivots, endings = [], []
    for fw in permutations(roots):
        a,b=fw[:2]
        F=rows([([0,-a,1],r,0) for r in (a,b)]
               +[([0,0,-a,1],r,ev(H8,r)) for r in (a,b)])
        M=[row[:4] for row in F]
        d=det(M)
        assert d, (p,a,b,"pivot")
        pivots.append(d)

        def basis(j):
            ans=[det([r[:k]+[-s[j]]+r[k+1:] for r,s in zip(M,F)])
                 *inv(d)%p for k in range(4)]
            ans+=[int(j==4),int(j==5)]
            assert all(sum(r*v for r,v in zip(row,ans))%p==0 for row in F)
            return ans

        Q=(basis(4),basis(5))
        ys=tuple((1-r)%p for r in fw[:0:-1])
        assert len(ys)==5
        V=[[weight[(1-y)%p]*ev(q[:5],(1-y)%p)%p for q in Q] for y in ys]
        Mij=[[J([0]+hull(t for t in ys if t!=y),x)*inv(y*deriv(ys,y))%p
              for y in ys] for x in ys]

        def binary(I):
            coeff=[0]*6
            Iroots=[ys[i] for i in I]
            for i in I:
                for j in range(5):
                    f=[1]
                    for k in range(5):
                        if k!=j:
                            f=mul(f,V[k])
                    t=Mij[i][j]*inv(deriv(Iroots,ys[i]))
                    term=mul(f,V[i])
                    coeff=[(z+t*w)%p for z,w in zip(coeff,term)]
            # Directly evaluate the same cleared divided difference without
            # coefficient multiplication at several independent assignments.
            for m,n in ((1,0),(0,1),(1,1),(2,3),(5,7),(11,19),(13,17)):
                v=[(x*m+y*n)%p for x,y in V]
                if not all(v):
                    continue
                value=sum(v[i]*sum(Mij[i][j]*inv(v[j]) for j in range(5))
                          *inv(deriv(Iroots,ys[i])) for i in I)*prod(v)
                homogeneous=sum(c*pow(m,5-k,p)*pow(n,k,p)
                                for k,c in enumerate(coeff))
                assert (value-homogeneous)%p==0
            return coeff

        b1,b2=(binary(I) for I in ((0,1,2),(0,1,3)))
        cols=[[0]*i+f for f in (b1,b2) for i in range(5)]
        out=det([[col[k] if k<len(col) else 0 for col in cols] for k in range(10)])
        assert out, (p,fw,"five-clean quintics")
        endings.append(out)
    assert len(zero)==30 and len(pivots)==len(endings)==720
    got=tuple(prod(x) for x in (zero,pivots,endings))
    assert got==wanted,(p,got)
    print(f"{p}: 30 zero-diagonal determinants, 720 pivots and 720 quintic Sylvesters {got}; {checks} determinant cross-checks.")


if __name__=="__main__":
    for p,r in EXPECTED.items():
        run(p,r)
    print("Finite elimination equals integral Bareiss"
          + (" and independent FLINT." if fmpz_mat is not None else "."))
