"""Five fixed Lobatto contacts; exact split-prime determinant check."""
from math import comb, isqrt, prod
D=(1,-27,225,-825,1485,-1287,429)

def L(n):
    return tuple((-1)**(n-j)*comb(n,j)*comb(n+j,j) for j in range(n+1))

def ev(f,x,p):
    y=0
    for c in reversed(f):y=(y*x+c)%p
    return y

def rootpoly(roots,p):
    f=[1]
    for x in roots:
        f=[((f[i-1] if i else 0)-x*(f[i] if i<len(f) else 0))%p
           for i in range(len(f)+1)]
    return f

def det(rows,p):
    rows=[r[:] for r in rows]
    d=1
    for i in range(len(rows)):
        k=next((j for j in range(i,len(rows)) if rows[j][i]),None)
        if k is None:return 0
        if k!=i:rows[k],rows[i]=rows[i],rows[k];d=-d
        pivot=rows[i][i]
        d=d*pivot%p
        for j in range(i+1,len(rows)):
            q=rows[j][i]*pow(pivot,-1,p)%p
            rows[j]=[(x-q*y)%p for x,y in zip(rows[j],rows[i])]
    return d%p

def main():
    L6,L7=L(6),L(7)
    assert tuple(j*L7[j] for j in range(1,8))==tuple(56*c for c in D)
    for p,receipt in ((1237,1182),(1361,526)):
        assert all(p%j for j in range(2,isqrt(p)+1))
        roots=[x for x in range(p) if not ev(D,x,p)]
        assert len(roots)==6 and D[-1]%p and 0 not in roots and 1 not in roots
        assert tuple(429*c%p for c in rootpoly(roots,p))==tuple(c%p for c in D)
        ds=[]
        for a in roots:
            others=[x for x in roots if x!=a]
            Q=rootpoly(others,p)
            rows=[]
            for x in others:
                h=(ev(L6,x,p)+ev(L7,x,p))%p
                assert h==2*x*ev(L7,x,p)%p
                t=sum(q*pow(x,j+2,p)*pow(j+2,-1,p) for j,q in enumerate(Q))%p
                assert h and t
                rows.append([h,x*h%p,t,x*t%p,x*x*t%p])
            d=det(rows,p)
            assert d
            ds.append(d)
        assert len(ds)==6 and prod(ds)%p==receipt
        print(f"split {p}: {ds}, product {receipt}")
if __name__=="__main__":
    main()
