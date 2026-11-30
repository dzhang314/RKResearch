#!/usr/bin/env python3
"""Two paid reverse nodal advances and the four-clean mixed test."""
from itertools import permutations
from math import comb, isqrt

try:
    from flint import fmpz_mat
except ImportError:
    fmpz_mat = None

D = [1,-27,225,-825,1485,-1287,429]
G = [0]+D
GP = [i*G[i] for i in range(1,len(G))]
PRIMES = (1361,202751,202987)
EXPECTED = {1361:[759,85,937], 202751:[111016,54511,159009], 202987:[63915,154115,198221]}

def bareiss(m):
    a=[r[:] for r in m]
    prev,sign=1,1
    for j in range(len(a)-1):
        k=next((k for k in range(j,len(a)) if a[k][j]!=0),None)
        if k is None:
            return 0
        if k!=j:
            a[k],a[j]=a[j],a[k]
            sign=-sign
        piv=a[j][j]
        for i in range(j+1,len(a)):
            for t in range(j+1,len(a)):
                a[i][t],rem=divmod(a[i][t]*piv-a[i][j]*a[j][t],prev)
                assert rem==0
            a[i][j]=0
        prev=piv
    return sign*a[-1][-1]

def leg(n,i):
    return (-1)**(n+i)*comb(n,i)*comb(n+i,i) if i<=n else 0

H8=[leg(6,i)+leg(7,i) for i in range(8)]

def run(p):
    assert p>8 and all(p%x for x in range(2,isqrt(p)+1))
    assert D[-1]%p != 0
    def inv(x):
        assert x%p!=0
        return pow(x%p,-1,p)
    def trim(a):
        a=[z%p for z in a]
        while a and a[-1]==0:
            a.pop()
        return a
    def ev(a,x):
        y=0
        for t in reversed(a):
            y=(y*x+t)%p
        return y
    def add(a,b):
        v=[0]*max(len(a),len(b))
        for i,z in enumerate(a):
            v[i]+=z
        for i,z in enumerate(b):
            v[i]+=z
        return trim(v)
    def scale(a,k):
        return trim([k*z for z in a])
    def mul(a,b):
        v=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                v[i+j]+=x*y
        return trim(v)
    def hull(xs):
        g=[1]
        for x in xs:
            g=mul(g,[-x,1])
        return g
    def rem(a,b):
        a,b=trim(a),trim(b)
        assert b
        while len(a)>=len(b):
            a=add(a,[0]*(len(a)-len(b))+scale(b,-a[-1]*inv(b[-1])))
        return a
    def gcd(a,b):
        a,b=trim(a),trim(b)
        while b:
            a,b=b,rem(a,b)
        return scale(a,inv(a[-1])) if a else []
    def integral(a,x,k=0):
        return sum(v*pow(x,i+k+1,p)*inv(i+k+1) for i,v in enumerate(a))%p
    def fit(xs,vs):
        assert len(xs)==len(vs) and len(set(xs))==len(xs)
        a=[]
        for x,v in zip(xs,vs):
            h=hull(r for r in xs if r!=x)
            a=add(a,scale(h,v*inv(ev(h,x))))
        assert all(ev(a,r)==v%p for r,v in zip(xs,vs))
        return a
    def det(m):
        a=[[z%p for z in row] for row in m]
        n=len(a)
        c=1
        for j in range(n):
            k=next((k for k in range(j,n) if a[k][j]!=0),None)
            if k is None:
                c=0
                break
            if j!=k:
                a[j],a[k]=a[k],a[j]
                c=-c
            v=a[j][j]
            c=c*v%p
            for k in range(j+1,n):
                r=a[k][j]*inv(v)%p
                for t in range(j,n):
                    a[k][t]=(a[k][t]-r*a[j][t])%p
        c%=p
        representatives=[[z%p for z in row] for row in m]
        d=bareiss(representatives)
        assert c==d%p
        if fmpz_mat is not None:
            assert int(fmpz_mat(representatives).det())==d
        return c
    def columnmat(cols,n):
        return [[a[i] if i<len(a) else 0 for a in cols] for i in range(n)]

    roots=[x for x in range(p) if ev(D,x)==0]
    assert len(roots)==6 and not {0,1}.intersection(roots)
    assert scale(hull(roots),D[-1])==trim(D)
    assert all((1-r)%p in roots and ev(H8,r)!=0 for r in roots)
    grid=(0,1,*roots)
    wt={}
    for x in grid:
        h=hull(r for r in grid if r!=x)
        wt[x]=integral(h,1)*inv(ev(h,x))%p
        assert wt[x]!=0

    data={}
    for a,b in permutations(roots,2):
        reads=(
            ([0,1],a,0),([0,0,1],a,0),([0,0,0,1],a,ev(H8,a)),
            ([0,-a,1],b,0),([0,0,-a,1],b,ev(H8,b)),
        )
        M=[[integral(f,r,k) for k in range(5)]+[h] for f,r,h in reads]
        cf=[(-1)**j*det([r[:j]+r[j+1:] for r in M])%p for j in range(6)]
        assert cf[4]!=0 and all(sum(z*v for z,v in zip(r,cf))%p==0 for r in M)
        P=cf[:5]
        reflected=[]
        for i,v in enumerate(P):
            reflected=add(reflected,[v*comb(i,j)*(-1)**j for j in range(i+1)])
        assert len(reflected)==5 and reflected[-1]!=0
        V={y:ev(P,(1-y)%p)*ev(GP,(1-y)%p)*wt[(1-y)%p]%p for y in roots}
        assert all(v!=0 for v in V.values())
        data[a,b]=(reflected,V)

    def tfit(ys,j,u,V):
        xs=ys[:j]
        polynomial=hull((0,u,*xs))
        assert len(polynomial)==j+3
        return fit(xs,[V[x]*integral(polynomial,x)%p for x in xs])

    def sylvester(ys,u,V):
        t3,t4=tfit(ys,3,u,V),tfit(ys,4,u,V)
        assert len(t3)<=3 and len(t4)<=4
        columns=[[0]*i+t3 for i in range(3)]+[[0]*i+t4 for i in range(2)]
        val=det(columnmat(columns,5))
        if val!=0:
            assert gcd(t3,t4)==[1]
        return val

    def mixed(ys,V):
        xs=ys[:4]
        p4=[0]+fit(xs,[inv(x*V[x]) for x in xs])
        assert ev(p4,0)==0 and all(ev(p4,x)*V[x]%p==1 for x in xs)
        values=[V[r]*integral(p4,r)%p for r in xs]
        direct=sum(v*inv(ev(hull(x for x in xs if x!=r),r))
                   for r,v in zip(xs,values))%p
        vand=1
        for i,x in enumerate(xs):
            for y in xs[i+1:]:
                vand=vand*(y-x)%p
        assert vand!=0
        assert det([[1,x,x*x,v] for x,v in zip(xs,values)])==vand*direct%p
        return direct

    counts=[0,0,0]
    products=[1,1,1]
    moving_points=tuple(range(6))
    for ys in permutations(roots,6):
        reflected,V=data[((1-ys[5])%p,(1-ys[4])%p)]
        for u in (*ys[3:],1):
            val=sylvester(ys,u,V)
            assert val!=0,(p,ys,u,"fixed common root")
            counts[0]+=1
            products[0]=products[0]*val%p
        val=mixed(ys,V)
        assert val!=0,(p,ys,"mixed contact")
        counts[1]+=1
        products[1]=products[1]*val%p
        determinant=fit(moving_points,[sylvester(ys,u,V) for u in moving_points])
        assert len(determinant)<=6 and ev(determinant,6)==sylvester(ys,6,V)
        assert gcd(determinant,reflected)==[1],(p,ys,"moving common root")
        multiplication=[rem([0]*i+determinant,reflected) for i in range(4)]
        val=det(columnmat(multiplication,4))
        assert val!=0
        counts[2]+=1
        products[2]=products[2]*val%p
    assert counts==[2880,720,720]
    assert products==EXPECTED[p]
    print(f"{p}: six split roots {roots}; fixed / mixed / moving counts {counts}, products {products}")

if __name__=="__main__":
    print("Modular elimination + integer Bareiss + polynomial Euclid"
        + (" + integer FLINT" if fmpz_mat is not None else " (optional FLINT absent)"))
    for prime in PRIMES:
        run(prime)
