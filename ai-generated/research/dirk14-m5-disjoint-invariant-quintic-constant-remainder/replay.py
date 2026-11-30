#!/usr/bin/env python3
"""Fixed cofactor and binary-resultant tests for the constant remainder."""
from itertools import permutations
from math import comb, isqrt

try:
    from flint import fmpz_mat
except ImportError:
    fmpz_mat = None

D = [1,-27,225,-825,1485,-1287,429]
G = [0]+D
GP = [i*G[i] for i in range(1,len(G))]
PRIMES = (202751,202987)
EXPECTED = {202751:[177615,141435,7494,8012,92801,11557,155418,125247], 202987:[45736,202909,149303,102074,104654,12566,26425,74008]}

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

    assert rem(add([0]+[112*z*inv(i+1)%p for i,z in enumerate(G)],
                   scale(H8,-1)),D)==[]
    def lsum(xs):
        ans=[]
        for f in xs:
            ans=add(ans,f)
        return ans
    def powpoly(a,n):
        f=[1]
        for _ in range(n):f=mul(f,a)
        return f
    def divide(a,b):
        a,b=trim(a),trim(b)
        assert b
        q=[0]*max(0,len(a)-len(b)+1)
        while len(a)>=len(b):
            shift=len(a)-len(b)
            q[shift]=a[-1]*inv(b[-1])%p
            a=add(a,[0]*shift+scale(b,-q[shift]))
        assert not a
        return trim(q)
    def sylv(a,b,da,db):
        assert len(a)<=da+1 and len(b)<=db+1
        ans=det(columnmat([[0]*j+a for j in range(db)]
                         +[[0]*j+b for j in range(da)],da+db))
        if ans!=0:
            assert gcd(a,b)==[1]
        return ans
    def rows_forward(a,b,c):
        reads=(
            ([0,-a,1],a,0),([0,-a,1],b,0),
            ([0,-a*a,0,1],a,ev(H8,a)),
            ([0,0,-a,1],b,ev(H8,b)),
            ([0,a*b,-a-b,1],c,ev(H8,c)),
        )
        return [[integral(f,r,k) for k in range(5)]+[h] for f,r,h in reads]
    def value(Q,y):
        x=(1-y)%p
        return ev(Q,x)*ev(GP,x)*wt[x]%p
    def nodal(ys,j,u,V):
        xs=ys[:j]
        h=hull((0,u,*xs))
        return fit(xs,[V[r]*integral(h,r)%p for r in xs])
    def pad(a,n):
        return (a+[0]*n)[:n]
    def mixed_fixed(ys,V):
        xs=ys[:4]
        p4=[0]+fit(xs,[inv(r*V[r]) for r in xs])
        assert all(ev(p4,r)*V[r]%p==1 for r in xs)
        data=[V[r]*integral(p4,r)%p for r in xs]
        diff=sum(v*inv(ev(hull(x for x in xs if x!=r),r))
                 for r,v in zip(xs,data))%p
        van=1
        for i,x in enumerate(xs):
            for y in xs[i+1:]:
                van=van*(y-x)%p
        assert det([[1,x,x*x,v] for x,v in zip(xs,data)])==van*diff%p
        return diff
    def mixed_binary(ys,V):
        xs=ys[:4]
        L={r:hull(x for x in xs if x!=r) for r in xs}
        deriv={r:ev(L[r],r) for r in xs}
        cof={}
        weight={}
        for i in xs:
            f=[1]
            for r in xs:
                if r!=i:f=mul(f,V[r])
            cof[i]=f
            weight[i]={j:integral([0]+L[j],i)*inv(deriv[i]*j*deriv[j])%p
                       for j in xs}
        return [lsum(scale(mul(V[i],cof[j]),weight[i][j]*pow(j,k,p))
                     for i in xs for j in xs) for k in (0,1)]
    def nodal_binary(ys,j,u,V):
        each=[pad(nodal(ys,j,u,{x:V[x][i] for x in ys[:4]}),j)
              for i in (0,1)]
        return [[each[i][k] for i in (0,1)] for k in range(j)]

    prod=[1]*8
    counts=[0]*8
    def observe(i,v):
        assert v!=0,(p,i,ys)
        prod[i]=prod[i]*v%p
        counts[i]+=1
    for ys in permutations(roots,6):
        a,b,c=((1-ys[-i])%p for i in (1,2,3))
        F=rows_forward(a,b,c)
        cf=[(-1)**j*det([row[:j]+row[j+1:] for row in F])%p for j in range(6)]
        observe(0,cf[4])
        assert all(sum(x*y for x,y in zip(row,cf))%p==0 for row in F)
        Vfix={r:value(cf[:5],r) for r in ys[:4]}
        assert all(v!=0 for v in Vfix.values())
        observe(1,mixed_fixed(ys,Vfix))
        for u in (1,*ys):
            observe(2,sylv(nodal(ys,3,u,Vfix),nodal(ys,4,u,Vfix),2,3))

        low=F[:4]
        M=[row[:4] for row in low]
        pivot=det(M)
        observe(3,pivot)
        def basis(free):
            sol=[]
            for j in range(4):
                A=[row[:j]+[-source[free]]+row[j+1:]
                   for row,source in zip(M,low)]
                sol.append(det(A)*inv(pivot)%p)
            sol+=[int(free==4),int(free==5)]
            assert all(sum(x*y for x,y in zip(row,sol))%p==0 for row in low)
            return sol
        Q0,Q1=basis(4),basis(5)
        V={r:[value(Q0[:5],r),value(Q1[:5],r)] for r in ys[:4]}
        vals=[V[r] for r in ys[:4]]
        for i,(aa,bb) in enumerate(vals):
            assert bb!=0
            for cc,dd in vals[i+1:]:
                observe(4,aa*dd-bb*cc)
        B0,B1=mixed_binary(ys,V)
        observe(5,sylv(B0,B1,4,4))
        for u in (1,*ys[3:]):
            C,B,A=nodal_binary(ys,3,u,V)
            L,Fc,E,Dc=nodal_binary(ys,4,u,V)
            U0=lsum((mul(powpoly(A,2),L),scale(mul(mul(A,E),C),-1),
                     mul(mul(Dc,B),C)))
            U1=lsum((mul(powpoly(A,2),Fc),scale(mul(mul(A,E),B),-1),
                     mul(Dc,add(powpoly(B,2),scale(mul(A,C),-1)))))
            observe(6,sylv(U0,U1,3,3))

            T2=lsum((mul(C,powpoly(B0,2)),mul(mul(B,B1),B0),
                     mul(A,powpoly(B1,2))))
            T3=lsum((mul(L,powpoly(B0,3)),mul(mul(Fc,B1),powpoly(B0,2)),
                     mul(mul(E,powpoly(B1,2)),B0),mul(Dc,powpoly(B1,3))))
            for W in vals[:3]:
                T2=divide(T2,W)
            for W in vals:
                T3=divide(T3,W)
            assert len(T2)==7 and len(T3)==10
            observe(7,sylv(T2,T3,6,9))
    assert counts==[720,720,5040,720,4320,720,2880,2880]
    assert prod==EXPECTED[p]
    print(f"{p}: six split roots {roots}; exact counts {counts}; products {prod}")

if __name__=="__main__":
    print("Order: refunded rank, mixed, nodal; binary pivot, V pairs, no/head-two/head-one resultants.")
    print("Modular determinant + independent integer Bareiss + polynomial Euclid"
        + (" + integer FLINT" if fmpz_mat is not None else " (optional FLINT absent)"))
    for prime in PRIMES:
        run(prime)
