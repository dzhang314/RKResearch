#!/usr/bin/env python3
"""The fixed 30 x 120 cofactor/affinity tests for the nine-head DIRK14 chart."""
from itertools import permutations
from math import comb, isqrt
D = [1,-27,225,-825,1485,-1287,429]
G = [0]+D

def run(p):
    assert all(p % j for j in range(2,isqrt(p)+1))
    assert D[-1] % p
    inv = lambda x: pow(x % p,-1,p)
    def ev(poly,x):
        t=0
        for a in reversed(poly):
            t=(t*x+a)%p
        return t
    def mul(a,b):
        r=[0]*(len(a)+len(b)-1)
        for i,u in enumerate(a):
            for j,v in enumerate(b):
                r[i+j]=(r[i+j]+u*v)%p
        return r
    def hull(xs):
        r=[1]
        for s in xs:
            r=mul(r,[-s,1])
        return r
    def J(f,x,k=0):
        return sum(z*pow(x,j+k+1,p)*inv(j+k+1) for j,z in enumerate(f))%p
    def det(m):
        a=[row[:] for row in m]
        result=1
        for j in range(len(a)):
            k=next((k for k in range(j,len(a)) if a[k][j]%p),None)
            if k is None:
                return 0
            if k!=j:
                a[k],a[j]=a[j],a[k]
                result=-result
            v=a[j][j]%p
            result=result*v%p
            for i in range(j+1,len(a)):
                d=a[i][j]*inv(v)%p
                for f in range(j+1,len(a)):
                    a[i][f]=(a[i][f]-d*a[j][f])%p
        return result%p
    def leg(n,i):
        return (-1)**(n+i)*comb(n,i)*comb(n+i,i) if i<=n else 0
    H=[leg(6,i)+leg(7,i) for i in range(8)]
    roots=[x for x in range(p) if ev(D,x)==0]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert [(1-r)%p for r in roots] and all((1-r)%p in roots for r in roots)
    assert [a % p for a in D]==[(D[-1]*c)%p for c in hull(roots)]
    assert all(ev(H,r) for r in roots)
    grid=roots+[0,1]
    beta={}
    for x in grid:
        b=hull(r for r in grid if r!=x)
        beta[x]=J(b,1)*inv(ev(b,x))%p
        assert beta[x]
    gp=[i*G[i] for i in range(1,len(G))]
    weights=[]
    for u,v in permutations(roots,2):
        reads=[([0,1],u,0),([0,0,1],u,0),([0,0,0,1],u,ev(H,u)),
               ([0,-u,1],v,0),([0,0,-u,1],v,ev(H,v))]
        T=[[J(f,x,k) for k in range(5)]+[l] for f,x,l in reads]
        # This last row is a rank check only, not an asserted primitive.
        synthetic=[J([0,u*v,-u-v,1],1,k) for k in range(5)]+[ev(H,1)]
        assert det(T+[synthetic]), (p,u,v)
        cofactor=[(-1)**j*det([row[:j]+row[j+1:] for row in T])%p
                  for j in range(6)]
        assert any(cofactor[:5])
        assert all(sum(s*t for s,t in zip(row,cofactor))%p==0 for row in T)
        P=cofactor[:5]
        weights.append((u,v,{y:ev(P,(1-y)%p)*ev(gp,(1-y)%p)*beta[(1-y)%p]%p
                             for y in roots}))

    n=0
    prod=1
    for a,b,c in permutations(roots,3):
        assert (a-2*b)%p and (b-2*a)%p
        R1=[0,a**3%p]
        R2=[0,-a*b*(a+b)%p,(a*a+a*b+b*b)%p]
        R3=[0,a*b*c%p,-(a*b+a*c+b*c)%p,(a+b+c)%p]
        R=[R1,R2,R3]
        E=[]; sums=[]
        for i,x in enumerate((a,b,c)):
            assert all(ev(R[i],v)==pow(v,4,p) for v in (a,b,c)[:i+1])
            E.append((J(R[i],x)-pow(x,5,p)*inv(5))%p)
            f=R[i]+[0]*(4-len(R[i]))
            sums.append((f[2]+3*a*inv(2)*f[3])%p)
        P1=[0,-a,1]
        Ka=-J(P1,a)%p
        Kb=-J(mul(P1,[-b,1]),b)*inv(a*inv(2)-b)%p
        for u,v,W in weights:
            La=Ka*W[a]%p
            Lb=Kb*W[b]%p
            ea=(W[a]*E[0]+La*sums[0])%p
            eb=(W[b]*E[1]+Lb*sums[1])%p
            # Cleared affine comparison at c; no division by any cofactor
            # evaluation P(1-x), nor by any unknown tableau coefficient.
            f=((b-a)*(W[c]*E[2]-ea)+((b-c)*La+(c-a)*Lb)*sums[2]
               -(c-a)*(eb-ea))%p
            n+=1
            assert f, (p,u,v,a,b,c)
            prod=prod*f%p
    assert n==3600
    print(f"{p}: roots {roots}; {n} exact donor-free cofactor tests, product {prod}")
    return prod

if __name__=="__main__":
    for p in (202751,202987):
        assert run(p)=={202751:29895,202987:178144}[p]
