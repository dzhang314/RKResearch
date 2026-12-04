from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, isqrt, prod
import sys


def eliminate(rows,p,rank):
    A=[r[:] for r in rows]
    i=0
    for j in range(rank):
        k=next((k for k in range(i,len(A)) if A[k][j]%p),None)
        if k is None:
            continue
        A[i],A[k]=A[k],A[i]
        q=pow(A[i][j]%p,-1,p)
        for k in range(i+1,len(A)):
            u=A[k][j]*q%p
            A[k]=[(a-u*b)%p for a,b in zip(A[k],A[i])]
        i+=1
    return i==rank


def minors(rows,p,rank):
    perms = [
        ((-1)**sum(s[i]>s[j] for i in range(rank) for j in range(i+1,rank)),s)
        for s in permutations(range(rank))
    ]
    for A in combinations(rows,rank):
        if sum(sign*prod(A[i][j] for i,j in enumerate(s)) for sign,s in perms)%p:
            return True
    return False


def gaussian(mode):
    if mode=="standard":
        p,want,has_rank=1321,[86,267,486,661,836,1055,1236],eliminate
    else:
        assert mode=="direct"
        p,want,has_rank=2819,[492,824,1107,1410,1713,1996,2328],minors
    L=[(-1)**j*comb(7,j)*comb(7+j,j) for j in range(8)]
    assert all(p%j for j in range(2,isqrt(p)+1))
    assert L[-1]%p and all(p%k for k in range(2,8))
    ev=lambda A,z:sum(a*pow(z,k,p) for k,a in enumerate(A))%p
    nodes=[z for z in range(p) if ev(L,z)==0]
    assert nodes==want and len(nodes)==7 and 0 not in nodes
    assert all(ev([k*L[k] for k in range(1,8)],z) for z in nodes)
    def factor(xs):
        f=[1]
        for z in xs:
            q=[0]*(len(f)+1)
            for i,y in enumerate(f):
                q[i]-=z*y
                q[i+1]+=y
            f=[w%p for w in q]
        return f
    def J(f,z,k):
        return sum(q*pow(z,i+k+1,p)*pow(i+k+1,-1,p) for i,q in enumerate(f))%p
    def bary(xs,f,k,j):
        return [pow(z,j,p)*J(f,z,k)*pow(prod(z-w for w in xs if w!=z)%p,-1,p)%p
                for z in xs]+[0]*(5-len(xs))
    cts=[0,0,0,0,0]
    for a,b in combinations(nodes,2):
        v2=factor([a,b])
        for c in nodes:
            if c in (a,b):
                continue
            assert J(v2,c,1)
            assert has_rank([[J(v2,z,1),z*J(v2,z,1)%p,J(v2,z,2)] for z in (a,b,c)],p,3)
            cts[0]+=1
    for abc in combinations(nodes,3):
        v3=factor(abc)
        for z in abc:
            assert J(v3,z,1)
            cts[1]+=1
        for d in nodes:
            if d in abc:
                continue
            assert J(v3,d,1)
            cts[2]+=1
            four=[*abc,d]
            v4=factor(four)
            first=[bary(four,v3,1,j) for j in (0,1)]+[bary(four,v3,2,0)]
            for e in nodes:
                if e in four:
                    continue
                assert J(v4,e,1)
                cts[3]+=1
                five=[*four,e]
                last=[bary(five,v4,1,j) for j in (0,1)]+[bary(five,v4,2,0)]
                assert has_rank(first+last,p,5)
                cts[4]+=1
    assert cts==[105,105,140,420,420]


def structural():
    N=[[3,0,0,0],[-1,0,0,0],[2,-4,7,0],[-3,6,8,-2]]
    q=[2,-2,0,0]
    E=[[0,0,0],[1,0,0],[0,1,0],[0,0,1]]
    pi=[[-F(q[i],q[0])]+[int(i==j) for j in range(1,4)] for i in range(1,4)]
    def mat(a,b):
        return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)]for r in a]
    S=mat(mat(pi,N),E)
    assert S==[row[1:]for row in N[1:]]
    L,R=N,S
    for _ in range(4):
        assert R==[row[1:]for row in L[1:]]
        L,R=mat(L,N),mat(R,S)
    clocks=[0,-2,5,0,3,9]
    weights=[2,0,4,-2,-3,1]
    for end in range(6):
        nodes=sorted({clocks[j]for j in range(end+1) if weights[j]}|{0})
        t=len(nodes)-1
        assert t<=4
        for a in nodes:
            select=lambda x:prod(F(x-y,a-y)for y in nodes if y!=a)
            assert all(weights[i]*select(clocks[i]) == weights[i]*int(clocks[i]==a)
                       for i in range(end+1))
    for t in range(4):
        for j in range(1,min(3,5-t)+1):
            assert max(t+j,j+2)<=5


if __name__=="__main__":
    mode,=sys.argv[1:]
    gaussian(mode)
    structural()
    print("anchored Gauss: 105 third-pivot, 105 inner-root, 140 fourth and 420 fifth primitive guards")
    print("anchored Gauss: all 420 actual five-witness reciprocal matrices have rank five")
    print("principal projection and exact early-prefix weighted source isolation checked")
