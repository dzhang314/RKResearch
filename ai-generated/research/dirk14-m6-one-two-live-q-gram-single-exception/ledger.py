#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product
from math import comb, prod
from sys import argv

def eval_p(a,x):
    n=Q(0)
    for c in reversed(a): n=n*x+c
    return n

def divprod(x,sites): return prod(x-y for y in sites if x!=y)
def print_ledger():
    D=[1,-27,225,-825,1485,-1287,429]
    L7=[(-1)**(7-i)*comb(7,i)*comb(7+i,i) for i in range(8)]
    assert D==[Q(j*L7[j],56) for j in range(1,8)]
    assert sum(Q(z,i+2) for i,z in enumerate(D))==Q(1,56)
    assert all(sum(v*(Q(1,i+k+3)-Q(1,i+k+2)) for i,v in enumerate(D))==0 for k in range(6))
    if argv[1:] == ["direct"]:
        a=[[Q(1,i+j+1) for j in range(7)]+[Q(1)] for i in range(7)]
        for i in range(7):
            c=a[i][i]; assert c>0
            a[i]=[v/c for v in a[i]]
            for j in range(7):
                if i!=j:
                    z=a[j][i]; a[j]=[u-z*v for u,v in zip(a[j],a[i])]
        k=sum(row[-1] for row in a)
    else:
        k=sum(2*j+1 for j in range(7))
    assert k==49 and Q(1,56)-k*Q(1,56)**2==Q(1,448)

    live_ranks=[r for r in range(19) if r>=2 and 3+4+8+r<=18]
    assert live_ranks==[2,3] and 18-4-(7+5+1)==1
    zero=[(m,16-m) for m in range(19) if m+2<=18-8 and 2<=16-m<=8]
    assert zero==[(8,8)]
    heads=[(m,16-m,off) for m,off in product(range(19),range(2))
           if 2<=16-m<=8 and m+off>=12]
    assert sorted({m for m,j,o in heads})==[11,12,13,14]
    assert sorted({m for m,j,o in heads if o==0})==[12,13,14]

    for e in range(4):
        G=list(map(Q,range(7))); K=G[:e]+list(map(Q,range(17,25-e)))
        J=G[:e]; H=sorted(set(G+K))
        assert len(K)==8 and len(H)==15-e
        A=lambda x: prod(x-Q(t,2) for t in range(41,44-e))
        P=lambda x:prod(x-u for u in J)*A(x)
        Gp=lambda x:prod(x-u for u in G)
        muq={x:-A(x)/divprod(x,H) for x in H}
        muw={x:1/divprod(x,K) for x in K}
        assert all(sum(x**j*v for x,v in muq.items())==0 for j in range(11))
        assert all(sum(x**j*v for x,v in muw.items())==0 for j in range(7))
        assert all(Gp(x)*muq[x]+P(x)*muw.get(x,0)==0 for x in H)
        for x in J:
            fp=divprod(x,J)*A(x)
            assert muq[x]==-fp/(divprod(x,G)*divprod(x,K))
    print("endpoint Schur 1/448; live radical dimensions 2/3 and one orthogonal defect")
    print("head budgets 11–14 (live), 12–14 without headless q; zero-bw formula exactly eight heads and eight clean slots")
    print("eleven signed q and seven signed qw moments, including all four possible shared-factor degrees")

if __name__=="__main__":
    print_ledger()
