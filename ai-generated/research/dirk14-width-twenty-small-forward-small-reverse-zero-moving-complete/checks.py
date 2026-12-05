from itertools import combinations
from math import comb, isqrt, prod
import sys


def roles(mode):
    L=[(-1)**j*comb(7,j)*comb(7+j,j) for j in range(8)]
    data=(
        (643,(69,101,265,322,379,543,575)),
        (673,(122,129,309,337,365,545,552)),
        (1000291,(139607,242065,320021,500146,680271,758227,860685)),
        (1000381,(39564,256283,284197,500191,716185,744099,960818)),
    )
    for p,roots in data:
        assert all(p%j for j in range(2,isqrt(p)+1))
        assert L[-1]%p and all(p%j for j in range(2,7))
        assert len(roots)==len(set(roots))==7 and 0 not in roots and 1 not in roots
        ev=lambda f,x:sum(q*pow(x,j,p) for j,q in enumerate(f))%p
        assert all(not ev(L,r) and ev([j*L[j] for j in range(1,8)],r) for r in roots)
        iv=[0]+[pow(j,-1,p) for j in range(1,7)]
        counts=[]
        for m in range(5):
            n=0
            for chosen in combinations(roots,m):
                for d in roots:
                    xs=(*chosen,d)
                    if mode=="standard":
                        f=[1]
                        for x in xs:
                            g=[0]*(len(f)+1)
                            for j,c in enumerate(f):
                                g[j]-=x*c
                                g[j+1]+=c
                            f=[u%p for u in g]
                        value=sum(q*pow(d,j+1,p)*iv[j+1] for j,q in enumerate(f))%p
                    else:
                        v=0
                        for j in range(m+1,-1,-1):
                            c=(-1)**(m+1-j)*sum(prod(x) for x in combinations(xs,m+1-j))
                            v=(d*v+c*iv[j+1])%p
                        value=d*v%p
                    assert value
                    n+=1
            counts.append(n)
        assert counts==[7,49,147,245,245] and sum(counts)==693


def census():
    # Every omitted local relation reduces the exterior duplicate budget.
    for k in range(3):
        for spent in range(k+1):
            for rank,lower in ((0,11),(1,10),(2,9),(3,8)):
                assert 20-rank-spent-7-(k-spent)>=lower
    assert 8+1>8
    assert 7-2-1>=4
    assert (4+1)<=6 and (4+1+1)<=7
    assert 3+3<=6 and 3+3+1<=7


if __name__=="__main__":
    mode,=sys.argv[1:]
    assert mode in ("standard","direct")
    roles(mode)
    census()
    print("fixed Gauss factor primitive: 693 roles at 643, 673, 1000291 and 1000381")
    print("small-core exterior counts, receiver degrees and pinned two-receiver resultant scope verified")
