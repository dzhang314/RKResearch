from itertools import combinations
from math import comb, isqrt, prod
import sys


def primitive(xs,d,p,mode):
    iv=[0]+[pow(j,-1,p) for j in range(1,8)]
    if mode=="standard":
        f=[1]
        for x in xs:
            g=[0]*(len(f)+1)
            for j,a in enumerate(f):
                g[j]-=a*x
                g[j+1]+=a
            f=[a%p for a in g]
        return sum(a*pow(d,j+1,p)*iv[j+1] for j,a in enumerate(f))%p
    v=0
    for j in range(len(xs),-1,-1):
        a=(-1)**(len(xs)-j)*sum(prod(x) for x in combinations(xs,len(xs)-j))
        v=(d*v+a*iv[j+1])%p
    return d*v%p


def roles(mode):
    L=[(-1)**j*comb(7,j)*comb(7+j,j) for j in range(8)]
    data=(
        (1000291,(139607,242065,320021,500146,680271,758227,860685)),
        (1000381,(39564,256283,284197,500191,716185,744099,960818)),
    )
    for p,roots in data:
        assert all(p%j for j in range(2,isqrt(p)+1))
        assert L[-1]%p and all(p%j for j in range(2,8))
        assert len(roots)==len(set(roots))==7 and 0 not in roots and 1 not in roots
        ev=lambda f,x:sum(c*pow(x,j,p) for j,c in enumerate(f))%p
        assert all(not ev(L,x) and ev([j*L[j] for j in range(1,8)],x) for x in roots)
        ordinary=0
        skipped=0
        for m in (4,5):
            for R in combinations(roots,m):
                for d in roots:
                    assert primitive((*R,d),d,p,mode)
                    ordinary+=1
                    if m==4:
                        for sigma in roots:
                            if sigma==d: continue
                            assert primitive((*R,sigma,d),d,p,mode)
                            skipped+=1
        assert ordinary==392 and skipped==1470


def budgets():
    assert 3+2*7<19 and 2+2+2*7<19
    count=0
    for delta in range(4):
        n=16-delta
        z=n-4
        assert 9-delta+5==n-2
        assert z-2*(7-delta)==delta-2
        for sp in range(delta+1):
            m=16-sp
            assert m-(delta-sp)==n
            off=m-delta
            assert max(3-delta+z,2*(7-delta)+1)==15-2*delta<off
            count+=1
        if delta>=2:
            skip=delta==3
            jd=1+skip
            assert 7-delta+jd<=6
            assert 4+(3-delta)+jd+1<=7
            assert 7-delta>=4
    assert count==10


if __name__=="__main__":
    mode,=sys.argv[1:]
    assert mode in ("standard","direct")
    budgets()
    roles(mode)
    print("rank-one reverse core: 10 pole-count cases and true scalar/marked degree caps")
    print("392 unskipped quintic/quartic and 1470 skipped quartic Gauss primitive roles at two split primes")
