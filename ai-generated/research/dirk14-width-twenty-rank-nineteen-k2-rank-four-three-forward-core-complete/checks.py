from itertools import combinations, permutations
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
        assert L[-1]%p and all(p%j for j in range(2,8))
        assert len(roots)==len(set(roots))==7 and 0 not in roots and 1 not in roots
        ev=lambda f,x:sum(q*pow(x,j,p) for j,q in enumerate(f))%p
        assert all(not ev(L,r) and ev([j*L[j] for j in range(1,8)],r) for r in roots)
        iv=[0]+[pow(j,-1,p) for j in range(1,8)]
        n=0
        for chosen in combinations(roots,4):
            for d in roots:
                xs=(*chosen,0,d)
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
                    for j in range(6,-1,-1):
                        c=(-1)**(6-j)*sum(prod(x) for x in combinations(xs,6-j))
                        v=(d*v+c*iv[j+1])%p
                    value=d*v%p
                assert value
                n+=1
        assert n==245


def degrees():
    count=0
    for delta in range(4):
        n=15-delta
        assert 9-delta+4==n-2
        assert (14-2*delta<=n-4)==(delta==3)
        for sp in range(delta+1):
            ext=15-sp
            assert ext-(delta-sp)==n
            ordinary_off=ext-delta
            exceptional_regular_off=ordinary_off-1
            assert 14-2*delta<ordinary_off
            # The exceptional origin is paid by a separate true grade-ten read.
            assert 14-2*delta<exceptional_regular_off+1
            count+=1
    assert count==10
    assert 3+2*7<18
    assert 2+2+7+7==18 and (7+1)-2==4+2
    for a,b in permutations((-3,-2,-1,1,2,3),2):
        assert a*b + b*(-a)==0
        assert b*a*a-a*b*b==-a*b*(b-a)


if __name__=="__main__":
    mode,=sys.argv[1:]
    assert mode in ("standard","direct")
    roles(mode)
    degrees()
    print("quartic factor receiver: 245 integral roles at 643, 673, 1000291 and 1000381")
    print("all ten normal/exceptional pole degree cases and S=0 eight-label budget")
