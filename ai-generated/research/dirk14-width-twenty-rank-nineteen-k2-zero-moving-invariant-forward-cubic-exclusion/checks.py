from itertools import combinations, permutations
from math import comb, isqrt, prod
import sys


def cardinal(mode):
    L=[(-1)**j*comb(7,j)*comb(7+j,j) for j in range(8)]
    data=(
        (643,(69,101,265,322,379,543,575)),
        (673,(122,129,309,337,365,545,552)),
    )
    for p,roots in data:
        assert all(p%j for j in range(2,isqrt(p)+1))
        assert L[-1]%p and all(p%j for j in range(2,8))
        assert len(roots)==len(set(roots))==7 and 0 not in roots and 1 not in roots
        ev=lambda f,x:sum(q*pow(x,j,p) for j,q in enumerate(f))%p
        assert all(not ev(L,r) and ev([j*L[j] for j in range(1,8)],r) for r in roots)
        iv=[0]+[pow(j,-1,p) for j in range(1,8)]
        n=0
        for a,b in permutations(roots,2):
            xs=tuple(r for r in roots if r!=b)
            if mode=="standard":
                f=[1]
                for x in xs:
                    g=[0]*(len(f)+1)
                    for j,c in enumerate(f):
                        g[j]-=x*c
                        g[j+1]+=c
                    f=[u%p for u in g]
                value=sum(q*pow(a,j+1,p)*iv[j+1] for j,q in enumerate(f))%p
            else:
                z=0
                for j in range(6,-1,-1):
                    c=(-1)**(6-j)*sum(prod(x) for x in combinations(xs,6-j))
                    z=(a*z+c*iv[j+1])%p
                value=a*z%p
            assert value
            n+=1
        assert n==42


def degrees():
    count=0
    for delta in range(5):
        n=16-delta
        assert 10-delta+4==n-2
        assert (14-2*delta<=n-6)==(delta==4)
        assert (15-2*delta<=n-5)==(delta==4)
        for sp in range(delta+1):
            cp=delta-sp
            ext=16-sp
            assert ext-cp==n
            off=ext-delta
            assert 14-2*delta<off
            assert 15-2*delta<off
            count+=1
    assert count==15
    assert 4-(2+1)==1
    for a,b in permutations((-3,-2,-1,1,2,3),2):
        # Normalized pool b-a and zero shifted first moment:
        # the two shifted weights are b and -a.
        assert a*b + b*(-a)==0
        assert b*a*a-a*b*b==-a*b*(b-a)


if __name__=="__main__":
    mode,=sys.argv[1:]
    assert mode in ("standard","direct")
    cardinal(mode)
    degrees()
    print("weighted clean-axis guards: all 42 ordered cardinal primitives at 643 and 673")
    print("15 pole-count cases: both ordinary and missing-constant square degree caps and the good-pole charge")
