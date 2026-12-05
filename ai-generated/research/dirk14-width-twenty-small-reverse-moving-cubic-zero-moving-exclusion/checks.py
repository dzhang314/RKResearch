from itertools import combinations
from math import comb, isqrt, prod
import sys


def pairs(R, d, marks, p, mode):
    # Affine primitive coefficients (J1,-J0) of x-sigma.
    xs = (*R, *marks)
    iv = [0] + [pow(j, -1, p) for j in range(1, 8)]
    if mode == "standard":
        f = [1]
        for x in xs:
            g = [0] * (len(f)+1)
            for j, a in enumerate(f):
                g[j] -= x*a
                g[j+1] += a
            f = [a % p for a in g]
        J = [sum(a*pow(d,j+k+1,p)*iv[j+k+1]
                 for j,a in enumerate(f)) % p for k in range(2)]
    else:
        J = [0,0]
        for j in range(len(xs),-1,-1):
            a = (-1)**(len(xs)-j)*sum(prod(x) for x in
                                      combinations(xs,len(xs)-j))
            J = [(d*v+a*iv[j+k+1])%p for k,v in enumerate(J)]
        J = [v*pow(d,k+1,p)%p for k,v in enumerate(J)]
    return J[1],-J[0]


def roles(mode):
    data = (
        (1000291,(139607,242065,320021,500146,680271,758227,860685)),
        (1000381,(39564,256283,284197,500191,716185,744099,960818)),
    )
    L = [(-1)**j*comb(7,j)*comb(7+j,j) for j in range(8)]
    for p,roots in data:
        assert all(p%j for j in range(2,isqrt(p)+1))
        assert len(roots)==len(set(roots))==7 and 0 not in roots and 1 not in roots
        assert L[-1]%p and all(p%j for j in range(2,8))
        ev=lambda f,x:sum(a*pow(x,j,p) for j,a in enumerate(f))%p
        derivative=[j*L[j] for j in range(1,8)]
        assert all(not ev(L,x) and ev(derivative,x) for x in roots)
        n=0
        for R in combinations(roots,3):
            for d in roots:
                a,b=pairs(R,d,(d,),p,mode)
                for e in roots:
                    if d == e: continue
                    c,v=pairs(R,e,(d,e),p,mode)
                    assert (a*v-b*c)%p
                    n+=1
        assert n==1470


def census():
    for k in range(3):
        for r in range(1,4):
            for d in range(k+1):
                for m in range(1,k-d+2):
                    bound=20-(r+d)-m-7-(k-d-(m-1))
                    assert bound>=10-r
                    assert bound+(r==3)>=8
        for r in range(1,5):
            for d in range(k+1):
                bound=20-(r+d)-7-(k-d)
                assert bound>=11-r
                assert bound+(r==4)>=8
    assert 7-2-1>=4
    assert 3+4==7
    assert 3+2<=6 and 3+3<=6
    assert 3+2+1<=7 and 3+3+1==7


if __name__ == "__main__":
    mode,=sys.argv[1:]
    assert mode in ("standard","direct")
    census()
    roles(mode)
    print("moving cubic: actual separate-mask and common-fibre counts and receiver degrees")
    print("1470 Gaussian-only cubic affine two-receiver roles at each of two split primes")
