from itertools import combinations
from math import comb, isqrt, prod
import sys


def append_root(a,x,p):
    b=[0]*(len(a)+1)
    for j,c in enumerate(a):
        b[j]-=x*c
        b[j+1]+=c
    return [v%p for v in b]


def test(p,roots,mode):
    L=[(-1)**j*comb(7,j)*comb(7+j,j) for j in range(8)]
    assert all(p%j for j in range(2,isqrt(p)+1))
    assert L[-1]%p and all(p%j for j in range(2,8))
    assert len(roots)==len(set(roots))==7 and 0 not in roots and 1 not in roots
    ev=lambda f,x:sum(q*pow(x,j,p) for j,q in enumerate(f))%p
    assert all(not ev(L,r) and ev([j*L[j] for j in range(1,8)],r) for r in roots)
    iv=[0]+[pow(j,-1,p) for j in range(1,8)]
    counts=[0,0]
    for m in (2,3):
        for flag in (0,1):
            for chosen in combinations(roots,m-flag):
                for d in roots:
                    for beta in (None,*[x for x in roots if x!=d]):
                        xs=(*chosen,d) if beta is None else (*chosen,d,beta)
                        if mode=="standard":
                            a=[1]
                            for x in xs:
                                a=append_root(a,x,p)
                            J=[sum(c*pow(d,j+k+1,p)*iv[j+k+1]
                                   for j,c in enumerate(a))%p for k in range(2+flag)]
                            F=(J[2],-2*J[1],J[0]) if flag else (J[1],-J[0])
                            assert F[0]%p and sum(F)%p
                        else:
                            for s in (0,1):
                                factors=(*xs,*([s]*(1+flag)))
                                q=0
                                for j in range(len(factors),-1,-1):
                                    a=(-1)**(len(factors)-j)*sum(prod(t) for t in combinations(factors,len(factors)-j))
                                    q=(d*q+a*iv[j+1])%p
                                assert d*q%p
                        counts[flag]+=1
    assert counts==[2744,1372]


if __name__=="__main__":
    mode,=sys.argv[1:]
    assert mode in ("standard","direct")
    test(1000291,(139607,242065,320021,500146,680271,758227,860685),mode)
    test(1000381,(39564,256283,284197,500191,716185,744099,960818),mode)
    print("all 4116 rank-four complement role polynomials are nonzero at 0 and 1 at 1000291 and 1000381")
    print("2744 at most linear plus 1372 at most quadratic; at most 5488 real roots")
