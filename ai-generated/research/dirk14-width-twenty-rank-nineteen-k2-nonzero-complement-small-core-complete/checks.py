from itertools import combinations, permutations
from math import comb, isqrt, prod
import sys


def append_root(a,x,p):
    b=[0]*(len(a)+1)
    for j,c in enumerate(a):
        b[j]-=x*c
        b[j+1]+=c
    return [x%p for x in b]


def integration_coefficients(roots,p,mode):
    iv=[0]+[pow(j,-1,p) for j in range(1,8)]
    result=[[],[]]
    kinds=((2,0),(2,1),(3,1))
    size={k:[0,0] for k in kinds}
    for m,flag in kinds:
        for chosen in combinations(roots,m-flag):
            for d in roots:
                for beta in (None,*[x for x in roots if x!=d]):
                    xs=(*chosen,d) if beta is None else (*chosen,d,beta)
                    if mode=="standard":
                        a=[1]
                        for x in xs:
                            a=append_root(a,x,p)
                        J=[sum(c*pow(d,j+k+1,p)*iv[j+k+1] for j,c in enumerate(a))%p for k in range(2+flag)]
                    else:
                        J=[0]*(2+flag)
                        for j in range(len(xs),-1,-1):
                            a=(-1)**(len(xs)-j)*sum(prod(c) for c in combinations(xs,len(xs)-j))
                            for k in range(2+flag):
                                J[k]=(d*J[k]+a*iv[j+k+1])%p
                        J=[y*pow(d,k+1,p)%p for k,y in enumerate(J)]
                    if flag:
                        co=(J[2]-2*J[1]+J[0],2*J[1]-2*J[0],J[0])
                    else:
                        co=(J[1]-J[0],J[0],0)
                    idx=int(beta is not None)
                    result[idx].append(tuple(x%p for x in co))
                    size[(m,flag)][idx]+=1
    assert size=={(2,0):[147,882],(2,1):[49,294],(3,1):[147,882]}
    assert list(map(len,result))==[343,2058]
    return result


def test(p,roots,mode):
    L=[(-1)**j*comb(7,j)*comb(7+j,j) for j in range(8)]
    assert all(p%j for j in range(2,isqrt(p)+1))
    assert L[-1]%p and all(p%j for j in range(2,8))
    assert len(roots)==len(set(roots))==7 and 0 not in roots and 1 not in roots
    ev=lambda f,x:sum(q*pow(x,j,p) for j,q in enumerate(f))%p
    assert all(not ev(L,r) and ev([j*L[j] for j in range(1,8)],r) for r in roots)
    rows=integration_coefficients(roots,p,mode)
    counts=[0,0]
    for a,b in combinations(roots,2):
        den=(6*a*b-a*a-b*b)%p
        assert den
        rho=2*a*b*(a+b)*pow(den,-1,p)%p
        for j,D in enumerate(rows):
            for x,y,z in D:
                assert (x+y*rho+z*rho*rho)%p
                counts[j]+=1
    assert counts==[7203,43218]
    counts=[0,0]
    for g,h in permutations(roots,2):
        den=(2*g+h)%p
        assert den
        B=(2*g*g-6*g*h)*pow(den,-1,p)%p
        C=g*g*h*pow(den,-1,p)%p
        for j,D in enumerate(rows):
            for x,y,z in D:
                # Reduce modulo rho^2+B*rho+C, testing every possible root.
                a,b=(x-z*C)%p,(y-z*B)%p
                if mode=="standard":
                    assert (a*(a-b*B)+C*b*b)%p
                elif not b:
                    assert a
                else:
                    t=-a*pow(b,-1,p)%p
                    assert (t*t+B*t+C)%p
                counts[j]+=1
    assert counts==[14406,86436]


if __name__=="__main__":
    mode,=sys.argv[1:]
    assert mode in ("standard","direct")
    test(1000291,(139607,242065,320021,500146,680271,758227,860685),mode)
    test(1000381,(39564,256283,284197,500191,716185,744099,960818),mode)
    print("small forward core: 49 new exact factor choices per complement role at 1000291 and 1000381")
    print("all 21609 unmarked and 129654 terminal-Gauss roles, including entire quadratic quotients")
