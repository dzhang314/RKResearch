from itertools import combinations, permutations
from math import comb, isqrt, prod
import sys


def factors(xs,p):
    r=[1]
    for x in xs:
        s=[0]*(len(r)+1)
        for j,a in enumerate(r):
            s[j]-=x*a
            s[j+1]+=a
        r=[a%p for a in s]
    return r


def integration_coefficients(roots,p,mode):
    ip=[0]+[pow(j,-1,p) for j in range(1,8)]
    out=[[],[]]
    for triple in combinations(roots,3):
        for d in roots:
            for beta in (None,*[x for x in roots if x!=d]):
                xs=(*triple,d) if beta is None else (*triple,d,beta)
                if mode=="standard":
                    P=factors(xs,p)
                    B=sum(a*pow(d,j+1,p)*ip[j+1] for j,a in enumerate(P))%p
                    A=sum(a*pow(d,j+2,p)*ip[j+2] for j,a in enumerate(P))%p
                else:
                    A=B=0
                    for j in range(len(xs),-1,-1):
                        a=(-1)**(len(xs)-j)*sum(prod(q) for q in combinations(xs,len(xs)-j))
                        A=(d*A+a*ip[j+2])%p
                        B=(d*B+a*ip[j+1])%p
                    A=A*d*d%p
                    B=B*d%p
                out[int(beta is not None)].append(((A-B)%p,B))
    assert list(map(len,out))==[245,1470]
    return out


def validate(p,roots,mode):
    coeff=[(-1)**j*comb(7,j)*comb(7+j,j) for j in range(8)]
    assert all(p%j for j in range(2,isqrt(p)+1))
    assert coeff[-1]%p and all(p%j for j in range(2,8))
    assert len(roots)==len(set(roots))==7 and 0 not in roots and 1 not in roots
    ev=lambda f,x:sum(q*pow(x,j,p) for j,q in enumerate(f))%p
    assert all(not ev(coeff,r) and ev([j*coeff[j] for j in range(1,8)],r) for r in roots)
    rows=integration_coefficients(roots,p,mode)
    counts=[0,0]
    for a,b in combinations(roots,2):
        den=(6*a*b-a*a-b*b)%p
        assert den
        rho=2*a*b*(a+b)*pow(den,-1,p)%p
        for j,rs in enumerate(rows):
            for c,e in rs:
                assert (c+e*rho)%p
                counts[j]+=1
    assert counts==[5145,30870]
    counts=[0,0]
    for g,h in permutations(roots,2):
        den=(2*g+h)%p
        assert den
        B=(2*g*g-6*g*h)*pow(den,-1,p)%p
        C=g*g*h*pow(den,-1,p)%p
        for j,rs in enumerate(rows):
            for c,e in rs:
                if mode=="standard":
                    assert (c*(c-e*B)+C*e*e)%p
                elif not e:
                    assert c
                else:
                    t=-c*pow(e,-1,p)%p
                    assert (t*t+B*t+C)%p
                counts[j]+=1
    assert counts==[10290,61740]


if __name__=="__main__":
    mode,=sys.argv[1:]
    assert mode in ("standard","direct")
    validate(1000291,(139607,242065,320021,500146,680271,758227,860685),mode)
    validate(1000381,(39564,256283,284197,500191,716185,744099,960818),mode)
    print("two-dimensional forward core: exact complement integral units at 1000291 and 1000381")
    print("all 15435 unmarked and 92610 terminal-Gauss roles, including the whole quadratic quotients")
