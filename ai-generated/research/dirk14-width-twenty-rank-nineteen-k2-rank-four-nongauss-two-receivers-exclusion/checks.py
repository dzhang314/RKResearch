from itertools import combinations, permutations
from math import comb, isqrt, prod
import sys


def coefficients(xs,d,flag,p,mode):
    iv=[0]+[pow(j,-1,p) for j in range(1,8)]
    if mode=="standard":
        a=[1]
        for x in xs:
            b=[0]*(len(a)+1)
            for j,c in enumerate(a):
                b[j]-=x*c
                b[j+1]+=c
            a=[u%p for u in b]
        J=[sum(c*pow(d,j+k+1,p)*iv[j+k+1] for j,c in enumerate(a))%p
           for k in range(2+flag)]
    else:
        J=[0]*(2+flag)
        for j in range(len(xs),-1,-1):
            c=(-1)**(len(xs)-j)*sum(prod(x) for x in combinations(xs,len(xs)-j))
            for k in range(2+flag):
                J[k]=(d*J[k]+c*iv[j+k+1])%p
        J=[c*pow(d,k+1,p)%p for k,c in enumerate(J)]
    r=(J[2],-2*J[1],J[0]) if flag else (J[1],-J[0])
    return tuple(c%p for c in r)


def resultant(a,b,flag,p,mode):
    if not flag:
        return (a[0]*b[1]-a[1]*b[0])%p
    if mode=="standard":
        t=a[2]*b[0]-b[2]*a[0]
        u=a[2]*b[1]-b[2]*a[1]
        v=a[1]*b[0]-b[1]*a[0]
        return (t*t-u*v)%p
    M=((*reversed(a),0),(0,*reversed(a)),(*reversed(b),0),(0,*reversed(b)))
    return sum((-1)**sum(t[i]>t[j] for i,j in combinations(range(4),2))*
               prod(M[j][t[j]] for j in range(4)) for t in permutations(range(4)))%p


def test(p,roots,mode):
    L=[(-1)**j*comb(7,j)*comb(7+j,j) for j in range(8)]
    assert all(p%j for j in range(2,isqrt(p)+1))
    assert all(p%j for j in range(2,8)) and L[-1]%p
    assert len(roots)==len(set(roots))==7
    ev=lambda f,x:sum(q*pow(x,j,p) for j,q in enumerate(f))%p
    assert all(not ev(L,r) and ev([j*L[j] for j in range(1,8)],r) for r in roots)
    counts=[0,0]
    for m in (2,3):
        for flag in (0,1):
            for chosen in combinations(roots,m-flag):
                for d,e in permutations(roots,2):
                    A=coefficients((*chosen,d),d,flag,p,mode)
                    B=coefficients((*chosen,d,e),e,flag,p,mode)
                    assert resultant(A,B,flag,p,mode)
                    counts[flag]+=1
    assert counts==[2352,1176]


if __name__=="__main__":
    mode,=sys.argv[1:]
    assert mode in ("standard","direct")
    test(1000291,(139607,242065,320021,500146,680271,758227,860685),mode)
    test(1000381,(39564,256283,284197,500191,716185,744099,960818),mode)
    print("two physical zero-head receivers: 2352 affine and 1176 quadratic resultant roles at both 1000291 and 1000381")
