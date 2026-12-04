from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, isqrt, prod
import sys


def factor(a,b,c):
    return a*a*b*b*c*(a-b)*(a-c)*(b-c)*(2*a*a*b+a*a*c+2*a*b*b-6*a*b*c+b*b*c)


def expanded(A):
    return sum((-1)**sum(s[i]>s[j] for i in range(3) for j in range(i+1,3))*
               prod(A[i][j] for i,j in enumerate(s)) for s in permutations(range(3)))


def elimination(A,p):
    A = [r[:] for r in A]
    d = 1
    for j in range(3):
        i = next((k for k in range(j,3) if A[k][j]%p),None)
        if i is None:
            return 0
        if i!=j:
            A[i],A[j]=A[j],A[i]
            d=-d
        v=A[j][j]%p
        d=d*v%p
        for k in range(j+1,3):
            q=A[k][j]*pow(v,-1,p)%p
            A[k]=[(a-q*b)%p for a,b in zip(A[k],A[j])]
    return d


def factor_fast():
    import sympy as s
    x,a,b,c=s.symbols("x a b c")
    V=(x-a)*(x-b)
    J,K=s.integrate(V,x),s.integrate(x*V,x)
    A=s.Matrix([[J.subs(x,z),z*J.subs(x,z),K.subs(x,z)] for z in (a,b,c)])
    assert s.expand(144*A.det()-factor(a,b,c))==0


def factor_direct():
    for a,b,c in permutations((-5,-2,1,3,8),3):
        J=lambda x,k:sum(F(y*x**(j+k+1),j+k+1) for j,y in enumerate((a*b,-a-b,1)))
        assert 144*expanded([[J(z,0),z*J(z,0),J(z,1)] for z in (a,b,c)])==factor(a,b,c)


def possible_prefix():
    # A retained origin can be the first weighted event despite zero pool.
    clock=(0,3,0,5,5,6,8)
    base=(2,1,-2,0,1,1,1)
    line=(1,0,-1,0,0,0,0)
    seen=[]
    for i in range(len(clock)):
        if base[i] and clock[i] not in [clock[j] for j in seen]:
            seen.append(i)
    assert [clock[i] for i in seen[:3]] == [0,3,5]
    assert line[seen[0]] and sum(base[i] for i,z in enumerate(clock) if z==0)==0
    # A later duplicate can be visible even when its first weighted witness
    # was uncharged. That is not sufficient to evade the three-pivot test.
    clock=(2,3,3,3,4)
    base=(1,1,0,0,1)
    line=(0,0,1,-1,0)
    seen=[]
    for i in range(len(clock)):
        if base[i] and clock[i] not in [clock[j] for j in seen]:
            seen.append(i)
    assert [clock[i] for i in seen] == [2,3,4]
    assert all(not line[i] for i in seen) and any(line)


def calc(mode):
    if mode=="standard":
        p, want, det = 643,[69,101,265,322,379,543,575],elimination
        factor_fast()
    else:
        assert mode=="direct"
        p,want,det=673,[122,129,309,337,365,545,552],lambda A,p: expanded(A)%p
        factor_direct()
    assert all(p%i for i in range(2,isqrt(p)+1))
    L=[(-1)**i*comb(7,i)*comb(7+i,i) for i in range(8)]
    ev=lambda f,z:sum(q*pow(z,j,p) for j,q in enumerate(f))%p
    roots=[z for z in range(p) if ev(L,z)==0]
    assert roots==want and 0 not in roots and all(p%i for i in (2,3,4,144))
    assert L[-1]%p and all(ev([j*L[j] for j in range(1,8)],z) for z in roots)
    count=0
    for a,b in combinations(roots,2):
        for c in roots:
            if c in (a,b):
                continue
            J=lambda z,k:sum(q*pow(z,j+k+1,p)*pow(j+k+1,-1,p)
                                   for j,q in enumerate((a*b,-a-b,1)))%p
            A=[[J(z,0),z*J(z,0)%p,J(z,1)] for z in (a,b,c)]
            assert det(A,p) == factor(a,b,c)*pow(144,-1,p)%p != 0
            count += 1
    assert count==105
    possible_prefix()
    print("unanchored Gaussian primitive matrix: all 105 ordered roles nonzero")
    print("retained weighted origin and later-repeat firstness controls checked")


if __name__ == "__main__":
    mode,=sys.argv[1:]
    calc(mode)
