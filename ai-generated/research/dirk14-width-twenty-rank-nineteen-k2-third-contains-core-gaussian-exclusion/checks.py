from itertools import combinations, permutations
from math import comb, isqrt, prod
import sys


PERMUTATIONS = [
    ((-1)**sum(s[i]>s[j] for i in range(5) for j in range(i+1,5)),s)
    for s in permutations(range(5))
]


def elimination(A,p):
    A = [r[:] for r in A]
    i = 0
    for j in range(5):
        s = next((k for k in range(i,len(A)) if A[k][j]%p),None)
        if s is None:
            continue
        A[i],A[s] = A[s],A[i]
        u = pow(A[i][j]%p,-1,p)
        for k in range(i+1,len(A)):
            t=A[k][j]*u%p
            A[k]=[(a-t*b)%p for a,b in zip(A[k],A[i])]
        i+=1
    return i == 5


def direct_minors(A,p):
    for rows in combinations(A,5):
        d = sum(sign*prod(rows[i][j] for i,j in enumerate(perm))
                for sign,perm in PERMUTATIONS)
        if d%p:
            return True
    return False


def calc(mode):
    if mode=="standard":
        p, rank, expected = 673, elimination, [122,129,309,337,365,545,552]
    else:
        assert mode=="direct"
        p, rank, expected = 1321, direct_minors, [86,267,486,661,836,1055,1236]
    L7 = [(-1)**i*comb(7,i)*comb(7+i,i) for i in range(8)]
    assert all(p%i for i in range(2,isqrt(p)+1))
    assert L7[-1]%p and all(i%p for i in range(1,7))
    ev = lambda a,x: sum(c*pow(x,i,p) for i,c in enumerate(a))%p
    nodes = [z for z in range(p) if ev(L7,z)==0]
    assert nodes == expected and len(nodes)==7 and 0 not in nodes
    assert all(ev([i*L7[i] for i in range(1,len(L7))],z) for z in nodes)
    def factor(roles):
        out = [1]
        for z in roles:
            r = [0]*(len(out)+1)
            for i,q in enumerate(out):
                r[i] -= z*q
                r[i+1] += q
            out = [q%p for q in r]
        return out
    def primitive(poly,z,k=0):
        return sum(q*pow(z,i+k+1,p)*pow(i+k+1,-1,p)
                   for i,q in enumerate(poly))%p
    def coeffs(roles,poly,k,j):
        return [pow(z,j,p)*primitive(poly,z,k)*
                pow(prod(z-q for q in roles if q!=z)%p,-1,p)%p
                for z in roles]+[0]*(5-len(roles))
    checks = [0,0,0]
    for abc in combinations(nodes,3):
        v3 = factor(abc)
        for d in nodes:
            if d in abc:
                continue
            four = [*abc,d]
            v4 = factor(four)
            assert primitive(v3,d)
            checks[0] += 1
            first = [coeffs(four,v3,0,j) for j in (0,1)]+[coeffs(four,v3,1,0)]
            for e in nodes:
                if e in four:
                    continue
                assert primitive(v4,e)
                checks[1] += 1
                five = [*four,e]
                last = [coeffs(five,v4,0,j) for j in (0,1)]+[coeffs(five,v4,1,0)]
                assert rank(first+last,p)
                checks[2] += 1
    assert checks == [140,420,420]


if __name__ == "__main__":
    mode, = sys.argv[1:]
    calc(mode)
    print("Gaussian pivots: 140 fourth and 420 fifth exact primitive guards nonzero")
    print("Gaussian reciprocals: all 420 six-by-five barycentric role matrices have rank five")
