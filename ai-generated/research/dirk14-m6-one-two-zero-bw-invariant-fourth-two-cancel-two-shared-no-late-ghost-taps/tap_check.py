from fractions import Fraction as Q
from itertools import permutations
from math import prod
from sys import argv

assert argv[1:] in ([], ["direct"])
direct = bool(argv[1:])
def solve(M, rhs):
    A = [[Q(v) for v in row] + [Q(w)] for row,w in zip(M,rhs)]
    for j in range(len(A)):
        i = next(i for i in range(j,len(A)) if A[i][j])
        A[j],A[i]=A[i],A[j]
        A[j] = [v/A[j][j] for v in A[j]]
        for i in range(len(A)):
            if i != j:
                A[i] = [x-A[i][j]*y for x,y in zip(A[i],A[j])]
    return tuple(row[-1] for row in A)

d=Q(-13,9)
cases=0
for T in permutations((Q(1,7),Q(4,9),Q(13,14)),2):
    a,b=T
    gs=(d/(a*(a-b)),d/(b*(b-a)),d/(a*b))
    roots=T+(Q(0),)
    m=tuple(tuple(t**j for t in roots) for j in range(3))
    if direct:
        raw=solve(m,(0,0,d))
        assert raw==gs
    else:
        assert tuple(sum(q*x for q,x in zip(row,gs)) for row in m)==(0,0,d)
    assert sum(q*t**3 for q,t in zip(gs,roots))==d*(a+b)
    cases+=1
for T in permutations((Q(1,7),Q(4,9),Q(13,14)),3):
    roots=T+(Q(0),)
    m=tuple(tuple(t**j for t in roots) for j in range(4))
    for lam in (Q(0),Q(7,3),T[1]+T[2]):
        z=tuple(d*(lam-sum(v for v in T if v!=t))/(t*prod(t-v for v in T if v!=t))
                for t in T)
        gs=z+(-sum(z),)
        if direct:
            assert solve(m,(0,0,d,d*lam))==gs
        else:
            assert tuple(sum(q*x for q,x in zip(row,gs)) for row in m)==(0,0,d,d*lam)
        assert sum(1 for g in z if g==0)<=1
        cases+=1
assert cases==24
print("24 exact physical two/three-receiver moment controls")
