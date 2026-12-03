"""Independently check every possible Lobatto stop with a quartic and zero partner."""
from itertools import combinations, permutations
from math import comb, isqrt

p = 1033
assert all(p % n for n in range(2, isqrt(p) + 1))
# Rodrigues' shifted Legendre L8 = (1/8!) d^8 [Y^8 (Y-1)^8].
L = [(-1)**(8-j)*comb(8,j)*comb(8+j,8) for j in range(9)]
D = [j*L[j] % p for j in range(1,9)]
def ev(c, x):
    v = 0
    for a in reversed(c):
        v = (v*x+a) % p
    return v
proper = [u for u in range(p) if ev(D,u)==0]
assert len(proper)==7 and 0 not in proper and 1 not in proper and D[7] != 0
grid = proper + [1]
def right(v,j):
    return [pow(v,k+j+1,p)*pow(k+j+1,-1,p)%p for k in range(5)]
def left(s,j):
    # integral_s^1 (1-Y)^j Y^k dY in the reflected coordinate.
    return [sum((-1)**i*comb(j,i)*(1-pow(s,k+i+1,p))*pow(k+i+1,-1,p)
                for i in range(j+1))%p for k in range(5)]
def select(x):
    return [pow(x,k,p) for k in range(5)]
def det(M):
    T = [row.copy() for row in M]
    result = 1
    for i in range(5):
        pos = next((j for j in range(i,5) if T[j][i]%p),None)
        if pos is None:
            return 0
        if i != pos:
            T[i],T[pos]=T[pos],T[i]
            result=-result
        d=T[i][i]%p
        result=result*d%p
        for j in range(i+1,5):
            c=T[j][i]*pow(d,-1,p)%p
            for k in range(i+1,5):
                T[j][k]=(T[j][k]-c*T[i][k])%p
    return result%p

def product(tests,expected):
    a,n=1,0
    for test in tests:
        v=det(test)
        assert v
        a=(a*v)%p
        n+=1
    assert n==expected
    return n,a

def two_missing():
    for v,r in permutations(grid,2):
        row=[(a-v*b)%p for a,b in zip(right(r,2),right(r,1))]
        for u,w in combinations([s for s in grid if s not in (v,r)],2):
            yield [right(v,1),right(v,2),row,select(u),select(w)]

def one_missing():
    for s,v,u in permutations(proper,3):
        yield [left(s,1),left(s,2),right(v,1),right(v,2),select(u)]

def early_unit():
    for v in proper:
        yield [left(0,1),left(0,2),right(v,0),right(v,1),right(v,2)]

print("Split prime:",p,"proper reflected roots:",proper)
for label,tests,count in (("two missing",two_missing(),840),
    ("one missing",one_missing(),210),("early unit",early_unit(),7)):
    n,a=product(tests,count)
    print(f"{label}: {n} nonsingular matrices; product {a}")
