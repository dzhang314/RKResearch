from fractions import Fraction as F
from functools import cache
from itertools import product

n=7
A=tuple(
    tuple(int((r==1 and c==0) or (r==2 and c==1) or (r>=3 and c==2))
          +(r-2 if r>=3 and c==0 else 0) for c in range(n))
    for r in range(n))
b=(1,0,0,-1,3,-3,1)
S=[[F(r==c) for c in range(n)] for r in range(n)]
I=[r.copy() for r in S]
S[2][1]=S[2][2]=F(1,2)
I[2][1],I[2][2]=-1,2

def row(x,M):
    return tuple(sum(a*b for a,b in zip(x,c)) for c in zip(*M))

def mv(M,v):
    return tuple(sum(a*b for a,b in zip(r,v)) for r in M)

Ap=tuple(row(row(r,A),I) for r in S)
bp=row(b,I)
assert all(Ap[i][j]==0 for i,j in product(range(n),repeat=2) if i<=j)
c=mv(A,[1]*n)
assert c==(0,1,1,2,3,4,5) and c==mv(Ap,[1]*n)
Ac=mv(A,c)
e3=tuple(x-y for x,y in zip(Ac,mv(A,Ac)))
assert e3==(0,0,1,0,0,0,0)
assert sum(bi*ci**3*ai for bi,ci,ai in zip(b,c,mv(A,e3)))==6

T={1:((),)}
for size in range(2,10):
    pool=[(k,t) for k in range(1,size) for t in T[k]]
    def fill(rem,i=0):
        if not rem:
            yield ()
        for j in range(i,len(pool)):
            k,t=pool[j]
            if k>rem: break
            for forest in fill(rem-k,j):
                yield (t,)+forest
    T[size]=tuple(sorted({tuple(sorted(t)) for t in fill(size-1)}))
assert tuple(map(len,T.values()))==(1,1,2,4,9,20,48,115,286)

@cache
def phi(t,M):
    v=(1,)*n
    for u in t:
        v=tuple(x*y for x,y in zip(v,mv(M,phi(u,M))))
    return v

changes=[]
for size,trees in T.items():
    for t in trees:
        dz=sum(x*y for x,y in zip(bp,phi(t,Ap)))-sum(x*y for x,y in zip(b,phi(t,A)))
        if dz:
            changes.append((size,t,dz))
assert len(changes)==1 and changes[0][0]==9 and changes[0][2]==-3
print("200 rooted elementary weights agree through size eight; one change at size nine: -3.")
