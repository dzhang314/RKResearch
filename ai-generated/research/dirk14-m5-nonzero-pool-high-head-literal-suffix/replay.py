#!/usr/bin/env python3
"""Independent exact row and simultaneous-class arithmetic; not RK examples."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import permutations
from os import environ
from pathlib import Path
here=Path(__file__).resolve().parent
repo=Path(environ.get("RK_M5_REPO",here.parents[2]))
for line in (here/"FLOOR.tsv").read_text().splitlines()[1:]:
    path,digest=line.split("\t")
    assert sha256((repo/path).read_bytes()).hexdigest()==digest,path
print("Unrestricted characteristic-zero width floor source verified.")

for u,y in [(F(3,5),F(2,7)),(F(-1,7),F(5,6)),(F(1,5),F(2,5)),(F(1,5),F(3,5))]:
    bj,br,bs=F(-2,11),F(3,7),F(1,56)
    A=y*(2*y-3*u)/(6*(y-u))
    Aj=br*y**3/(6*bj*u*(y-u))
    As=br*y*(3*u-y)/(6*u*bs)
    assert Aj and br*A+bj*Aj+bs*As==br*y
    assert br*y*A+bj*u*Aj==br*y*y/2
    assert br*y*y*A+bj*u*u*Aj==br*y**3/3
    assert br*y**3*A+bj*u**3*Aj-br*y**4/4==br*y**3*(y-2*u)/12
print("Literal second-proper D1, D2, D3 and D4 agree exactly, including zero terminal/defect factors.")

def rank(A):
    A=[list(map(F,row)) for row in A]; k=0
    for j in range(len(A[0])):
        i=next((i for i in range(k,len(A)) if A[i][j]),None)
        if i is None:continue
        A[i],A[k]=A[k],A[i]; p=A[k][j]
        for i in range(k+1,len(A)):
            q=A[i][j]/p
            A[i]=[x-q*y for x,y in zip(A[i],A[k])]
        k+=1
        if k==len(A):break
    return k

P=F(2)
for kap,v,z in [(F(1),[0,2,-1,3],[0,0,3,3]),(F(0),[0,2,0,2],[0,0,-2,3])]:
    v,z=list(map(F,v)),list(map(F,z))
    b=list(map(F,[1,-2,0,0]))
    assert [x*(x-P) for x in v]==[kap*t for t in z]
    assert all(sum(B*t for B,t in zip(b,r))==0 for r in (z,[x*t for x,t in zip(v,z)],[t*t for t in z]))
    assert all(sum(B*x**k for B,x in zip(b,v))==F(0)**k-2*P**k for k in range(5))
    A=[[1,a,t] for a,t in zip(v,z)]
    assert rank([r+[a*t] for r,a,t in zip(A,v,z)])==4
    active=(A[0],A[1])
    count=0
    for order in permutations(range(4)):
        prefix=[A[i] for i in order]
        car=[next(j for j in range(1,5) if rank(prefix[:j]+[row])==rank(prefix[:j])) for row in active]
        if car[0]==car[1]:
            count+=1
            assert set(order[:2])=={2,3}
    assert count==4
    print(f"kappa={kap}: 4/24 exact simulated orders have simultaneous carriers, all with both zero-mass classes first.")
