"""Exact binary-cubic exclusion at one collecting residue; no candidate scan."""
from hashlib import sha256
from itertools import permutations
from math import prod
from pathlib import Path
from runpy import run_path
from sys import argv
if not __debug__:
    raise RuntimeError("Assertions are required")
if len(argv) != 2:
    raise SystemExit("usage: python3 check_cubics.py /path/to/pinned/check.py")
path = Path(argv[1])
assert sha256(path.read_bytes()).hexdigest() == (
    "d41bd7dabbfc9d090a39781be25335bdec4c8e83a055cbb6c0155d573b0f94aa"
)
base = run_path(str(path))
p,r,h,Y=(base[k] for k in ('p','r','h','Y'))
assert (p,r,Y)==(1361,228,[425,610,752,937,1134])
def inv(x):return pow(x%p,-1,p)
def mul(a,b):
    s=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):s[i+j]=(s[i+j]+x*y)%p
    return s
def J(a,y):return sum(x*pow(y,i+1,p)*inv(i+1)for i,x in enumerate(a))%p
R=[
    mul(mul([0,1],[-r,1]),[r*r*inv(5),-r,1]),
    mul(mul([0,1],[-r,1]),[-r**3*inv(14),9*r*r*inv(14),-3*r*inv(2),1])
]
assert all(J(a,r)==J([0]+a,r)==0 for a in R)
lam={y:inv(prod(y-z for z in Y if z!=y)) for y in Y}
G={y:base['samples'](y)[0]*inv(h)%p for y in Y}
rows=[]
for j,k in ((0,0),(0,1),(1,0),(1,1)):
    rows.append([
        [sum(lam[y]*pow(y,k+i,p)*inv(G[y])*J([0]*j+a,y)
             for y in Y)%p for a in R]
        for i in range(3)
    ])
def sgn(perm):
    return (-1)**sum(x>y for i,x in enumerate(perm)for y in perm[i+1:])
def cub(idx):
    poly=[0]*4
    for perm in permutations(range(3)):
        v=mul(mul(rows[idx[0]][perm[0]],rows[idx[1]][perm[1]]),
              rows[idx[2]][perm[2]])
        for i,c in enumerate(v):poly[i]=(poly[i]+sgn(perm)*c)%p
    return poly  # ascending b powers, so also descending a powers when b=1
C0,C1=cub((0,1,2)),cub((0,1,3))
assert C0==[400,67,(-235)%p,(-20)%p]
assert C1==[229,(-498)%p,(-540)%p,(-61)%p]
S=[[0]*i+c+[0]*(2-i) for c in (C0,C1) for i in range(3)]
res=sum(sgn(perm)*prod(S[i][j]for i,j in enumerate(perm))
        for perm in permutations(range(6)))%p
assert C0[0] and C1[0] and res==651
print('Two binary cubics:',C0,C1,'resultant:',res,'mod',p)
