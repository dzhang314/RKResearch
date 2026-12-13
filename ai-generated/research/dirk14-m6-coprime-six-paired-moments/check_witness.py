"""Exact nonidentity check of the three-row paired fit; no search."""
import hashlib
from itertools import permutations
from math import prod
from pathlib import Path
from runpy import run_path
import sys

if not __debug__:
    raise RuntimeError("Assertions are required")
if len(sys.argv) != 2:
    raise SystemExit("usage: python3 check_witness.py /path/to/pinned/check.py")
arithmetic = Path(sys.argv[1])
assert hashlib.sha256(arithmetic.read_bytes()).hexdigest() == (
    'd41bd7dabbfc9d090a39781be25335bdec4c8e83a055cbb6c0155d573b0f94aa'
)
base = run_path(str(arithmetic))
p, r, Y, h = map(base.get, ('p', 'r', 'Y', 'h'))
assert (p, r, Y, h) == (1361, 228, [425,610,752,937,1134], 437)
G = {y: base['samples'](y)[0]*pow(h,-1,p)%p for y in Y}
lam = {y: pow(prod(y-z for z in Y if z!=y)%p,-1,p) for y in Y}
def mul(a,b):
    out = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j]=(out[i+j]+x*y)%p
    return out
R0 = mul(mul([0,1],[-r,1]),[r*r*pow(5,-1,p)%p,-r,1])
R1 = [0]+R0
def primitive(a,y):
    return sum(x*pow(y,i+1,p)*pow(i+1,-1,p) for i,x in enumerate(a))%p
assert primitive(R0,r)==primitive(R1,r)==0
rows = [
    [sum(lam[y]*pow(y,k+i,p)*primitive(a,y)*pow(G[y],-1,p)
         for y in Y)%p for i in range(3)]
    for a,k in ((R0,0),(R0,1),(R1,0))
]
assert rows == [[498,1163,143],[1163,143,1267],[1192,211,405]]
d = sum((-1)**sum(x>y for j,x in enumerate(s) for y in s[j+1:])
        *prod(rows[i][j] for i,j in enumerate(s))
        for s in permutations(range(3)))%p
assert d==400
print('Two witness moments vanish; paired determinant =',d,'mod',p)
