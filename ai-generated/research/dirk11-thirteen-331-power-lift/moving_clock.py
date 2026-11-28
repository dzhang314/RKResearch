"""Replay the moving-clock identity and its tied-clock specialization."""
import json
from itertools import combinations
from math import gcd, prod
from pathlib import Path

base = json.loads(Path(__file__).with_name("tableau-331-power32.json").read_text())
p, m, n, order = (base[k] for k in ("prime", "characteristic", "stages", "order"))
assert (p, m, n, order) == (331, 331**32, 13, 11)
a, b, c = (base[k] for k in ("A", "b", "c"))
u, v = c[1:3]
assert a[0] == [0]*n and b[1] == 0 and gcd(2*v, m) == 1

def move_clock(t):
    """Modular specialization, with physical stage 2 moved to t."""
    d = [row.copy() for row in a]
    d[1] = [t * pow(2, -1, m) % m]*2 + [0]*(n-2)
    for i in range(2, n):
        h, j, k = a[i][:3]
        j1 = j*u*(u-v)*pow(t*(t-v), -1, m) % m
        k1 = (k+j*u*(t-u)*pow(v*(t-v), -1, m)) % m
        d[i][:3] = [(h+j+k-j1-k1) % m, j1, k1]
        for r in range(3):
            assert sum(z*pow(x,r,m) for z,x in zip(d[i][:3], (0,t,v))) % m == (
                sum(z*pow(x,r,m) for z,x in zip(a[i][:3], (0,u,v))) % m)
    assert [sum(row) % m for row in d] == c[:1]+[t % m]+c[2:]
    assert all(not any(row[i+1:]) for i,row in enumerate(d))
    assert d[0][0] == 0 and gcd(d[1][1],m) == 1
    return d

# Each tree is a nondecreasing multiset of IDs of earlier trees,
# rooted at an additional vertex. Generate each multiset only once.
levels, trees, sizes, gamma = [[0]], [()], [1], [1]
for r in range(2, order+1):
    limit = len(trees)
    level = []
    def forests(left, first=0, children=()):
        if not left:
            yield children
        else:
            for j in range(first, limit):
                if sizes[j] > left:
                    break
                yield from forests(left-sizes[j], j, children+(j,))
    for f in forests(r-1):
        level.append(len(trees))
        trees.append(f)
        sizes.append(r)
        gamma.append(r*prod(gamma[j] for j in f))
    levels.append(level)
assert list(map(len, levels)) == [1,1,2,4,9,20,48,115,286,719,1842]

def verify(t):
    d = move_clock(t)
    reads = []
    for k, kids in enumerate(trees):
        w = [prod(reads[j][i] for j in kids) % m for i in range(n)]
        assert gamma[k]*sum(x*y for x,y in zip(b,w)) % m == 1, (t, k, kids)
        if sizes[k] < order:
            reads.append([sum(x*y for x,y in zip(row,w)) % m for row in d])
    c1 = [sum(row) % m for row in d]
    defect = (12*sum(z*pow(x,11,m) for z,x in zip(b,c1))-1) % m
    assert defect == base["bush12_defect"] and defect % p == 125
    return d

samples = list(range(1,32))
assert len(samples) == 3*(order-1)+1
assert all(gcd(x*(x-v), m) == 1 for x in samples)
assert all(gcd(x-y, m) == 1 for x,y in combinations(samples,2))
for t in samples:
    verify(t)
print(f"{len(samples)} unit-separated samples, {len(trees)} rooted conditions each")

tied = verify(c[4])
released = [(i+1,j+1) for i in range(n) for j in range(n) if not a[i][j] and tied[i][j]]
disappeared = [(i+1,j+1) for i in range(n) for j in range(n) if a[i][j] and not tied[i][j]]
assert released == [(6,3)] and not disappeared and tied[5][2] % (p*p) == 1655
print(f"Tied clock: {c[4]}; only newly nonzero entry A[6,3] = {tied[5][2]}")
