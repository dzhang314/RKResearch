"""Check only the already observed h13 coefficient triples. No reconstruction."""
from ast import literal_eval
from hashlib import sha256
from pathlib import Path
import re
import sys

INPUT = {
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-transverse-pilot/receipt.txt": "21e2aa96e4cf47f74bb6f8f0d6d1d4b9aa3296ab51f4a08925e2f8dc24825998",
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-two-column-syzygy-selector/receipt.txt": "fd2360dafd4b94745e8cc687891062bc597632f9f87b117edf134a2321f79ec2",
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-plane-reverse-selector/receipt.txt": "bfec9babe991452bfcc1c97af87b4127eef4a013ae4156d45f6763eea1523dc0"
}
P, N = 47, 13
assert __debug__ and len(sys.argv) <= 2
base = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parent.parent
receipts = {}
for path, digest in INPUT.items():
    raw = (base / path).read_bytes()
    assert sha256(raw).hexdigest() == digest, path
    receipts[path.split("/")[-2].split("-local47-")[1]] = raw.decode("ascii")

pilot = receipts["rank-zero-fixed-degree-thirteen-transverse-pilot"]
m = re.match(r"one pinned scale/r pair (\([^()]+\)) (\([^()]+\)) canonical F=0,", pilot)
assert m
h, r = (literal_eval(s) for s in m.groups())
assert h == (9, 7, 22, 20, 44, 26, 12, 14, 41, 43, 40, 30, 1, 1)
assert r == (34, 30, 13, 11, 24, 39, 40, 27, 4, 34, 31, 34, 40)
assert "canonical M row-major exact residue coordinates " + str(((),) * 12) in pilot

def tail(s, p):
    rows = [row[len(p):] for row in s.splitlines() if row.startswith(p)]
    assert len(rows) == 1
    return literal_eval(rows[0])

one = receipts["rank-zero-fixed-degree-thirteen-two-column-syzygy-selector"]
two = receipts["rank-zero-fixed-degree-thirteen-plane-reverse-selector"]
assert "PAID three exact B3/B4 plane pivots at the fixed coordinate" in two
a = tail(one, "common primitive Delta,U,V residues: ")
b, c = [tail(two, "exact triple " + name + " ((11, 2), (11, 2), (11, 2)) fixed residues ")
        for name in ("B1", "B2")]
assert all(len(triple) == 3 and all(len(f) == N and all(type(x) is int and 0 <= x < P for x in f)
                                   for f in triple) for triple in (a, b, c))

zero = (0,) * N

def scale(s, f):
    return tuple(s*x % P for x in f)

def add(*fs):
    return tuple(sum(row) % P for row in zip(*fs, strict=True))

def prod(f, g):
    w = [0] * (2*N-1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            w[i+j] += x*y
    for j in range(2*N-2, N-1, -1):
        k = w[j] % P
        for i in range(N):
            w[j-N+i] = (w[j-N+i]-k*h[i]) % P
    return tuple(x % P for x in w[:N])

d, ua, va = a
assert any(d) and scale(2, b[0]) == scale(10, c[0]) == d
d1 = 20*pow(132, -1, P) % P
assert d1 == 3
l = (ua, scale(2, b[1]), scale(10, c[1]), d, zero)
q = (add(va, scale(d1, d)), scale(2, b[2]), scale(10, c[2]), zero, d)

def at_half(f):
    y = zero
    for x in reversed(f):
        y = add(scale(24, y), x)
    return y

mid = at_half(l), at_half(q)
assert any(mid[0]) or any(mid[1])
for name, z in zip(("L", "Q"), mid, strict=True):
    print("midpoint", name, z)

def rem(f, a, b):
    u = v = zero
    for x in reversed(f):
        u, v = add(x, scale(-b, v)), add(u, scale(-a, v))
    independent = (add(f[0], scale(-b, f[2]), scale(a*b, f[3]), scale(b*(b-a*a), f[4])),
                   add(f[1], scale(-a, f[2]), scale(a*a-b, f[3]), scale(-a*a*a+2*a*b, f[4])))
    assert (u, v) == independent
    return u, v

for monic in ((8, 34), (-10, 43)):
    (u0, u1), (v0, v1) = rem(l, *monic), rem(q, *monic)
    det = add(prod(u0, v1), scale(-1, prod(v0, u1)))
    assert any(det)
    print("quadratic determinant", monic, det)
