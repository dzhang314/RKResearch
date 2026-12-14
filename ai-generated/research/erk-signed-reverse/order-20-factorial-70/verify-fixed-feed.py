#!/usr/bin/env python3
"""Replay the exact arithmetic inputs to the ERK20 fixed-feed rigidity proof.

No rooted-tree enumeration or re-verification of baseline order 20. The
existing block certificate establishes baseline order; this script checks
the head/tail ranks, low-order defect support and signed moment data.
"""
from collections import defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
import json
from subprocess import check_output
import sys

repo = sys.argv[1] if len(sys.argv) > 1 else "."
ref = "b87469f307f8cbc24cf62bb2fce74f7e6ca613fe"
path = "ai-generated/research/erk-signed-reverse/order-20-factorial-70/tableau-20-factorial-70.json"
raw = check_output(["git", "-C", repo, "show", f"{ref}:{path}"])
assert sha256(raw).hexdigest() == "172b4074ca84dc5546907eacc434780a980662b1bfaa51c99e6b43ecab2e5e44"
data = json.loads(raw)
head, tail, n = 27, 43, 70
assert len(data["A"]) == n and len(data["b"]) == n
assert all(len(row) == i for i, row in enumerate(data["A"]))
A = [list(map(Q, row)) + [Q(0)] * (n-i) for i, row in enumerate(data["A"])]
b = list(map(Q, data["b"]))
c = [sum(row) for row in A]
H, B, T = [row[:head] for row in A[:head]], [row[:head] for row in A[head:]], [row[head:] for row in A[head:]]
C_H, C_S, b_S = c[:head], c[head:], b[head:]
dot = lambda u, v: sum(a*b for a, b in zip(u, v, strict=True))
act = lambda M, v: [dot(row, v) for row in M]
had = lambda u, v: [a*b for a, b in zip(u, v, strict=True)]
powers = lambda v, k: [a**k for a in v]

def insert(D, vector):
    vector = list(vector)
    for i, v in sorted(D.items()):
        if vector[i]:
            vector = [a-vector[i]*b for a, b in zip(vector, v, strict=True)]
    i = next((i for i, a in enumerate(vector) if a), None)
    if i is None:
        return None
    vector = [a/vector[i] for a in vector]
    D[i] = vector
    return vector

def basis(vectors):
    D = {}
    for v in vectors:
        insert(D, v)
    return list(D.values())

# All genuine raw head weights up to the grade, by extension and rooted sum.
E = [[[Q(1)] * head]]
for j in range(1, 9):
    E.append(basis(E[-1] + [act(H, v) for v in E[-1]] +
                   [had(u, v) for i in range(1, j) for u in E[i] for v in E[j-i]]))
assert list(map(len, E)) == [1,2,4,6,9,11,15,22,27]

# Observable rows: only each newly added grade needs the next two actions.
Tcols = list(zip(*T, strict=True))
D = {}
new = [insert(D, b_S)]
ranks = [len(D)]
for _ in range(10):
    fresh = []
    for u in new:
        for w in ([dot(u, t) for t in Tcols], had(u, C_S)):
            z = insert(D, w)
            if z is not None:
                fresh.append(z)
    new = fresh
    ranks.append(len(D))
assert ranks == [1,2,4,6,9,11,15,22,27,35,43]

# True normalized head defect flag. Paid suffix defects vanish below grade ten.
G = [[], []]
for j in range(2, 10):
    q = [j*a-b for a, b in zip(act(H, powers(C_H, j-1)), powers(C_H, j), strict=True)]
    G.append(basis(G[-1] + [act(H, v) for v in G[-1]] +
                   [had(C_H, v) for v in G[-1]] + [q] +
                   [had(u, v) for i in range(2, j-1) for u in G[i] for v in G[j-i]]))
assert list(map(len, G)) == [0,0,1,2,4,5,8,14,18,24]
for j in range(1, 10):
    assert not any(j*a-b for a, b in
                   zip(act(A[head:], powers(c, j-1)), powers(C_S, j), strict=True))
    assert all(not any(act(B, v)) for v in G[j-1])

IH, IS = defaultdict(list), defaultdict(list)
for i, x in enumerate(C_H, 1):
    IH[x].append(i)
for i, x in enumerate(C_S, head+1):
    IS[x].append(i)
active = {x for x in IS if len(IH[x]) > 1 and
          (len(IS[x]) > 1 or not b[IS[x][0]-1])}
x0, x1, x2, x3, x4 = map(Q, ("-1/2", "1/3", "1/2", "2/3", "3/2"))
assert active == {x0,x1,x2,x3,x4}

def verify_axes(j, rows, axes):
    frozen = set(rows) - set(axes)
    assert all(not v[i-1] for i in frozen for v in G[j])
    assert len(basis([[v[i-1] for i in rows] for v in G[j]])) == len(axes)

for x, axes in ((x1,[2,4]),(x2,[6]),(x3,[3])):
    verify_axes(3, IH[x], axes)
    masses = [b[i-1] for i in IS[x]]
    assert all(sum(subset) for k in range(1, len(masses)+1) for subset in combinations(masses,k))

for x, rows, axes in ((x0,[15,26],[15]),(x1,[14,19,24],[14]),
                      (x2,[9,18],[9,18]),(x3,[13,20,25],[13])):
    verify_axes(7, rows, axes)
    masses = [b[i-1] for i in IS[x]]
    assert sum(u < 0 for u in masses) == 1 and sum(masses) < 0
    assert all(masses)

verify_axes(6, [12,27], [12])
assert IS[x4] == [34,49,56]
M = -b[33]
assert 1 < M < 2 and b[48] == 1 and b[55] == 1
verify_axes(8, [19,24], [19])
verify_axes(8, [20,25], [20])
print("Head profile ranks, grades 0 through 8:", list(map(len,E)))
print("Suffix observer ranks, lengths 0 through 10:", ranks)
print("All normalized suffix defects through grade 9 vanish.")
print("Five shear fibers, idempotent restrictions and signed masses exact.")
print("The sole exceptional negative mass is -M, with M =", M)
