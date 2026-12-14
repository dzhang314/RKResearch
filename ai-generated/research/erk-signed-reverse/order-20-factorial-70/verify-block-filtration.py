#!/usr/bin/env python3
"""Read-only exact check of the defect-filtration proof for the 70-stage ERK20."""
import json
import posixpath
import sys
from fractions import Fraction as Q
from hashlib import sha256
from subprocess import check_output
from types import ModuleType, SimpleNamespace

sys.dont_write_bytecode = True
repo = sys.argv[1] if len(sys.argv) > 1 else "."
ref = "293c314c9a976fa64cf137e29c7743d92e892218"
parent = "ai-generated/research/erk-signed-reverse"
directory = parent + "/order-20-factorial-70"

def blob(path):
    return check_output(["git", "-C", repo, "show", f"{ref}:{path}"])

class Blob:
    def __init__(self, path):
        self.path = path
    def __truediv__(self, child):
        return Blob(posixpath.normpath(posixpath.join(self.path, child)))
    def read_bytes(self):
        return blob(self.path)

# Load exact tracked bytes even when the checkout is sparse. The pinned
# constructor checks its own dependency digests; this adapter writes nothing.
def spec(name, path):
    def execute(module):
        exec(compile(path.read_bytes(), path.path, "exec"), module.__dict__)
    return SimpleNamespace(name=name, path=path.path,
                           loader=SimpleNamespace(exec_module=execute))

def module(specification):
    result = ModuleType(specification.name)
    result.__file__ = specification.path
    return result

source = blob(directory + "/replay.py")
assert sha256(source).hexdigest() == "5c7bab710f6b3767014bd6ea725c05c8e035d824e4fea22bd81501ea14b2350e"
ns = {"__name__": "archived_erk20"}
exec(compile(source, directory + "/replay.py", "exec"), ns)
ns["importlib"] = SimpleNamespace(util=SimpleNamespace(
    spec_from_file_location=spec, module_from_spec=module))
literal, o = ns["build"](Blob(parent))
archive = blob(directory + "/tableau-20-factorial-70.json")
assert sha256(archive).hexdigest() == "172b4074ca84dc5546907eacc434780a980662b1bfaa51c99e6b43ecab2e5e44"
assert (json.dumps(literal, indent=2) + "\n").encode("ascii") == archive

dot, tr, mat, act, had, pad, scale, add, paid = (
    ns[k] for k in ("dot", "tr", "mat", "act", "had", "pad", "scale", "plus", "paid"))
Z, O = Q(0), Q(1)

def echelon(vectors):
    pivots = {}
    for v in vectors:
        v = list(v)
        for i in sorted(pivots):
            if v[i]:
                v = add(v, scale(pivots[i], -v[i]))
        i = next((j for j, u in enumerate(v) if u), None)
        if i is not None:
            pivots[i] = scale(v, 1 / v[i])
    return list(pivots.values())

A, A0, b0, owner = (o[k] for k in ("A", "B0", "weights", "owner"))
T, L, b, cS, D = (o[k] for k in ("T", "L", "b", "x", "FD"))
p, nf, nsuf = 20, 27, 86
AF = [r[:nf] for r in A[:nf]]
cF = [sum(r, Z) for r in AF]
assert len(A) == nf + nsuf and len(A0) == len(b0) == 70
assert all(not any(r[i:]) for i, r in enumerate(A))
assert all(not any(r[i:]) for i, r in enumerate(A0))
assert o["raw_w"] == [Z]*nf + b and len(set(owner)) == 70
assert all(paid(a) for M in (A, A0, D, T, L) for r in M for a in r)
assert all(paid(a) for a in o["raw_w"] + b0)

def fold(r):
    v = [Z]*70
    for j, a in zip(owner, r, strict=True):
        v[j] += a
    return v

assert all(fold(r) == A0[i] for r, i in zip(A, owner, strict=True))
assert fold(o["raw_w"]) == b0
assert [sum(r, Z) for r in A[nf:]] == cS
assert [r[nf:] for r in A[nf:]] == T
assert all(b[i]*T[i][j] == b[j]*L[j][i] for i in range(nsuf) for j in range(nsuf))
E = [[a**j for j in range(p)] for a in cS]
I = [[a**(j+1)/(j+1) for j in range(p)] for a in cS]
K = [add(v, scale(w, -1)) for v, w in zip(mat(T, E), I, strict=True)]
DT = D + [[Z]*nf]*(p-len(D))
assert [r[:nf] for r in A[nf:]] == [scale(v, -1) for v in mat(K, DT)]
assert all(dot(b, [a**j for a in cS]) == Q(1, j+1) for j in range(p))

# Normalized prefix defects. Only j <= 10 can be paired with a long
# reverse word. Products in the prefix are included rather than inferred
# from linear propagation or from a rank count.
G, U = {}, {}
for j in range(11):
    cp = [a**j for a in cF]
    if j < 2:
        G[j] = []
    else:
        q = add(scale(act(AF, [a**(j-1) for a in cF]), j), scale(cp, -1))
        prev = G[j-1]
        G[j] = echelon(prev + [act(AF, v) for v in prev] + [had(cF, v) for v in prev]
                       + [q] + [had(v, w) for i in range(2, j-1) for v in G[i]
                                for w in G[j-i]])
    rho = add([Q(k == j) for k in range(p)], scale(act(DT, cp), -1))
    U[j] = echelon([rho] + [act(DT, v) for v in G[j]])
assert not any(U[j] for j in range(9))
top, mid = U[9], echelon(U[9] + U[10])
assert (len(top), len(mid)) == (7, 10)

# Generate all exact-length dual word spans by the two operators, not
# by enumerating noncommuting words or any paid rooted trees.
KT, dual = tr(K), [[O]*nsuf]
counts = [0, 0, 0]
for d in range(10):
    for w in dual:
        charge = act(KT, had(b, w))
        if d <= 7:
            assert not any(charge[:p-1-d])
            counts[0] += p-1-d
        else:
            tests = mid if d == 8 else top
            assert all(not dot(charge, f) for f in tests)
            counts[d-7] += len(tests)
    if d < 9:
        dual = echelon([had(cS, v) for v in dual] + [act(L, v) for v in dual])
assert counts == [967, 270, 245]

# A rank/degree envelope alone is too loose: even X(1-X) does not
# satisfy the top test with reverse word C_S^9.
f = pad([Z, O, -O], p)
r = dot(act(KT, had(b, [a**9 for a in cS])), f)
assert r.numerator * pow(r.denominator, -1, 23) % 23 == 7
ns["verify_next"](o)  # the separately pinned unpaid-tree Bezout certificate
print("ERK20: verified 113 virtual rows, 70 physical rows.")
print("Source dimensions 7 and 10; pairings", counts, "; endpoint control 7 mod 23.")
