#!/usr/bin/env python3
"""One fixed p=19 ordered-pair multiplication determinant, source-only gate."""

from hashlib import sha256
import json
from math import comb
from pathlib import Path
import sys

P = 19
M = 6
L = 5
N = M*L
W = (28, -504, 3150, -9240, 13860, -10296, 3003)


def require(ok, text):
    if not ok:
        raise RuntimeError(text)


def pin(repo):
    rows = Path(__file__).with_name("PINNED.tsv").read_text(encoding="utf-8").splitlines()
    require(len(rows) == 3 and rows[0] == "packet\tmanifest_sha256", "pin shape")
    seen = set()
    for row in rows[1:]:
        name, checked = row.split("\t")
        require(Path(name).name == name and name not in seen and len(checked) == 64,
                "invalid packet pin")
        seen.add(name)
        folder = repo / "ai-generated" / "research" / name
        raw = (folder / "SHA256SUMS").read_bytes()
        require(sha256(raw).hexdigest() == checked, "manifest pin: " + name)
        leaves = set()
        for line in raw.decode("utf-8").splitlines():
            h, leaf = line.split("  ", 1)
            require(Path(leaf).name == leaf and leaf not in leaves and len(h) == 64,
                    "invalid payload pin: " + name)
            leaves.add(leaf)
            require(sha256((folder / leaf).read_bytes()).hexdigest() == h,
                    "payload pin: " + name + "/" + leaf)
        require("README.md" in leaves, "missing pinned actual proof")
    return len(seen)


def legendre(n):
    return [(-1)**(n-k)*comb(n,k)*comb(n+k,k) for k in range(n+1)]


def source():
    l6, l7 = legendre(6), legendre(7)
    hp = [(l6[k] if k < len(l6) else 0)+l7[k] for k in range(1, 8)]
    full = [hp[k]+14*l7[k] if k < len(hp) else 14*l7[k] for k in range(8)]
    require(l6[0]+l7[0] == 0 and full == [0]+[16*w for w in W],
            "exact W6 coefficient lineage")
    require(P == 19 and M == 6 and L == 5 and N == 30 and all(P % d for d in range(2, 5)),
            "fixed ground and matrix dimensions")
    require(all(d % P for d in range(2, 8)) and W[-1] % P, "required domain units")
    return [(pow(W[-1], -1, P)*x) % P for x in W]


def apmul(x, y, w):
    z = [0]*(2*M-1)
    for i,a in enumerate(x):
        for j,b in enumerate(y):
            z[i+j] = (z[i+j]+a*b) % P
    for h in range(len(z)-1, M-1, -1):
        d = z[h]
        for i in range(M+1):
            z[h-M+i] = (z[h-M+i]-d*w[i]) % P
    require(not any(z[M:]), "A monic normal form")
    return z[:M]


def raw_hull(w):
    # (W(T)-W(A))/(T-A), coefficient vectors in A, including the monic T^5 term.
    d = [[w[j+i+1] if j+i+1 <= M else 0 for i in range(M)] for j in range(L+1)]
    require(d[-1] == [1]+[0]*(M-1), "T monic quotient")
    # Exact two-variable multiplication in the unreduced polynomial ring.
    got = {}
    for j, row in enumerate(d):
        for i, a in enumerate(row):
            got[(i,j+1)] = (got.get((i,j+1),0)+a) % P
            got[(i+1,j)] = (got.get((i+1,j),0)-a) % P
    goal = {}
    for k,x in enumerate(w):
        goal[(0,k)] = (goal.get((0,k),0)+x) % P
        goal[(k,0)] = (goal.get((k,0),0)-x) % P
    require({q:x for q,x in got.items() if x} == {q:x for q,x in goal.items() if x},
            "ordered root-pair monic quotient multiply-back")
    return d


def reduced_gate(w,d):
    # g(A,T) uses the polynomial quotient of W(X) by X-T, then divides the
    # primitive at A by A^2 before evaluation. Independently check synthetic form.
    q = [None]*M
    relative = [0]*M
    relative[0] = 1
    q[M-1] = relative
    for j in range(M-2,-1,-1):
        q[j] = [w[j+1]]+q[j+1][:M-1]
    require(all(q[i] == [w[r+i+1] if r+i+1 <= M else 0 for r in range(M)]
                for i in range(M)), "role synthetic and divided-difference equality")
    raw = [[q[i][j]*pow(i+2,-1,P) % P for i in range(M)] for j in range(L+1)]
    for j in range(L):
        product = apmul(raw[L], d[j], w)
        raw[j] = [(u-v) % P for u,v in zip(raw[j],product)]
    return raw[:L]


def op_a(v,w):
    out = []
    for t in range(L):
        row = v[t*M:(t+1)*M]
        out.extend(((row[i-1] if i else 0)-row[-1]*w[i]) % P for i in range(M))
    return out


def op_t(v,w,d):
    groups = [v[t*M:(t+1)*M] for t in range(L)]
    out = []
    for j in range(L):
        last = apmul(groups[-1],d[j],w)
        out.extend(((groups[j-1][i] if j else 0)-last[i]) % P for i in range(M))
    return out


def gate_action(v,w,d,g):
    out = [0]*N
    for j in range(L-1,-1,-1):
        out = op_t(out,w,d)
        row = [0]*N
        for i in range(M-1,-1,-1):
            row = op_a(row,w)
            row = [(x+g[j][i]*y) % P for x,y in zip(row,v)]
        out = [(x+y) % P for x,y in zip(out,row)]
    return out


def eliminate(cols):
    aug = [list(row)+[int(k == 0)] for k,row in enumerate(zip(*cols))]
    rank, det = 0,1
    for j in range(N):
        pivot = next((i for i in range(rank,N) if aug[i][j]),None)
        if pivot is None:
            continue
        if rank != pivot:
            aug[pivot],aug[rank] = aug[rank],aug[pivot]
            det = -det
        d = aug[rank][j]
        det = det*d % P
        di = pow(d,-1,P)
        aug[rank] = [di*x % P for x in aug[rank]]
        for i in range(N):
            if i != rank and aug[i][j]:
                x = aug[i][j]
                aug[i] = [(u-x*v) % P for u,v in zip(aug[i],aug[rank])]
        rank += 1
    if rank != N:
        return rank,0,None
    require(all(row[:N] == [int(i==j) for j in range(N)] for i,row in enumerate(aug)),
            "full-rank pivot identity")
    return rank,det % P,[row[-1] for row in aug]


def inverse_product(g, y, w, d):
    # Independent product of actual coefficient rows, followed by monic reductions.
    rows = [[0]*M for _ in range(2*L-1)]
    for i in range(L):
        for j in range(L):
            product = apmul(g[i],y[j*M:(j+1)*M],w)
            rows[i+j] = [(a+b) % P for a,b in zip(rows[i+j],product)]
    for j in range(len(rows)-1,L-1,-1):
        top = rows[j]
        for k in range(L):
            product = apmul(top,d[k],w)
            rows[j-L+k] = [(a-b) % P for a,b in zip(rows[j-L+k],product)]
        rows[j] = [0]*M
    return [x for row in rows[:L] for x in row]


def compact(data):
    return json.dumps(data,sort_keys=True,separators=(",",":"))


def main():
    require(len(sys.argv) == 2, "usage: selector.py REPO_ROOT")
    pin_count = pin(Path(sys.argv[1]).resolve(strict=True))
    w = source()
    d = raw_hull(w)
    g = reduced_gate(w,d)
    cols = [gate_action([int(i==j) for i in range(N)],w,d,g) for j in range(N)]
    rank,det,y = eliminate(cols)
    checked = y is not None
    if checked:
        require(inverse_product(g,y,w,d) == [1]+[0]*(N-1),
                "algebra inverse independent multiply-back")
    print(compact({"prime":P,"ordered_role_degree":N,"fixed_hull_ascending":w,
                   "input_pins":pin_count,"rank":rank,"determinant":det,
                   "inverse_checked":checked,"inverse_ascending_T_then_A":y,
                   "matrix_columns_sha256":sha256((compact(cols)+"\n").encode("ascii")).hexdigest()}))


if __name__ == "__main__":
    main()
