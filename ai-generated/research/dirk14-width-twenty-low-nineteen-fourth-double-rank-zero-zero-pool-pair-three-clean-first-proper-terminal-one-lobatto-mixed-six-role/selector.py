#!/usr/bin/env python3
"""Exact fixed six-role terminal-one scalar gate, not a parameter scan."""

from fractions import Fraction as Q
from hashlib import sha256
import json
from math import comb
from pathlib import Path
import sys

N = 7
D_DEG = 6
F_CAP = 12


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def pin_inputs(repo):
    lines = Path(__file__).with_name("PINNED.tsv").read_text(encoding="utf-8").splitlines()
    require(len(lines) == 3 and lines[0] == "packet\tmanifest_sha256", "pinned ingress")
    seen = set()
    for row in lines[1:]:
        packet, checked = row.split("\t")
        require(Path(packet).name == packet and packet not in seen and len(checked) == 64,
                "packet pin shape")
        seen.add(packet)
        folder = repo / "ai-generated" / "research" / packet
        raw = (folder / "SHA256SUMS").read_bytes()
        require(sha256(raw).hexdigest() == checked, "parent manifest: " + packet)
        leaves = set()
        for entry in raw.decode("utf-8").splitlines():
            digest, leaf = entry.split("  ", 1)
            require(Path(leaf).name == leaf and leaf not in leaves and len(digest) == 64,
                    "parent payload shape: " + packet)
            leaves.add(leaf)
            require(sha256((folder / leaf).read_bytes()).hexdigest() == digest,
                    "parent payload checksum: " + packet + "/" + leaf)
        require("README.md" in leaves, "parent theorem missing")
    return len(seen)


def norm(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def add(a,b):
    c = [Q(0)]*max(len(a),len(b))
    for i,x in enumerate(a):
        c[i] += x
    for i,x in enumerate(b):
        c[i] += x
    return norm(c)


def scale(a,s):
    return norm([s*x for x in a])


def xpow(a,n):
    return [Q(0)]*n+a if a else []


def mul(a,b):
    if not a or not b:
        return []
    c = [Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return norm(c)


def divrem(a,b):
    require(bool(b),"zero Euclidean divisor")
    c = a[:]
    q = [Q(0)]*max(0,len(a)-len(b)+1)
    while len(c) >= len(b):
        k = len(c)-len(b)
        q[k] = c[-1]/b[-1]
        for j,v in enumerate(b):
            c[j+k] -= v*q[k]
        norm(c)
    return norm(q),c


def gcdex(a,b):
    r,s = a,b
    u,v = [Q(1)],[]
    w,z = [],[Q(1)]
    while s:
        q,t = divrem(r,s)
        r,s = s,t
        u,w = w,add(u,scale(mul(q,w),-1))
        v,z = z,add(v,scale(mul(q,z),-1))
    require(bool(r),"zero gcd")
    d = 1/r[-1]
    g,u,v = scale(r,d),scale(u,d),scale(v,d)
    require(add(mul(u,a),mul(v,b)) == g,"exact Bezout multiply-back")
    qa,ra = divrem(a,g)
    qb,rb = divrem(b,g)
    require(not ra and not rb and mul(g,qa) == a and mul(g,qb) == b,
            "exact gcd division multiply-back")
    return g,u,v


def source():
    L = [Q((-1)**(N-k)*comb(N,k)*comb(N+k,k)) for k in range(N+1)]
    require(L == [-1,56,-756,4200,-11550,16632,-12012,3432] and N == 7,
            "shifted L7 convention")
    d = [k*L[k] for k in range(1,N+1)]
    require(len(d) == D_DEG+1 == 7 and d[-1] == 24024 and sum(d) == 56,
            "fixed sextic leader and endpoint derivative")
    # Columns in X of the polynomial divided difference of d(X), d(Z).
    coef = [d[j+1:] for j in range(D_DEG)]
    alt = [[d[-1]]]
    for j in range(D_DEG-2,-1,-1):
        alt.insert(0,add([d[j+1]],xpow(alt[0],1)))
    require(coef == alt,"independent polynomial quotient construction")
    for j in range(D_DEG+1):
        got = add(coef[j-1] if j else [],
                  scale(xpow(coef[j],1),-1) if j < D_DEG else [])
        goal = add([d[0]],scale(d,-1)) if j == 0 else [d[j]]
        require(got == goal,"(X-Z) quotient multiply-back")
    return d,coef


def two_forms(coef):
    global_moments = [[],[],[]]
    local_moments = [[],[]]
    for k,q in enumerate(coef):
        for j in range(3):
            global_moments[j] = add(global_moments[j],scale(q,Q(1,k+j+1)))
        for j in range(2):
            local_moments[j] = add(local_moments[j],scale(xpow(q,k+j+1),Q(1,k+j+1)))
    W = global_moments[1]
    B = add(global_moments[2],scale(W,-1))
    V = add(global_moments[0],scale(local_moments[0],-1))
    U = local_moments[1]
    f = add(xpow(W,1),scale(mul(B,add(U,scale(xpow(V,1),-1))),-1))
    bw,ww,uv = [],[],[]
    for k,q in enumerate(coef):
        ww = add(ww,scale(q,Q(1,k+2)))
        bw = add(bw,scale(q,Q(1,k+3)-Q(1,k+2)))
        uv = add(uv,mul(q,add(xpow([Q(1,k+1)+Q(1,k+2)],k+2),[Q(0),-Q(1,k+1)])))
    other = add(xpow(ww,1),scale(mul(bw,uv),-1))
    require(f == other and len(f) <= F_CAP+1 and F_CAP == 12,
            "independent exact primitive assembly and degree cap")
    return f


def coeffs(xs):
    return [str(x) for x in xs]


def compact(m):
    return json.dumps(m,sort_keys=True,separators=(",",":"))


def digest(xs):
    return sha256((compact(coeffs(xs))+"\n").encode("ascii")).hexdigest()


def main():
    require(len(sys.argv) == 2,"usage: selector.py REPO_ROOT")
    count = pin_inputs(Path(sys.argv[1]).resolve(strict=True))
    d,q = source()
    f = two_forms(q)
    g,u,v = gcdex(d,f)
    print(compact({"kind":"fixed_terminal_one","actual_role_degree":D_DEG,
                   "f_degree":len(f)-1,"f_degree_cap":F_CAP,"pins":count,
                   "shifted_legendre_derivative_ascending":coeffs(d),
                   "cleared_residual_ascending":coeffs(f),
                   "gcd_monic_ascending":coeffs(g),"bezout_hashes":[digest(u),digest(v)],
                   "exact_multiply_back":True,"specialization":False,"guard_erasure":False}))


if __name__ == "__main__":
    main()
