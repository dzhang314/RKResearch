#!/usr/bin/env python3
"""Fixed p5 terminal-one fifth scalar selector; polynomial arithmetic only."""
import hashlib
import json
from pathlib import Path
import sys

P = 5
ZERO, ONE, U = (), (1,), (0, 1)
LIMIT = 96
NODE_LIMIT = 41
RESULTANT_CAP = 21


def must(ok, message):
    if not ok:
        raise ValueError(message)


def emit(kind, **args):
    print(json.dumps({"kind": kind, **args}, sort_keys=True, separators=(",", ":")))


def digest(blob):
    return hashlib.sha256(blob).hexdigest()


def pins(repository, table):
    base = repository / "ai-generated" / "research"
    rows = table.read_text(encoding="ascii").splitlines()
    must(rows[0] == "packet\tmanifest_sha256" and len(rows) == 4, "pin schema")
    for row in rows[1:]:
        name, sha = row.split("\t")
        must(Path(name).name == name and len(sha) == 64, "pin format")
        folder = base / name
        payload = (folder / "SHA256SUMS").read_bytes()
        must(digest(payload) == sha, "pin manifest " + name)
        for line in payload.decode("ascii").splitlines():
            expected, filename = line.split("  ", 1)
            rel = Path(filename)
            must(not rel.is_absolute() and ".." not in rel.parts, "pin path")
            must(digest((folder / rel).read_bytes()) == expected, "pin payload " + filename)
        emit("pin", packet=name, manifest=sha)


# All arrays are ascending canonical coefficients; () is zero.
def norm(a):
    a = [x % P for x in a]
    while a and a[-1] == 0:
        a.pop()
    must(len(a) <= LIMIT + 1, "ground degree limit")
    return tuple(a)


def scale(a, c):
    return norm(x*c for x in a)


def add(a, b):
    return norm((a[k] if k < len(a) else 0) + (b[k] if k < len(b) else 0)
                for k in range(max(len(a), len(b))))


def sub(a, b):
    return add(a, scale(b, -1))


def mul(a, b):
    if not a or not b:
        return ZERO
    n = len(a) + len(b) - 1
    must(n <= LIMIT + 1, "ground product degree limit")
    c = [0] * n
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return norm(c)


def power(a, n):
    must(0 <= n <= 8, "ground power limit")
    c = ONE
    for _ in range(n):
        c = mul(c, a)
    return c


def peval(a, x):
    y = 0
    for c in reversed(a):
        y = (y*x + c) % P
    return y


def pdiv(a, b):
    must(bool(b), "ground division by zero")
    if len(a) < len(b):
        return ZERO, a
    r = list(a)
    q = [0] * (len(a) - len(b) + 1)
    b_inv = pow(b[-1], -1, P)
    while r and len(r) >= len(b):
        j = len(r) - len(b)
        v = r[-1] * b_inv % P
        q[j] = v
        for k, y in enumerate(b):
            r[j+k] = (r[j+k] - v*y) % P
        while r and r[-1] == 0:
            r.pop()
    return norm(q), tuple(r)


def pquot(a, b):
    q, r = pdiv(a, b)
    must(not r and mul(q, b) == a, "ground multiply-back")
    return q


def pmod(a, b):
    return pdiv(a, b)[1]


def monic(a):
    return scale(a, pow(a[-1], -1, P)) if a else ZERO


def pinv(a, m):
    # Extended Euclid in the ground polynomial ring. Return a split if needed.
    r, s = m, a
    x, y = ZERO, ONE
    while s:
        q, t = pdiv(r, s)
        r, s = s, t
        x, y = y, sub(x, mul(q, y))
    g = monic(r)
    if g != ONE:
        must(1 < len(g) < len(m), "nonproper coefficient split")
        raise Split(g)
    inv = pmod(scale(x, pow(r[-1], -1, P)), m)
    must(pmod(mul(a, inv), m) == ONE, "coefficient inverse multiply-back")
    return inv


class Split(Exception):
    pass


# Polynomials in h with the above ground polynomials as coefficients.
def hnorm(a):
    a = list(a)
    while a and not a[-1]:
        a.pop()
    must(len(a) <= LIMIT + 1, "h degree limit")
    return tuple(a)


H_ONE = (ONE,)


def hr(a, m):
    return hnorm(pmod(x, m) for x in a) if m is not None else hnorm(a)


def ha(a, b):
    return hnorm(add(a[k] if k < len(a) else ZERO,
                     b[k] if k < len(b) else ZERO) for k in range(max(len(a), len(b))))


def hs(a, c, m=None):
    return hr((mul(x, c) for x in a), m)


def hn(a, b):
    return ha(a, hs(b, (4,)))


def hm(a, b, m=None):
    if not a or not b:
        return ZERO
    n = len(a) + len(b) - 1
    must(n <= LIMIT + 1, "h product degree limit")
    c = [ZERO] * n
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] = add(c[i+j], mul(x, y))
    return hr(c, m)


def hd(a, b, m, counts):
    must(bool(b), "h division by zero")
    counts[0] += 1
    must(counts[0] <= 32, "h comparison cap")
    if len(a) < len(b):
        return ZERO, a
    bi = pinv(b[-1], m)
    q = [ZERO] * (len(a) - len(b) + 1)
    r = a
    while len(r) >= len(b):
        j = len(r) - len(b)
        v = pmod(mul(r[-1], bi), m)
        q[j] = v
        nxt = hn(r, (ZERO,) * j + hs(b, v, m))
        must(len(nxt) < len(r), "division failed to decrease h degree")
        r = nxt
    q = hnorm(q)
    must(ha(hm(q, b, m), r) == a, "h division multiply-back")
    return q, r


def hg(a, b, m, counts):
    r, s = a, b
    x, y, z, w = H_ONE, ZERO, ZERO, H_ONE
    while s:
        q, t = hd(r, s, m, counts)
        r, s = s, t
        x, y = y, hn(x, hm(q, y, m))
        z, w = w, hn(z, hm(q, w, m))
    if not r:
        must(not a and not b, "zero pair gcd")
        return ZERO, ZERO, ZERO
    rinv = pinv(r[-1], m)
    r, x, z = (hs(a0, rinv, m) for a0 in (r, x, z))
    must(ha(hm(x, a, m), hm(z, b, m)) == r, "pair Bezout multiply-back")
    return r, x, z


def equations():
    D = sub(U, ONE)
    k = add(ONE, scale(U, 2))
    s = add(U, ONE)
    a = add(scale(U, 4), (3,))  # 9u-2
    u2, u3 = power(U, 2), power(U, 3)
    F = (mul(u2, k), scale(mul(u2, D), -2), u2, mul(k, s))
    G = (scale(u3, 2), scale(u3, -2), u2, mul(U, k), s)
    # Independent coefficient combination of the three reduced remainder rows.
    U1 = (sub(ONE, scale(U, 2)), sub(ONE, U), ONE, ONE)
    U0 = (mul(U, D), scale(U, -1), scale(U, -1), ZERO, ONE)
    J2 = (add(sub(ZERO, power(D, 3)), add(mul(U, D), u2)),
          add(power(D, 2), mul(U, D)), power(D, 2))
    must(F == hn(hs(U1, mul(k, s)), J2) and G == ha(hs(U0, s), hs(U1, mul(U, k))),
         "independent F/G coefficient check")
    H0 = (scale(U, -1), D)                    # Dh-u
    H1 = (scale(U, 3), (3,), (4,))           # h^2/4-h/3+u/2
    H2 = (scale(u3, -1), ZERO, ZERO, ZERO, mul(D, a))
    H3 = (u3, ZERO, ZERO, ZERO, scale(power(D, 2), -1))
    H = hn(hm(hm(H0, H1), H2), (ZERO, ZERO, ZERO) + hs(H3, a))
    must(len(F) == 4 and len(G) == 5 and len(H) <= 8 and
         max(map(len, F + G)) <= 4 and max(map(len, H)) <= 6, "operand bidegrees")
    return F, G, H


def sylvester(F, G):
    def row(a, j):
        out = (ZERO,) * j + a
        return out + (ZERO,) * (7 - len(out))
    return [row(F, j) for j in range(4)] + [row(G, j) for j in range(3)]


def subset_det(a):
    n = len(a)
    dp = [ZERO] * (1 << n)
    dp[0] = ONE
    for mask, value in enumerate(dp):
        row = mask.bit_count()
        if not value or row == n:
            continue
        for c, x in enumerate(a[row]):
            bit = 1 << c
            if not (mask & bit) and x:
                incr = mul(value, x)
                if (mask >> (c+1)).bit_count() & 1:
                    incr = scale(incr, -1)
                dp[mask | bit] = add(dp[mask | bit], incr)
    return dp[-1]


def bareiss(a):
    a = [list(row) for row in a]
    n = len(a)
    prev, sign = ONE, 1
    for i in range(n-1):
        k = next((r for r in range(i, n) if a[r][i]), None)
        if k is None:
            return ZERO
        if k != i:
            a[i], a[k] = a[k], a[i]
            sign = -sign
        pivot = a[i][i]
        for r in range(i+1, n):
            for c in range(i+1, n):
                a[r][c] = pquot(sub(mul(pivot, a[r][c]), mul(a[r][i], a[i][c])), prev)
            a[r][i] = ZERO
        prev = pivot
    return scale(a[-1][-1], sign)


def solve_component(m, F, G, H):
    a, b, c = (hr(f, m) for f in (F, G, H))
    counts = [0]
    g, a1, b1 = hg(a, b, m, counts)
    g, x, z = hg(g, c, m, counts)
    coeffs = (hm(x, a1, m), hm(x, b1, m), z)
    got = ha(ha(hm(coeffs[0], a, m), hm(coeffs[1], b, m)), hm(coeffs[2], c, m))
    must(got == g, "three-term Bezout multiply-back")
    if g:
        must(g[-1] == ONE, "nonmonic h gcd")
        for f in (a, b, c):
            must(not hd(f, g, m, counts)[1], "gcd divisor multiply-back")
    else:
        must(not a and not b and not c, "zero gcd lost a nonzero row")
    return g, coeffs, counts[0]


def main():
    must(len(sys.argv) == 3, "usage: selector.py CHECKOUT PINNED")
    pins(Path(sys.argv[1]), Path(sys.argv[2]))
    F, G, H = equations()
    S = sylvester(F, G)
    raw = subset_det(S)
    must(raw == bareiss(tuple(zip(*S))), "independent determinant disagreement")
    must(bool(raw) and len(raw) - 1 <= RESULTANT_CAP, "resultant zero or degree cap")
    F2 = norm(peval(q, 2) for q in F)
    G2 = norm(peval(q, 2) for q in G)
    must(F2 == (0, 2, 4) and len(G2) == 5 and
         [peval(G2, 0), peval(G2, 2)] == [1, 3] and peval(raw, 2) != 0,
         "degree-drop preflight at u=2")
    R = monic(raw)
    m = R
    gone = ONE
    removed = []
    for root in (0, 1, 3, 4):
        linear = ((-root) % P, 1)
        times = 0
        while not peval(m, root):
            m = pquot(m, linear)
            gone = mul(gone, linear)
            times += 1
        removed.append((root, times))
    must(m and mul(m, gone) == R, "guard factor multiply-back")
    emit("resultant", raw=raw, monic=R, degree=len(R)-1,
         determinant_agreement=True, u2_drop_value=peval(raw, 2),
         stripped_guard_multiplicities=removed, retained=m, guard_multiplyback=True)
    agenda = [m] if m != ONE else []
    terminal_product = ONE
    visited = 0
    survivors = []
    while agenda:
        component = agenda.pop()
        visited += 1
        must(visited <= NODE_LIMIT and 1 < len(component) <= RESULTANT_CAP+1,
             "component budget")
        try:
            g, cert, count = solve_component(component, F, G, H)
        except Split as e:
            left, = e.args
            right = pquot(component, left)
            must(1 < len(left) < len(component) and 1 < len(right) < len(component),
                 "invalid coefficient split")
            emit("split", parent=component, left=left, right=right, multiplyback=True)
            agenda.extend((right, left))
            continue
        terminal_product = mul(terminal_product, component)
        closed = bool(g) and not any(g[:-1])
        if not closed:
            survivors.append((component, g))
        emit("component", modulus=component, h_gcd=g, h_divisions=count,
             bezout=cert, multiplyback=True, closed=closed)
    must(terminal_product == m, "terminal coverage multiply-back")
    emit("final", visited=visited, coverage_degree=len(m)-1, coverage_multiplyback=True,
         survivors=survivors, empty=not survivors)


if __name__ == "__main__":
    main()
