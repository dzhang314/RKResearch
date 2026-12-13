#!/usr/bin/env python3
"""Fixed p7 fourth selector. Exact witnesses, no role filtering or fallback."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json
import re
import sys

P = 7
CAP = 16
DB = (5, 6, 4, 5)
MAX_UPDATES = 40_000_000
EXPECTED_PINS = (
    ("dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-weighted-origin-H-fourth-ingress",
     "f93c9bc3dd346285525b39789959f3a17f5f98caeae34a98d3734f4f5c29eefc"),
    ("dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-weighted-origin-H-prefix-cuts",
     "38f17261805620ccbd729291be3492c7ce755034f450ecafeddd0c00f317d042"),
)


def need(flag, detail):
    if not flag:
        raise SystemExit(detail)


def pin(root):
    pinfile = Path(__file__).with_name("PINNED.tsv")
    lines = pinfile.read_text(encoding="utf-8").splitlines()
    need(lines and lines[0] == "packet\tmanifest_sha256", "bad pin header")
    need(tuple(tuple(line.split("\t")) for line in lines[1:]) == EXPECTED_PINS,
         "pin set mismatch")
    for packet, digest in EXPECTED_PINS:
        parent = root / "ai-generated" / "research" / packet
        data = (parent / "SHA256SUMS").read_bytes()
        need(sha256(data).hexdigest() == digest, "parent manifest mismatch: "+packet)
        files = set()
        for line in data.decode("ascii").splitlines():
            m = re.fullmatch(r"([0-9a-f]{64})  ([A-Za-z0-9._-]+)", line)
            need(bool(m), "bad parent checksum row: "+packet)
            pdigest, file = m.groups()
            need(file not in files and file not in (".", ".."), "bad parent file: "+packet)
            files.add(file)
            need(sha256((parent/file).read_bytes()).hexdigest() == pdigest,
                 "parent payload mismatch: "+packet+"/"+file)
        need(files == {"PINNED.tsv", "README.md"}, "unexpected parent files: "+packet)


# Internal coefficient ring F7[u,h,tau]; the final generators have tau=0.
C0 = (0, 0, 0)
ONE = {C0: 1}
U = {(1, 0, 0): 1}
H = {(0, 1, 0): 1}
TAU = {(0, 0, 1): 1}


def sc(a, n):
    n %= P
    return {e: (v*n)%P for e, v in a.items() if (v*n)%P}


def add(*args):
    out = {}
    for ring in args:
        for e, c in ring.items():
            x = (out.get(e, 0)+c)%P
            if x:
                out[e] = x
            elif e in out:
                del out[e]
    return out


def sub(a, b):
    return add(a, sc(b, -1))


def mul(a, b):
    out = {}
    for e, c in a.items():
        for f, z in b.items():
            g = (e[0]+f[0], e[1]+f[1], e[2]+f[2])
            x = (out.get(g, 0)+c*z)%P
            if x:
                out[g] = x
            elif g in out:
                del out[g]
    return out


def power(a, n):
    out = ONE
    for _ in range(n):
        out = mul(out, a)
    return out


def unit_inv(a):
    need(a%P != 0, "zero coefficient-ring pivot")
    return pow(a%P, -1, P)


D = add(sc(U, 6), sc(ONE, -1))


def four(U1, U0, J, K, k1, k0, Q):
    return (sub(mul(U1, K), mul(J, k1)),
            sub(mul(U0, K), mul(J, k0)),
            sub(mul(U0, k1), mul(U1, k0)), Q)


def named(role):
    a, b, c = role
    s1, s2, s3 = (a+b+c)%P, (a*b+a*c+b*c)%P, (a*b*c)%P
    s1h = sc(H, s1)
    U1 = add(ONE, sc(U, -1), sc(s1h, -1), sc(power(H, 2), s2))
    U0 = add(sc(U, -1), mul(U, s1h), sc(power(H, 3), -s3))
    J = add(mul(power(D, 2), sub(ONE, s1h)), mul(U, D))
    K = add(mul(power(D, 2), add(sc(U, 3), sc(ONE, -1))),
            sc(mul(U, D), -1), sc(power(U, 2), 3))
    k1 = add(sc(U, 4), sc(ONE, -1))
    k0 = mul(U, add(ONE, sc(U, -3)))
    Q = add(mul(add(ONE, sc(U, -3)), power(H, 4)),
            sc(mul(k0, power(H, 3)), -16),
            sc(mul(mul(U, add(sc(ONE, 5), sc(U, -6))), power(H, 2)), 2),
            sc(mul(power(U, 2), H), -20), sc(power(U, 3), 20))
    return (s1, s2, s3), four(U1, U0, J, K, k1, k0, Q)


def subst(poly, m):
    """Exact multiplication by D^m before tau=u/D, no division."""
    out = {}
    for (a, b, c), z in poly.items():
        need(c <= m, "unpaid D denominator")
        out = add(out, mul({(a+c, b, 0): z}, power(D, m-c)))
    return out


def xmul(a, b):
    out = [{} for _ in range(len(a)+len(b)-1)]
    for i, c in enumerate(a):
        for j, d in enumerate(b):
            out[i+j] = add(out[i+j], mul(c, d))
    return out


def xrem(a, fixed):
    a = a[:]
    for j in range(len(a)-1, 2, -1):
        t = a.pop()
        for i in range(3):
            a[j-3+i] = sub(a[j-3+i], mul(t, fixed[i]))
    return a


def direct(role):
    # Normalize the actual monic profile by S and build its three factors.
    coeffs = [ONE]
    for root in role:
        coeffs = xmul(coeffs, [sc(H, -root), ONE])
    sigma = tuple(sum(coeffs[3-j].values())*((-1)**j)%P for j in range(1, 4))
    fixed = [sc(mul(U, TAU), -1), add(U, TAU), sc(add(ONE, TAU), -1), ONE]
    R0, R1, R2 = xrem(coeffs, fixed)
    q = [{}, {}, sc(U, unit_inv(2)), sc(ONE, -unit_inv(3)), sc(ONE, unit_inv(4))]
    C0_, C1, C2 = xrem(q, fixed)
    U1, U0 = subst(add(R1, R2), 0), subst(sub(R0, mul(U, R2)), 0)
    J, K = subst(R2, 2), sc(subst(C2, 2), 12)
    k1, k0 = sc(subst(add(C1, C2), 0), 12), sc(subst(sub(C0_, mul(U, C2)), 0), 12)
    # Scalar commutator after removing the true y^4 at y=h.
    F = add(power(H, 2), sc(H, -1), U)
    f = add(sc(power(H, 2), unit_inv(4)), sc(H, -unit_inv(3)), sc(U, unit_inv(2)))
    g = add(sc(power(H, 2), unit_inv(5)), sc(H, -unit_inv(4)), sc(U, unit_inv(3)))
    b = sub(mul(mul(sub(H, TAU), F), sub(f, g)),
            mul(sub(mul(H, g), mul(TAU, f)), f))
    Q = sc(subst(b, 1), 240)
    return sigma, four(U1, U0, J, K, k1, k0, Q)


def monomials(cap):
    return [(a, n-a, 0) for n in range(cap+1) for a in range(n+1)]


COLUMNS = monomials(CAP)
INDEX = {e:j for j, e in enumerate(COLUMNS)}
ROWS = [(i, e) for i, d in enumerate(DB) for e in monomials(CAP-d)]
TARGETS = [(k, power(mul(mul(U, H), D), k)) for k in range(1, 5)]


def vec(poly):
    out = [0]*len(COLUMNS)
    for e,c in poly.items():
        need(e in INDEX, "row exceeds declared degree cap")
        out[INDEX[e]] = c
    return out


def stable_json(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def hash_json(obj):
    return sha256(stable_json(obj).encode("ascii")).hexdigest()


def sorted_poly(poly):
    return [[*e, c] for e,c in sorted(poly.items())]


def witnesses(rows, bank, meter):
    # Store elimination recipes rather than assuming rank implies membership.
    # Recipe gives B_j = scale_j (original row - sum trace coefficients * B_i).
    pivots = {}
    for idx, (g, e) in enumerate(rows):
        v = vec(mul(bank[g], {e: 1}))
        trace = []
        for j, c in enumerate(v):
            if not c:
                continue
            if j not in pivots:
                inv = unit_inv(c)
                pivots[j] = ([x*inv%P for x in v], idx, inv, trace)
                break
            row = pivots[j][0]
            trace.append((j,c))
            meter[0] += len(v)-j
            need(meter[0] <= MAX_UPDATES, "operation cap")
            for k in range(j, len(v)):
                v[k] = (v[k]-c*row[k])%P

    def solve(target):
        v = vec(target)
        used = {}
        for j, c in enumerate(v):
            if not c or j not in pivots:
                continue
            row = pivots[j][0]
            used[j] = c
            meter[0] += len(v)-j
            need(meter[0] <= MAX_UPDATES, "operation cap")
            for k in range(j, len(v)):
                v[k] = (v[k]-c*row[k])%P
        remainder = [(j,c) for j,c in enumerate(v) if c]
        if remainder:
            return None, remainder
        coeffs = {}
        for j in sorted(pivots, reverse=True):
            c = used.get(j,0)
            if not c:
                continue
            _, idx, inv, trace = pivots[j]
            a = c*inv%P
            coeffs[idx] = (coeffs.get(idx,0)+a)%P
            for k,z in trace:
                used[k] = (used.get(k,0)-a*z)%P
        coeffs = [(i,c) for i,c in sorted(coeffs.items()) if c]
        # Verify by independent dictionary polynomial multiplication, not the matrix.
        direct_product = add(*(sc(mul(bank[rows[i][0]], {rows[i][1]: 1}), c)
                               for i,c in coeffs))
        need(direct_product == target, "certificate multiply-back failed")
        return coeffs, None

    misses = []
    for k, target in TARGETS:
        cert, rem = solve(target)
        if cert is not None:
            return len(pivots), k, cert, misses
        misses.append({"k": k, "reduced_sha256": hash_json(rem), "reduced": rem})
    return len(pivots), None, None, misses


def main():
    need(len(sys.argv) == 3, "usage: selector.py RK_REPO standard|direct")
    root, mode = Path(sys.argv[1]), sys.argv[2]
    need(mode in ("standard","direct"), "unknown mode")
    pin(root)
    need(len(COLUMNS) == 153 and len(ROWS) == 313, "incorrect fixed shape")
    roles = tuple(combinations(range(2,7),3))
    need(len(roles) == 10 and len(set(roles)) == 10, "incorrect role count")
    print(stable_json({"kind":"fixed_ingress","prime":P,"degree_cap":CAP,
                       "rows":len(ROWS),"cols":len(COLUMNS),"roles":len(roles),
                       "pivots_only_coefficients":True,"K_equals_zero_retained":True,
                       "pinned":len(EXPECTED_PINS)}), flush=True)
    out = []
    meter = [0]
    for role in roles:
        sigma, a = named(role)
        sigma2, b = direct(role)
        need((sigma,a) == (sigma2,b), "independent operand disagreement: "+str(role))
        bank = a if mode == "standard" else b
        need(all(all(z == 0 and x+y <= d for x,y,z in row)
                 for row,d in zip(bank,DB)), "operand degree violation: "+str(role))
        rank,k,cert,miss = witnesses(ROWS,bank,meter)
        rec = {"kind":"role","complement":role,"sigma":sigma,"rank":rank,
               "generator_sha256":hash_json([sorted_poly(g) for g in bank]),
               "witness_k":k,"witness":cert,"lower_failed_targets":miss}
        out.append(rec)
        print(stable_json(rec), flush=True)
    remaining = [z["complement"] for z in out if z["witness_k"] is None]
    print(stable_json({"kind":"fixed_complete","roles":len(out),
                       "formal_agreements":len(out),
                       "verified_witnesses":len(out)-len(remaining),
                       "remaining":remaining,"entry_updates":meter[0],
                       "role_ledger_sha256":hash_json(out)}), flush=True)


if __name__ == "__main__":
    main()
