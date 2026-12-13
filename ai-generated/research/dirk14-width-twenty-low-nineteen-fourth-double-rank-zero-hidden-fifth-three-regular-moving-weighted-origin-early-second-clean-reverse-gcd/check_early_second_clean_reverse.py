#!/usr/bin/env python3
"""Held DIRK14 exact reverse gcd on the existing degree-60 graph."""
import argparse
from hashlib import sha256
import json
from math import comb
from pathlib import Path
from flint import ctx, fmpq as Q, fmpq_poly as AP

ROOT = "ai-generated/research/dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-moving-weighted-origin"
OLD = ROOT + "-scalar-adjudication"
PINS = {
    ROOT + "-early-second-clean-explicit/SHA256SUMS":
        "614e73d15ea0d05a508b3296e64c4ada2eb04a42b152cacffe86c1ff4267ecda",
    ROOT + "-early-second-clean-explicit/README.md":
        "a75f43d8c8cce5dc48100e2628df3bded7427f9a682f713547cb1c6cecb7b7f6",
    ROOT + "-guarded-resultant-cap/SHA256SUMS":
        "de0b7114b88db1726517593dd819e0147c6cd301734edf803fb58d6a78e4038e",
    ROOT + "-guarded-resultant-cap/README.md":
        "5cdc37f6930aeb7d6d9a233da23d4eccb82216b07310be68232744cd061f5515",
    OLD + "/SHA256SUMS":
        "55659d610ebf137917129654724b493103ac3f1904beb9327d2e33ba97b84384",
    OLD + "/RESULT.sha256":
        "b761f4a5ad4231b61cb4871a7ff51b850932d2390729b08294c669a6a27cd0e9",
    OLD + "/receipt.json":
        "c5472a466c3e00f4095b1d66ea3524609001f194e36dbb540a8bce64f0d80da5",
}
ctx.threads = 1
ZERO, ONE, A = AP(), AP([1]), AP([0, 1])
CAP = dict(input_bytes=65536, degree=120, ratio_bits=1048576,
           ring_reductions=48, xgcd=1, stdout_bytes=1048576)
COUNT = dict(ring_reductions=0, xgcd=0, peak_degree=0, peak_ratio_bits=0)


def need(ok, label):
    if not ok:
        raise ArithmeticError(label)


def checked(f):
    COUNT["peak_degree"] = max(COUNT["peak_degree"], f.degree())
    need(f.degree() <= CAP["degree"], "degree cap")
    for c in f.coeffs():
        bits = max(abs(int(c.numerator)).bit_length(), int(c.denominator).bit_length())
        COUNT["peak_ratio_bits"] = max(COUNT["peak_ratio_bits"], bits)
        need(bits <= CAP["ratio_bits"], "rational register cap")
    return f


def exact(f, g):
    need(g, "zero exact divisor")
    q, r = divmod(f, g)
    need(not r and checked(q * g) == f, "exact quotient multiply-back")
    return checked(q)


def coeff(row, j):
    return row[j] if 0 <= j < len(row) else ZERO


def legendre(n):
    return AP([(-1)**(n-i) * comb(n, i) * comb(n+i, i) for i in range(n+1)])


def input_polynomials():
    l6, l7 = legendre(6), legendre(7)
    h = exact(l6 + l7, A)
    need(h == AP([14, -336, 2520, -8400, 13860, -11088, 3432])
         and l7[0] == -1 and l7[7] == 3432, "Legendre normalization")
    n = [l7 * (h[i] if i <= 6 else 0) - h * l7[i] for i in range(8)]
    k = [ZERO] * 7
    k[6] = n[7]
    for i in range(6, 0, -1):
        k[i-1] = n[i] + A*k[i]
    need(all(coeff(k,i-1) - A*coeff(k,i) == n[i] for i in range(8))
         and all(p.degree() <= 6 for p in k)
         and k[6] == -3432*h and -A*k[0] == h + 14*l7,
         "exact K coefficient multiply-back and guards")
    need(all(420 % d == 0 for d in range(2,8)), "old fixed clearing")
    p420 = [sum((k[i] * A**(i-j-1) * (420//(i-j+1))
                for i in range(j+1, 7)), ZERO) for j in range(6)]
    need(p420[5] == 210*k[6], "old P420 leader")
    s60 = [ZERO] * 7
    for i in range(1, 7):
        for j in range(i):
            need(60 % (i-j) == 0, "new fixed clearing")
            u = (60//(i-j)) * k[i]
            s60[j] = s60[j] + u
            s60[i] = s60[i] - u
    need(s60[6] == -147*k[6] and all(p.degree() <= 6 for p in s60),
         "new reverse degree and leader")
    for row in (k, p420, s60):
        for f in row:
            need(all(int(c.denominator) == 1 for c in f.coeffs()), "integer source")
            checked(f)
    return k, p420, s60


def data(repo):
    saved = {}
    for name, expected in PINS.items():
        path = repo / name
        need(0 < path.stat().st_size <= CAP["input_bytes"], "input size: " + name)
        b = path.read_bytes()
        need(sha256(b).hexdigest() == expected, "input SHA: " + name)
        saved[name] = b
    need(saved[OLD + "/RESULT.sha256"].decode("ascii").split()
         == [PINS[OLD + "/receipt.json"], "receipt.json"], "old result binding")
    j = json.loads(saved[OLD + "/receipt.json"])
    need(j["scope"] == "moving regular weighted literal-origin DIRK14 scalar hull only"
         and j["status"] == "REAL_SCALAR_SUPPORT"
         and j["coefficient_encoding"] == "ascending powers, hex numerator and positive denominator"
         and j["exact_projection_degree"] == 90
         and j["real_first_clock_count"] == j["real_ordered_a_t_count"] == 18
         and len(j["real_first_clock_isolators"]) == 18
         and len(j["joint_blocks"]) == 1, "old scalar certificate format/count")
    block = j["joint_blocks"][0]
    need(block["a_polynomial"] == j["surviving_a_projection"]
         and len(block["a_polynomial"]) == 61
         and block["gcd_degree"] == 1 and block["real_a_count"] == 18
         and len(block["t_gcd"]) == 2
         and block["t_gcd"][1] == [["0x1", "0x1"]]
         and len(block["t_gcd"][0]) <= 60, "monic linear t graph")

    def decode(row):
        out = []
        for n, d in row:
            need(isinstance(n, str) and isinstance(d, str)
                 and len(n) <= 512 and len(d) <= 512, "encoded ratio cap")
            nn, dd = int(n,16), int(d,16)
            need(dd > 0, "stored ratio denominator")
            value = Q(nn,dd)
            need(int(value.numerator) == nn and int(value.denominator) == dd,
                 "reduced ratio format")
            out.append(value)
        return checked(AP(out))

    e = decode(block["a_polynomial"])
    t = -decode(block["t_gcd"][0])
    need(e.degree() == 60 and e.leading_coefficient() == 1 and t.degree() <= 59,
         "exact quotient-ring degrees")
    return e,t


def enc(f):
    return [[hex(int(c.numerator)),hex(int(c.denominator))] for c in f.coeffs()]


def digest(f):
    h = sha256()
    for c in f.coeffs():
        h.update((hex(int(c.numerator))+"/"+hex(int(c.denominator))+"\n").encode("ascii"))
    return h.hexdigest()


def run(repo):
    e,t = data(repo)
    k,p420,s60 = input_polynomials()

    def red(f):
        COUNT["ring_reductions"] += 1
        need(COUNT["ring_reductions"] <= CAP["ring_reductions"], "ring cap")
        q,r = divmod(checked(f),e)
        need(r.degree() < 60 and checked(checked(q)*e + checked(r)) == f,
             "ring remainder multiply-back")
        return checked(r)

    def horner(row):
        u = row[-1]
        for c in reversed(row[:-1]):
            u = red(t*u + c)
        return u

    need(not horner(p420), "paid old forward mask on the exact graph")
    reverse = horner(s60)

    d = [ZERO] * 6
    d[5] = k[6]
    for i in range(5,0,-1):
        d[i-1] = red(k[i] + t*d[i])
    need(all(not red(coeff(d,i-1)-t*coeff(d,i)-k[i]) for i in range(7)),
         "exact graph X-t division multiply-back, including K(a,t)=0")
    anti60 = [ZERO] + [d[i]*(60//(i+1)) for i in range(6)]
    reverse2 = red(sum(anti60, ZERO)-horner(anti60))
    need(reverse == reverse2, "independent primitive agreement")

    if reverse:
        COUNT["xgcd"] += 1
        need(COUNT["xgcd"] <= CAP["xgcd"], "gcd cap")
        g,u,v = e.xgcd(reverse)
        need(g, "null gcd")
        scale = Q(1)/g.leading_coefficient()
        g,u,v = [checked(z*scale) for z in (g,u,v)]
    else:
        g,u,v = e,ONE,ZERO
    need(g.leading_coefficient() == 1
         and checked(checked(u*e)+checked(v*reverse)) == g,
         "monic Bézout multiply-back")
    q1,q2 = exact(e,g),exact(reverse,g)

    receipt = {
        "scope": "original moving regular weighted-origin second clean at raws 9--11 only",
        "old_receipt_sha256": PINS[OLD + "/receipt.json"],
        "prior_real_ordered_pairs": 18, "projection_degree": e.degree(),
        "t_graph_degree": t.degree(), "reverse_remainder_degree": reverse.degree(),
        "gcd_degree": g.degree(), "monic_gcd_ascending_hex": enc(g),
        "outcome": "EXCLUDED_RAWS_9_THROUGH_11" if g == ONE else "OPEN_EXACT_GCD",
        "verification": ["K numerator multiply-back", "old mask on graph",
                         "X-T multiply-back", "independent primitive equality",
                         "monic Bezout", "both exact gcd quotients"],
        "polynomial_encoding": "ascending powers, hex numerator / hex denominator + LF",
        "poly_sha256": {name:digest(poly) for name,poly in
                        (("E",e),("T",t),("reverse",reverse),("bezout_E",u),
                         ("bezout_reverse",v),("E_quotient",q1),("reverse_quotient",q2))},
        "caps": CAP, "counts": COUNT,
    }
    out = json.dumps(receipt, sort_keys=True, separators=(",",":"))
    need(len(out.encode("ascii")) + 1 <= CAP["stdout_bytes"], "stdout cap")
    print(out)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo", type=Path, required=True)
    run(ap.parse_args().repo)
