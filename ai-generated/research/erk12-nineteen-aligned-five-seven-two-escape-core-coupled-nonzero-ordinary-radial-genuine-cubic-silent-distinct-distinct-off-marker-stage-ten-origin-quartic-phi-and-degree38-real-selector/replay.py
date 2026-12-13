"""Held strict-real admissibility test for the two archived physical-origin factors."""
from fractions import Fraction
from hashlib import sha256
from json import dumps, loads
from math import gcd, lcm
from pathlib import Path
from resource import RLIMIT_AS, RLIMIT_CPU, setrlimit
from signal import SIGALRM, alarm, signal
import sys

PINNED_SHA = "2c7a48b4fe32c6ef40fe2ae6419bc19b7e4f92464df6570bcc09dbb1d07cd9a6"
PIN_COUNT = 9
RECEIPT_SHA = "5ea30265f2e072f2efa143b51cc6d05820ea8959dba45b07f5cecb32a6775554"
P4 = [9, -270, 3330, -13596, 17600]
READ_CAP, OUTPUT_CAP, BIT_CAP = 128*1024, 32*1024, 32768


def need(cond, reason):
    if not cond:
        raise ValueError(reason)


def capped_read(path):
    with path.open("rb") as src:
        data = src.read(READ_CAP+1)
    need(len(data) <= READ_CAP, "fixed source byte cap")
    return data


def read_factors():
    here = Path(__file__).resolve().parent
    pins = capped_read(here / "PINNED.tsv")
    need(sha256(pins).hexdigest() == PINNED_SHA, "exact fixed pin table")
    lines = [v.split("\t") for v in pins.decode("utf-8").splitlines()]
    need(len(lines) == PIN_COUNT and len(set(map(tuple, lines))) == PIN_COUNT,
         "fixed source count")
    receipt = None
    for h, s in lines:
        p = Path(s).parts
        need(len(p) == 4 and p[:2] == ("ai-generated", "research")
             and all(v not in ("", ".", "..") for v in p), "fixed sibling source path")
        data = capped_read(here.parent.joinpath(*p[2:]))
        need(sha256(data).hexdigest() == h, "fixed source pin: " + s)
        if p[-1] == "receipt.txt":
            need(receipt is None and h == RECEIPT_SHA, "unique parent coefficient receipt")
            receipt = data
    need(receipt is not None, "parent receipt present")
    rec = loads(receipt)
    need((rec["raw_degree"], rec["removed_degree_counting_multiplicity"],
          rec["remaining_degree_counting_multiplicity"], rec["remaining_radical_degree"])
         == (94, 52, 42, 42), "exact parent support scope")
    live = [o for o in rec["factorization"] if o["paid_guard_factors"] == []]
    live.sort(key=lambda o: o["degree"])
    need([(o["degree"], o["multiplicity"]) for o in live] == [(4, 1), (38, 1)],
         "exactly the two saved factors")
    coeff = [o["factor_ascending"] for o in live]
    need(coeff[0] == P4, "literal degree-four primitive coefficient vector")
    for a, deg in zip(coeff, (4, 38)):
        need(type(a) is list and len(a) == deg+1 and a[-1] > 0
             and all(type(v) is int and v.bit_length() <= 2048 for v in a),
             "fixed bounded integer polynomial wire")
    return coeff


def bounded(p, d):
    need(p.degree() <= d and all(
        max(int(c.numerator).bit_length(), int(c.denominator).bit_length()) <= BIT_CAP
        for c in p.coeffs()), "polynomial degree or coefficient cap")
    return p


def divrem(a, b):
    need(bool(b), "division by nonzero exact polynomial")
    q, r = divmod(a, b)
    need(q*b+r == a and r.degree() < b.degree(), "exact quotient/remainder multiply-back")
    return q, r


def qe(a, b):
    q, r = divrem(a, b)
    need(not r, "exact polynomial quotient")
    return q


def primitive_pos(P, a):
    # Remove only a *positive* rational scalar; do not orient the leader.
    need(bool(a), "nonzero signed sequence polynomial")
    v = [Fraction(int(x.numerator), int(x.denominator)) for x in a.coeffs()]
    den = lcm(*(x.denominator for x in v))
    aa = [x.numerator*(den//x.denominator) for x in v]
    cont = gcd(*aa)
    need(den > 0 and cont > 0, "positive scalar normalization")
    b = P([v//cont for v in aa])
    need(a*den == b*cont, "positive primitive normalization multiply-back")
    return bounded(b, 38)


def scalar_gate(P, p4):
    t = P([0, 1])

    def d5(x):
        return 132*x**5-330*x**4+300*x**3-120*x*x+20*x-1

    A, B, b3 = d5(2*t), d5(t), -528*t**5
    Qt = 528*t**4-528*t**3+180*t*t-24*t+1
    n = 1584*t**4-1320*t**3+360*t*t-36*t+1
    R, rN = n+40*t*Qt, 2*n
    NN = 40*t*n-R
    Pi = 4*NN
    D = 3*(n+1)*R-rN*(3*A+4*b3)
    K = 40*t*(Qt-n)
    H = 5*n-n*n+K
    need(2*H == 2*R+rN*(4-n-40*t) and NN == -n-K,
         "contracted harmonic formulas in exact scale")
    p_phi = -3*R-3*A-4*b3+60*t*(1+3*n)
    need(p_phi == 12*t*p4 and D+(3+9*n)*NN == 2*n*p_phi == 24*t*n*p4,
         "literal quartic equals the original Phi numerator")

    J, en = -4*n, 8*n+2*K
    Qn = n*J
    G = H+Qn+n
    Z4 = 10*H-3*en+3*J  # 4H*zeta
    need(2*G-Z4 == 2*NN, "old z0 numerator is the already guarded N_N")
    T1d = 2*(1-n)*NN-2*D  # D*(xi*pi-2), actual linear clock sum in delta
    normZ = D*(4*G)**2+4*G*Z4*T1d+Z4**2*Pi*n
    Q_at_1, T_at_1 = H-en+J, -D+2*(1+n)*NN
    beta = H*Pi-J*D
    Dm = A*rN**2
    D0N = (16*B-5*A+4*b3)*rN**2-4*H*R
    theta10N = 3*((n-3)*Pi-4*D)
    iN = 30*Dm*Pi+D0N*theta10N
    base = (("t", t, 1), ("A", A, 5), ("Q_t", Qt, 4), ("R", R, 5), ("L_t", n, 4),
            ("H_circ", H, 8), ("D_circ", D, 9), ("Pi_circ", Pi, 5))
    later = (("B_off_marker", B, 5), ("Phi", p4, 4), ("Q_at_1", Q_at_1, 8),
             ("T_at_1", T_at_1, 9), ("beta", beta, 13), ("Z_s_norm", normZ, 25),
             ("origin_I", iN, 22))
    gq = (K+6*n)**2-4*n**3
    gt = (D+(1-n)*NN)**2-4*D*NN
    need(en**2-4*J*H == 4*gq, "literal harmonic discriminant numerator")
    need((2*D+2*(1-n)*NN)**2-4*Pi*D == 4*gt, "literal late discriminant numerator")
    guards = tuple((name, bounded(a, cap)) for name, a, cap in base+later)
    return guards, bounded(gq, 12), bounded(gt, 18)


def signs_on_line(polys, at_minus):
    ends = []
    for p in polys:
        d = p.degree()
        c = p.coeffs()[-1]
        s = 1 if c > 0 else -1
        ends.append(-s if at_minus and d % 2 else s)
    return "".join("+" if s > 0 else "-" for s in ends), sum(
        a != b for a, b in zip(ends, ends[1:]))


def query(P, f, g):
    # Sturm–Tarski: Cauchy index of f'g/f; reduce numerator first.
    num = bounded(f.derivative()*g, 67)
    r = divrem(num, f)[1]
    need(bool(r), "unit signed numerator on the squarefree support")
    seq = [f, primitive_pos(P, bounded(r, 37))]
    while seq[-1].degree() > 0:
        r = divrem(seq[-2], seq[-1])[1]
        need(bool(r) and len(seq) <= 38, "strict signed descent to a nonzero constant")
        seq.append(primitive_pos(P, bounded(-r, 37)))
    need(len(seq) <= 39 and seq[-1].degree() == 0, "signed remainder chain cap")
    signs_minus, vminus = signs_on_line(seq, True)
    signs_plus, vplus = signs_on_line(seq, False)
    return {"query": vminus-vplus, "v_minus": vminus, "v_plus": vplus,
            "signs_minus": signs_minus, "signs_plus": signs_plus,
            "degrees": [p.degree() for p in seq]}


def regular_real(P, p38, guards, gq, gt):
    need(p38.gcd(p38.derivative()).degree() == 0, "archived support squarefree over Q")
    F = p38
    cuts = []
    # Both discriminant zeros are excluded before using the four +/- queries.
    for name, g in guards+(("Q_discriminant_zero", gq), ("T_discriminant_zero", gt)):
        common = F.gcd(g)
        qe(g, common)
        F = primitive_pos(P, qe(F, common))
        cuts.append({"guard": name, "polynomial_degree": g.degree(),
                     "removed_degree": common.degree()})
    need(F.degree()+sum(a["removed_degree"] for a in cuts) == 38,
         "full guarded support degree accounting")
    need(F.gcd(F.derivative()).degree() == 0 and F.gcd(gq*gt).degree() == 0,
         "simple support and strict discrimination: no zero sign")
    if F.degree() == 0:
        return cuts, [], {"++": 0, "+-": 0, "-+": 0, "--": 0}, 0
    qs = [query(P, F, g) for g in (P([1]), gq, gt, gq*gt)]
    N, qQ, qT, qQT = [x["query"] for x in qs]
    need(0 <= N <= F.degree() and (F.degree()-N) % 2 == 0
         and all(abs(a) <= N and (a-N) % 2 == 0 for a in (qQ, qT, qQT)),
         "signed real-root count parity and size")
    counts = {}
    for e in (1, -1):
        for h in (1, -1):
            n = N+e*qQ+h*qT+e*h*qQT
            need(n >= 0 and n % 4 == 0, "simultaneous genuine sign count")
            counts[("+" if e == 1 else "-")+("+" if h == 1 else "-")] = n//4
    need(sum(counts.values()) == N, "whole joint sign partition")
    return cuts, qs, counts, F.degree()


def timeout(_signal, _frame):
    raise TimeoutError("fixed real-support stage cap; no accepted sign receipt")


def main():
    need(len(sys.argv) == 1 and __debug__, "one immutable target, no arguments")
    setrlimit(RLIMIT_CPU, (12, 15))
    setrlimit(RLIMIT_AS, (384*2**20, 384*2**20))
    signal(SIGALRM, timeout)
    alarm(20)
    arr4, arr38 = read_factors()
    import flint as fl
    need(fl.__version__ == "0.9.0", "pinned exact FLINT interface")
    P = fl.fmpq_poly
    p4, p38 = P(arr4), P(arr38)
    need(p4.gcd(p38).degree() == 0, "two archived factors disjoint")
    guards, gq, gt = scalar_gate(P, p4)
    print("origin-real: archived support and quartic Phi identity authenticated",
          file=sys.stderr, flush=True)
    cuts, qs, count, d = regular_real(P, p38, guards, gq, gt)
    receipt = {
        "mode": "physical X10=0; exact original old-frame necessary real scale filter only",
        "parent_receipt_sha256": RECEIPT_SHA,
        "quartic": {"factor_ascending": P4,
                    "guard": "Phi from original actual old plus; no old-rank test",
                    "removed_degree": 4},
        "degree38": {"guards": cuts, "retained_algebraic_degree": d,
                     "query_order": ["1", "S_Q", "S_T", "S_Q*S_T"], "queries": qs,
                     "ordered_sign_counts_Q_T": count,
                     "necessary_real_scales": count["++"]},
        "status": "COMPLETE exact sign filter; any ++ is necessary support only",
    }
    out = dumps(receipt, sort_keys=True, separators=(",", ":"))
    need(len(out.encode())+1 <= OUTPUT_CAP, "fixed complete receipt size")
    print(out, flush=True)
    alarm(0)


if __name__ == "__main__":
    main()
