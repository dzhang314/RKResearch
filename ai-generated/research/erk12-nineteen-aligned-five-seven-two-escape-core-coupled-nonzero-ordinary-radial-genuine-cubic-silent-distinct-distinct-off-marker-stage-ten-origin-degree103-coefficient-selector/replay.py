"""Held, fixed coefficient-only exact selector for physical X10=0."""
from fractions import Fraction
from hashlib import sha256
from json import dumps
from math import gcd, lcm
from pathlib import Path
from resource import RLIMIT_AS, RLIMIT_CPU, setrlimit
from signal import SIGALRM, alarm, signal
import sys

PINNED_SHA = "78243c429961b5ef9efcd7b07492c294cd51227e5853e0702e06b9703dd6523a"
PIN_COUNT = 8
FILE_CAP = 256 * 1024
OUTPUT_CAP = 256 * 1024
DEG_CAP, BITS = 103, 2048


def need(ok, why):
    if not ok:
        raise ValueError(why)


def read_cap(path):
    with path.open("rb") as f:
        data = f.read(FILE_CAP + 1)
    need(len(data) <= FILE_CAP, "bounded source read: " + path.name)
    return data


def authenticate():
    here = Path(__file__).resolve().parent
    raw = read_cap(here / "PINNED.tsv")
    need(sha256(raw).hexdigest() == PINNED_SHA, "exact source pin ledger")
    records = [line.split("\t") for line in raw.decode("utf-8").splitlines()]
    need(len(records) == PIN_COUNT and len({tuple(x) for x in records}) == PIN_COUNT,
         "fixed source count")
    for h, path in records:
        p = Path(path).parts
        need(len(p) == 4 and p[:2] == ("ai-generated", "research")
             and all(k not in ("", ".", "..") for k in p), "fixed sibling source path")
        need(sha256(read_cap(here.parent.joinpath(*p[2:]))).hexdigest() == h,
             "exact pinned source: " + path)


def det3(rows):
    (a, b, c), (d, e, f), (g, h, i) = rows
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def d5(v):
    return 132*v**5 - 330*v**4 + 300*v**3 - 120*v*v + 20*v - 1


def coefficients(p):
    return [Fraction(int(c.numerator), int(c.denominator)) for c in p.coeffs()]


def bounded(p, degree, label):
    need(p.degree() <= degree, "degree cap: " + label)
    need(all(max(c.numerator.bit_length(), c.denominator.bit_length()) <= BITS
             for c in coefficients(p)), "coefficient cap: " + label)
    return p


def build(fl):
    P, c = fl.fmpq_poly, fl.fmpq
    t = P([0, 1])
    A, B, b3 = d5(2*t), d5(t), -528*t**5
    Qt = 528*t**4 - 528*t**3 + 180*t*t - 24*t + 1
    n = 1584*t**4 - 1320*t**3 + 360*t*t - 36*t + 1
    R, rN = n + 40*t*Qt, 2*n
    NN = 20*t*rN - R
    H = R + rN*(2 - n*c(1, 2) - 20*t)
    D = 3*(n+1)*R - rN*(3*A + 4*b3)
    Pi = 4*NN
    Dm = A*rN**2
    guards = (("t", t), ("A", A), ("Q_t", Qt), ("R", R), ("L_t", n),
              ("H_circ", H), ("D_circ", D), ("Pi_circ", Pi))
    for (label, p), bound in zip(guards, (1, 5, 4, 5, 4, 8, 9, 5)):
        need(bool(p), "nonzero protective polynomial: " + label)
        bounded(p, bound, label)

    J = -2*rN
    xi = (1-n)*c(1, 2)
    Qn, en = n*J, 2*H + xi*J
    gn = H + Qn - J*c(1, 4)
    zn = (10*H - 3*en + 3*J)*c(1, 4)
    Mn = Qn + 2*gn
    Z0n = H*c(9, 2) + Qn*c(3, 2) - en
    betaN = H*Pi - J*D
    phiN = J*(D + (3+9*n)*Pi*c(1, 4))
    C0N = (zn-Z0n)*n*Pi + Mn*(xi*Pi-2*D)*c(1, 2)
    C1N = (3*Qn+4*H-en)*n*Pi*c(3, 4) - J*D*n*c(1, 4) - Mn*D*c(1, 2)
    for label, p, cap in (("D_m", Dm, 13), ("j numerator", J, 4),
                          ("beta numerator", betaN, 13), ("Phi numerator", phiN, 13),
                          ("C0 numerator", C0N, 17), ("C1 numerator", C1N, 17)):
        bounded(p, cap, label)

    def affine_product(a, b):
        v0, v1 = a
        w0, w1 = b
        return v0*w0, v1*w0+v0*w1, v1*w1

    # All three columns here have denominator S=H^2*n*Pi.
    An = tuple(n*p for p in affine_product((betaN-gn*Pi, betaN-zn*Pi),
                                           (2*Mn, Qn+4*zn)))
    Bn = affine_product((gn, zn), (C0N, C1N))
    En = (P([0]), -n*phiN*gn*c(1, 6), -n*phiN*zn*c(1, 6))
    T0, T1 = n*Pi, 2*D - xi*Pi
    bounded(T0, 9, "padded old quadratic constant")
    bounded(T1, 9, "padded old quadratic linear coefficient")
    old_cols = []
    for col in (An, Bn, En):
        x0, x1, x2 = [bounded(p, 25, "unreduced old numerator") for p in col]
        y0, y1 = D*x0 - T0*x2, D*x1 - T1*x2
        need((y0 + T0*x2, y1 + T1*x2, D*x2) == tuple(D*p for p in col),
             "single fixed padded cancellation multiply-back")
        old_cols.append((bounded(y0, 34, "old constant row"),
                         bounded(y1, 34, "old linear row")))

    # Common origin row scale D_m*H*Pi^2; no division by i or A.
    D0N = (16*B-5*A+4*b3)*rN**2 - 4*H*R
    thetaN = ((n-3)*Pi-4*D)*c(3, 10)
    iN = 3*Dm*Pi + D0N*thetaN
    bounded(D0N, 13, "origin D0 numerator")
    bounded(thetaN, 9, "origin theta numerator")
    bounded(iN, 22, "origin i numerator")
    o_row = (J*thetaN*(-8*n*thetaN*rN**2-4*iN),
             -iN*(12*H*Pi + J*(thetaN+(15*n-6*xi)*Pi))*c(1, 2),
             J*iN*(n*Pi-thetaN*c(1, 3)))
    rows = tuple(zip(*old_cols)) + (tuple(bounded(v, 35, "origin row") for v in o_row),)
    s_old = bounded(H**2*n*Pi*D, 34, "common old row scale")
    s_o = bounded(Dm*H*Pi**2, 31, "common origin row scale")
    raw = bounded(det3(rows), DEG_CAP, "univariate determinant")
    return raw, rows, (s_old, s_o), guards, B


def literal_witness():
    # Rebuild a second way at exactly t=1/2 in F11. Use the literal old
    # cubic, formal factor X-r, secant/plus definitions and unshifted squares.
    p = 11
    def m(a):
        return a % p

    def inv(a):
        return pow(m(a), -1, p)

    t, r = inv(2), m(14*inv(27))
    A, B = m(d5(2*t)), m(d5(t))
    b1 = m(3-40*t)
    b2 = m(-2*(4752*t**5-5280*t**4+1800*t**3-240*t*t+1))
    b3 = m(-528*t**5)
    fr = m(r*r*(2-r))
    kap = m((2+b1*r+b2*r*r+b3*r**3)*inv(3*A*fr))
    h2 = m(b3+3*A*kap)
    j, e = m(-2*inv(h2*r)), m(-(b2-6*A*kap)*inv(h2)-r)
    need(tuple(map(m, (-h2*r*j, h2*(j+r*e), -h2*(e+r), h2))) ==
         tuple(map(m, (2, b1, b2-6*A*kap, b3+3*A*kap))),
         "literal witness harmonic monic factor multiply-back")
    q, xi = m(4-2*e+j), m((e-2)*inv(j))
    d0, d1 = m((16*B-5*A)*inv(A)-12*kap), m(-3+12*kap)
    a, gamma = m(4*h2*inv(A)), m(20-8*e+3*j)
    g = m(gamma*inv(4))
    zeta = m(-(d0+2*d1+a*g*(xi*r-1))*inv(a*r*(1-2*xi)))
    pi = m(a*r*(g-2*zeta)*inv(d1-a*zeta))
    chi = m(1-3*j*inv(2*pi))
    phi = m(2*zeta-2*chi*inv(3)-3*e+3*j*inv(2)+14*inv(3))
    lp = m(q*inv(phi))
    lp0 = m(chi*lp)
    Mplus0 = m(-4*inv(5)+2*lp)
    Mzero0 = m(-2*(4*zeta*inv(5)-lp0)+(gamma+2-e)*inv(5))
    L0 = m(Mzero0-chi*Mplus0)
    need((A, B, j, q, e, g, zeta, xi, pi, phi, L0) ==
         (1, 0, 3, 10, 4, 2, 10, 8, 1, 3, 0), "literal original witness scalars")
    need((pi, m(-2-xi*pi)) == (1, 1), "true old quotient X^2+X+1")

    def con(k):
        return m(k), 0

    def scale(k, a):
        return m(k*a[0]), m(k*a[1])

    def add(a, b):
        return m(a[0]+b[0]), m(a[1]+b[1])

    def mul(a, b):
        a0, a1 = a
        b0, b1 = b
        return m(a0*b0-a1*b1), m(a0*b1+a1*b0-a1*b1)

    def invx(a):
        a0, a1 = a
        b = scale(inv(a0*a0-a0*a1+a1*a1), (a0-a1, -a1))
        need(mul(a, b) == (1, 0), "literal witness quotient inverse")
        return b

    X = (0, 1)
    X2 = mul(X, X)
    xm1, delta = add(X, con(-1)), add(X, con(-2))
    Qtau = add(add(X2, scale(-e, X)), con(j))
    B_old = mul(xm1, Qtau)
    Z = add(con(g), scale(zeta, delta))
    f = scale(-1, mul(X2, delta))
    et = mul(X, invx(Z))
    V = add(f, mul(B_old, et))
    Wv = scale(inv(12), add(add(con(14), scale(-3, X2)), scale(-3, X)))
    L1, L2, trin = scale(-3*inv(2), X), delta, add(scale(3, X), con(-7))
    cstar = m(15*inv(2)+3*(4-e)*inv(q))
    F2 = scale(inv(3*q), f)
    F1 = add(scale(inv(q), X2), scale(cstar, F2))
    R1 = mul(mul(xm1, add(mul(L1, trin),
                           mul(Qtau, add(con(-3*inv(q)), scale(cstar*inv(q), delta))))),
             invx(scale(3, delta)))
    R2 = scale(inv(3), mul(xm1, add(trin, scale(inv(q), Qtau))))
    E0 = mul(V, add(et, con(4*inv(q))))
    E1 = add(F1, mul(et, add(R1, mul(L1, Wv))))
    E2 = add(F2, mul(et, add(R2, mul(L2, Wv))))
    E1s = add(E1, scale(-cstar, E2))
    need((E0, E1, E2, E1s) == ((7, 8), (10, 1), (2, 10), (6, 3)),
         "literal old divided rows and exact shift")
    den = mul(X2, delta)
    num = scale(q, mul(Z, Z))
    old = []
    for Ecol in (E0, E1s, E2):
        col = mul(mul(num, Ecol), invx(den))
        need(mul(den, col) == mul(num, Ecol), "literal common old multiplier")
        old.append((m(col[0]+2*col[1]), col[1]))
    need(old == [(7, 0), (6, 10), (2, 2)] and mul(num, E1s) == (4, 4),
         "corrected ERRATUM B: multiply back against literal E1-c*E2")

    # The exact origin square before its common scale and shift. In this
    # formal witness Lc(0)=0, so the m(0)N_o term is exactly zero.
    C = m(a*r*j)
    Io, No = m(3*j+d0*L0), m(C*L0)
    need(No == 0 and Io != 0, "formal origin head")
    Wo = m(4*inv(3*A)*Io)
    r0, r1, r2 = 4*q*j, -j*(3*q+4-e), q*(7*q-j)*inv(3)
    u0 = m(No*(q*q*No-Io*r0))
    u1 = m(Io*No*r1)
    u2 = m(Io*(No*r2-2*Wo*q*q))
    need((u0, u1, u2) == (0, 0, 4), "unshifted literal origin row")
    origin = tuple(m(x*inv(q*C*j*j)) for x in (u0, u1-cstar*u2, u2))
    rawrows = tuple(zip(*old)) + (origin,)
    need(rawrows == ((7, 6, 2), (0, 10, 2), (0, 6, 8))
         and m(det3(rawrows)) == 3, "corrected independent formal determinant")
    return rawrows


def witness_on_coefficients(raw, rows, scales, guards, B):
    def at(p):
        v = 0
        for a in reversed(coefficients(p)):
            v = (6*v+a.numerator*pow(a.denominator, -1, 11)) % 11
        return v

    lit = literal_witness()
    need([at(p) for _, p in guards] == [6, 1, 1, 5, 7, 9, 1, 1] and at(B) == 0,
         "all protective factors paid at the formal coefficient point")
    s0, s1 = map(at, scales)
    need((s0, s1) == (6, 4), "one true common scale for each old row and origin row")
    pts = tuple(tuple(map(at, row)) for row in rows)
    need(pts == tuple(tuple(s*a % 11 for a in row)
                     for s, row in zip((s0, s0, s1), lit)), "literal vs exact constructed rows")
    need(pts == ((9, 3, 1), (0, 5, 1), (0, 2, 10))
         and det3(pts) % 11 == at(raw) == 3, "cleared determinant independent comparison")
    return {"p": 11, "t": 6, "unscaled_rows": lit, "scaled_rows": pts, "det": 3}


def primitive(fl, raw):
    a = coefficients(raw)
    need(a and len(a)-1 <= DEG_CAP and a[-1] != 0, "nonzero exact determinant")
    den = lcm(*(x.denominator for x in a))
    ai = [x.numerator * (den // x.denominator) for x in a]
    need(all(Fraction(i, den) == x for i, x in zip(ai, a)), "coefficientwise denominator clearing")
    cont = gcd(*ai)
    need(cont > 0 and max(den.bit_length(), cont.bit_length()) <= BITS, "primitive content size")
    if ai[-1] < 0:
        cont = -cont
    f = [i // cont for i in ai]
    need([cont*i for i in f] == ai and all(i.bit_length() <= BITS for i in f),
         "exact signed integer content multiply-back")
    need(fl.fmpq_poly(f)*cont == raw*den, "complete rational determinant multiply-back")
    return f, (cont, den)


def divmod_checked(a, b):
    need(bool(b), "nonzero exact divisor")
    q, r = divmod(a, b)
    need(q*b+r == a and r.degree() < b.degree(), "exact univariate division multiply-back")
    return q, r


def record(fl, raw, rows, scales, guards, B, hand):
    Z, P = fl.fmpz_poly, fl.fmpq_poly
    f, scalar = primitive(fl, raw)
    F = Z(f)
    unit, raw_factors = F.factor()
    fact = sorted(raw_factors, key=lambda item:
                  (item[0].degree(), tuple(map(int, item[0].coeffs()))))
    need(len(fact) <= DEG_CAP, "factor count cap")
    back = Z([int(unit)])
    keep = Z([1])
    omit = Z([1])
    radical = Z([1])
    seen = set()
    data = []
    guard_distinct, guard_mult = [0]*len(guards), [0]*len(guards)
    for p, mult in fact:
        a = tuple(map(int, p.coeffs()))
        e, d = int(mult), p.degree()
        need(e >= 1 and d >= 1 and d*e <= DEG_CAP and len(a) == d+1
             and a[-1] != 0 and a not in seen and max(x.bit_length() for x in a) <= BITS,
             "bounded distinct exact factor")
        seen.add(a)
        pe = p**e
        back *= pe
        fQ = P(list(a))
        names = []
        for j, (name, g) in enumerate(guards):
            if not divmod_checked(g, fQ)[1]:
                names.append(name)
                guard_distinct[j] += d
                guard_mult[j] += d*e
        if names:
            omit *= pe
        else:
            keep *= pe
            radical *= p
        data.append({"degree": d, "multiplicity": e, "factor_ascending": list(a),
                     "paid_guard_factors": names})
    need(F == back == keep*omit*int(unit)
         and F.degree() == sum(o["degree"]*o["multiplicity"] for o in data)
         and keep.degree()+omit.degree() == F.degree(),
         "exact complete factorization and paid saturation multiply-back")

    # Two overlap degrees only: no factoring/solving on these loci and
    # neither polynomial is allowed to remove a candidate from this receipt.
    m_old = bounded(rows[0][1]*rows[1][2]-rows[0][2]*rows[1][1], 68, "old minor metadata")
    support = P(list(map(int, radical.coeffs())))
    def overlap(pol):
        g = support.gcd(pol)
        need(not divmod_checked(support, g)[1] and not divmod_checked(pol, g)[1],
             "paid overlap gcd multiply-back")
        return g.degree()

    packet = {
        "scope": "physical X10=0 separated off-marker; coefficient-only necessary support",
        "hand_mod11": hand,
        "row_entry_degrees": [[p.degree() for p in row] for row in rows],
        "row_scale_degrees": [p.degree() for p in scales],
        "raw_degree": F.degree(),
        "raw_equals_primitive_times_num_den": scalar,
        "primitive_ascending": f,
        "primitive_sha256": sha256(dumps(f, separators=(",", ":")).encode()).hexdigest(),
        "factor_unit": int(unit),
        "factorization": data,
        "guards": [{"name": name, "degree": g.degree(), "common_distinct_degree": a,
                    "common_degree_counting_selector_multiplicity": b}
                   for (name, g), a, b in zip(guards, guard_distinct, guard_mult)],
        "removed_degree_counting_multiplicity": omit.degree(),
        "remaining_degree_counting_multiplicity": keep.degree(),
        "remaining_radical_degree": radical.degree(),
        "old_minor_metadata": {"degree": m_old.degree(), "support_overlap_degree": overlap(m_old)},
        "marker_B_metadata": {"degree": B.degree(), "support_overlap_degree": overlap(B)},
        "status": "COMPLETE coefficient formation; retained support is necessary only",
    }
    output = dumps(packet, sort_keys=True, separators=(",", ":"))
    need(len(output.encode())+1 <= OUTPUT_CAP, "fixed bounded exact receipt")
    return output


def timeout(_sig, _frame):
    raise TimeoutError("fixed selector wall cap; no coefficient receipt")


def main():
    need(len(sys.argv) == 1 and __debug__, "fixed run with no arguments")
    setrlimit(RLIMIT_CPU, (20, 22))
    setrlimit(RLIMIT_AS, (768*2**20, 768*2**20))
    signal(SIGALRM, timeout)
    alarm(30)
    authenticate()
    import flint as fl
    need(fl.__version__ == "0.9.0", "exact original FLINT interface version")
    print("origin-coefficients: sources authenticated", file=sys.stderr, flush=True)
    raw, rows, scales, guards, B = build(fl)
    hand = witness_on_coefficients(raw, rows, scales, guards, B)
    print("origin-coefficients: corrected independent witness checked", file=sys.stderr, flush=True)
    output = record(fl, raw, rows, scales, guards, B, hand)
    print(output, flush=True)
    alarm(0)


if __name__ == "__main__":
    main()
