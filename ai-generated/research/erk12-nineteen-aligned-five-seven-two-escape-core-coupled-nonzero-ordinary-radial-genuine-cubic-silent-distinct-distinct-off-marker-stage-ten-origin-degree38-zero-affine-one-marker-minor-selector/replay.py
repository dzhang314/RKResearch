"""Held one-minor zero-affine origin witness over F13[t]/p38."""
from hashlib import sha256
from itertools import permutations
from json import dumps, loads
from pathlib import Path
from resource import RLIMIT_AS, RLIMIT_CPU, setrlimit
from signal import SIGALRM, alarm, signal
import sys

P, T_CAP, Z_CAP = 13, 99, 8
READ_CAP, OUTPUT_CAP = 128*1024, 16*1024
PIN_SHA = "7c0b84f6906dbba6bf37112be06e11bf6edff643266898db07adac135cbc1dc2"
COEFFICIENT_SHA = "5ea30265f2e072f2efa143b51cc6d05820ea8959dba45b07f5cecb32a6775554"
REAL_SHA = "923a1f62a055a20dd1b2cb9d9306f1603ef91c22ec853027715a6a3729ccbe31"
D5_ASC = (-1, 20, -120, 300, -330, 132)
F4_ASC = (9, -270, 3330, -13596, 17600)


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def read(path):
    with path.open("rb") as f:
        v = f.read(READ_CAP+1)
    need(len(v) <= READ_CAP, "fixed input cap")
    return v


def factor_wire():
    here = Path(__file__).resolve().parent
    raw = read(here / "PINNED.tsv")
    need(sha256(raw).hexdigest() == PIN_SHA, "immutable pin list")
    rows = [r.split("\t") for r in raw.decode("utf-8").splitlines()]
    need(len(rows) == 6 and len(set(map(tuple, rows))) == 6, "six exact source pins")
    receipts = {}
    for h, path in rows:
        pieces = Path(path).parts
        need(len(pieces) == 4 and pieces[:2] == ("ai-generated", "research")
             and all(x not in ("", ".", "..") for x in pieces), "exact sibling path")
        data = read(here.parent.joinpath(*pieces[2:]))
        need(sha256(data).hexdigest() == h, "immutable input: " + path)
        if pieces[-1] == "receipt.txt":
            need(h in (COEFFICIENT_SHA, REAL_SHA), "fixed parent receipt identity")
            receipts[h] = loads(data)
    cf, rf = receipts[COEFFICIENT_SHA], receipts[REAL_SHA]
    need((cf["raw_degree"], cf["remaining_radical_degree"]) == (94, 42)
         and rf["parent_receipt_sha256"] == COEFFICIENT_SHA
         and rf["quartic"]["factor_ascending"] == list(F4_ASC)
         and rf["degree38"]["retained_algebraic_degree"] == 38
         and rf["degree38"]["ordered_sign_counts_Q_T"] == {"++": 12, "+-": 1, "-+": 3, "--": 0},
         "exact original degree38 support binding")
    factors = [x for x in cf["factorization"] if x["paid_guard_factors"] == []]
    factors.sort(key=lambda x: x["degree"])
    need([(x["degree"], x["multiplicity"]) for x in factors] == [(4, 1), (38, 1)]
         and factors[0]["factor_ascending"] == list(F4_ASC),
         "exactly two archived factors; no refactorization")
    result = factors[1]["factor_ascending"]
    need(type(result) is list and len(result) == 39
         and all(type(v) is int and v.bit_length() <= 2048 for v in result)
         and result[-1] % P == 12, "actual degree38 leader is a unit at 13")
    return tuple(result)


def rat(a, b):
    return a*pow(b % P, -1, P) % P


class T:
    """Short dense F13[t] coefficients; no implicit monic normalization."""
    __slots__ = ("a",)

    def __init__(self, a=0):
        if isinstance(a, T):
            self.a = a.a
            return
        v = [a % P] if isinstance(a, int) else [x % P for x in a]
        need(len(v) <= T_CAP+1, "t coefficient cap")
        while v and not v[-1]:
            v.pop()
        self.a = tuple(v)

    def degree(self):
        return len(self.a)-1

    def __bool__(self):
        return bool(self.a)

    def __eq__(self, b):
        return self.a == T(b).a

    def __neg__(self):
        return T([-a for a in self.a])

    def __add__(self, other):
        b = T(other)
        v = [0]*max(len(self.a), len(b.a))
        for i, x in enumerate(self.a):
            v[i] += x
        for i, x in enumerate(b.a):
            v[i] += x
        return T(v)

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-T(b))

    def __rsub__(self, b):
        return T(b) + (-self)

    def __mul__(self, other):
        b = T(other)
        if not self or not b:
            return T()
        need(self.degree()+b.degree() <= T_CAP, "t product degree cap")
        v = [0]*(len(self.a)+len(b.a)-1)
        for i, x in enumerate(self.a):
            for j, y in enumerate(b.a):
                v[i+j] += x*y
        return T(v)

    __rmul__ = __mul__

    def __pow__(self, power):
        need(type(power) is int and 0 <= power <= 5, "fixed small t exponent")
        v = T(1)
        for _ in range(power):
            v *= self
        return v

    def at(self, x):
        v = 0
        for a in reversed(self.a):
            v = (v*x+a) % P
        return v


def tr(a):
    v = [T(x) for x in a]
    need(len(v) <= Z_CAP+1, "receiver/marker polynomial size")
    while v and not v[-1]:
        v.pop()
    return v


def zadd(*args):
    v = [T()]*max(map(len, args), default=0)
    for a in args:
        for i, x in enumerate(a):
            v[i] += x
    return tr(v)


def zmul(a, b):
    if not a or not b:
        return []
    need(len(a)+len(b)-2 <= Z_CAP, "receiver/marker product cap")
    v = [T()]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            v[i+j] += x*y
    return tr(v)


def zscale(a, s):
    return tr([s*x for x in a])


def zcoeff(a, i):
    return a[i] if i < len(a) else T()


def zcap(a, d, b):
    need(len(a) <= d+1 and all(x.degree() <= b for x in a),
         "source receiver and t degree caps")
    return a


def d5(x):
    return sum(a*x**i for i, a in enumerate(D5_ASC))


def flat_head(t):
    # Exact source formulas, with only licensed n^2 and N already canceled.
    A, B, b3 = d5(2*t), d5(t), -528*t**5
    n = 1584*t**4-1320*t**3+360*t*t-36*t+1
    Qt = 528*t**4-528*t**3+180*t*t-24*t+1
    R, rN = n+40*t*Qt, 2*n
    N = 40*t*n-R
    K = 40*t*(Qt-n)
    H = 5*n-n*n+K
    D = 3*(n+1)*R-rN*(3*A+4*b3)
    xi, jN, en = (1-n)*rat(1, 2), -4*n, 8*n+2*K
    qN, th0 = n*jN, (n-3)*N-D
    U = 4*R-2*(3*A+4*b3)-40*t*(n-3)-2-8*n
    ups = n*U
    fstar = -24*t*T(F4_ASC)
    F = n*n*fstar
    L = rat(3, 2)*n*(U*N-n*fstar)
    need(ups == D-(n-3)*N-2*n-8*n*n and 4*F == jN*(D+(3+9*n)*N)
         and 2*L == 3*(ups*N-F), "paid origin and Phi numerators")
    vs = tr([-rat(6, 5)*U*th0, -rat(6, 5)*fstar*th0+4*L])
    need(zscale(vs, n*n) == tr([rat(3, 10)*ups*jN*th0,
                                  -rat(6, 5)*F*th0-qN*L]),
         "licensed n^2 polynomial multiply-back")
    eb = zcap(zadd(zmul(tr([-rN, R]), vs), tr([0, 0, 4*A*L])), 2, 19)
    Dm = A*rN*rN
    dn = tr([(16*B-5*A+4*b3)*rN*rN-4*H*R, 4*H*R-3*Dm-4*b3*rN*rN])
    kn = zcap(zadd(tr([14*qN, -3*qN, -3*qN]),
                   zscale(zmul(tr([-1, 1]), tr([2*H-en+3*qN, H])), 4)), 2, 8)
    br = ups-jN*(3+9*n)*rat(1, 4)
    need(3*jN*D*rat(1, 4)+2*L == 3*N*br, "licensed common N multiply-back")
    a = 12*A*F*br
    I = zcap(zadd(tr([0, -2*a, a]),
                  zscale(zadd(tr([3*F*jN, -3*F*jN*xi]), zscale(kn, L)), 4*A),
                  zmul(dn, vs)), 2, 27)
    E = zcap(zscale(eb, 4*H), 2, 27)
    HB = zcap(zmul(tr([-1, 1]), tr([jN, -en, H])), 3, 8)
    Fhead = zcap(zadd(zmul(tr([0, 0, 2, -1]), I), zscale(zmul(HB, eb), 4)), 5, 27)
    t0 = 7
    need(tuple(zcoeff(I, i).at(t0) for i in range(3)) == (11, 6, 10)
         and tuple(zcoeff(E, i).at(t0) for i in range(3)) == (8, 10, 0)
         and tuple(zcoeff(Fhead, i).at(t0) for i in range(6)) == (9, 3, 7, 7, 11, 3),
         "formal common scale, old literal head witness; not a candidate")
    return Fhead


def marker_remainder(a):
    mod = tr([rat(x, D5_ASC[-1]) for x in D5_ASC])
    need(len(mod) == 6 and mod[-1] == 1, "true fixed monic marker")
    v = tr(a)
    q = [T()]*max(0, len(v)-5)
    for k in range(len(v)-1, 4, -1):
        c = v[k]
        q[k-5] = c
        for j, m in enumerate(mod):
            v[k-5+j] -= c*m
        need(not v[k], "literal monic marker cancellation")
    r = tr(v[:5])
    need(zadd(zmul(tr(q), mod), r) == tr(a) and len(r) <= 5,
         "monic marker quotient multiply-back")
    return r


def selected_matrix(t, Fhead):
    # Hphys = t^5*Hflat(Z/t); never invert t in this residue construction.
    Hphys = tr([zcoeff(Fhead, i)*t**(5-i) for i in range(6)])
    A = zcap(zmul(tr([-2*t, 1]), Hphys), 6, 33)
    psi = tr([0, 0]+[rat(a, i+2) for i, a in enumerate(D5_ASC)])
    need(tuple((i+2)*zcoeff(psi, i+2).at(0) % P for i in range(6))
         == tuple(a % P for a in D5_ASC), "fixed primitive differentiates to Z*D5(Z)")
    theta = zmul(tr([-1, 1]), psi)
    cols = tuple(map(marker_remainder, (A, [T()]+A, [T(), T()]+A, theta)))
    rows = tuple(tuple(zcoeff(col, j) for col in cols) for j in range(4))
    need(tuple(tuple(c.at(7) for c in row) for row in rows)
         == ((10, 5, 11, 12), (6, 1, 6, 12), (3, 8, 8, 3), (10, 11, 10, 9)),
         "correct fixed-coordinate formal marker column layout")
    return rows


def only_minor(rows):
    d = T()
    for p in permutations(range(4)):
        sign = (-1)**sum(p[i] > p[j] for i in range(4) for j in range(i+1, 4))
        v = T(sign)
        for i in range(4):
            v *= rows[i][p[i]]
        d += v
    need(d.at(7) == 2, "formal determinant with exact column and row scales")
    return d


def t_rem(a, modulus):
    need(modulus.degree() == 38 and modulus.a[-1] == 1, "actual monic base residue")
    v = list(a.a)
    q = [0]*max(0, len(v)-38)
    for k in range(len(v)-1, 37, -1):
        c = v[k]
        q[k-38] = c
        for j, b in enumerate(modulus.a):
            v[k-38+j] = (v[k-38+j]-c*b) % P
        need(v[k] == 0, "literal monic base cancellation")
    q, r = T(q), T(v[:38])
    need(a == q*modulus+r and r.degree() < 38, "exact quotient reduction multiply-back")
    return r


def timeout(_sig, _frame):
    raise TimeoutError("fixed marker-witness cap; no accepted residue result")


def main():
    need(len(sys.argv) == 1 and __debug__, "one immutable minor and no alternate inputs")
    setrlimit(RLIMIT_CPU, (5, 6))
    setrlimit(RLIMIT_AS, (128*2**20, 128*2**20))
    signal(SIGALRM, timeout)
    alarm(10)
    saved = factor_wire()
    t = T([0, 1])
    H = flat_head(t)
    d = only_minor(selected_matrix(t, H))
    b = rat(1, saved[-1])*T(saved)
    r = t_rem(d, b)
    output = dumps({
        "mode": "physical X10=0, conditional genuine zero-affine identity only",
        "prime": 13,
        "base_degree": 38,
        "base_original_leader_mod13": 12,
        "row_indices": [0, 1, 2, 3],
        "determinant_degree_before_base_reduction": d.degree(),
        "remainder_degree": r.degree(),
        "remainder_ascending": list(r.a),
        "formal_row_layout": "t=1/2 modulo 13, determinant 2, not a candidate",
        "status": "NONZERO: excludes the normalized zero-affine identity on the paid ingress"
                  if r else "OPEN: chosen exact residue minor is zero",
    }, sort_keys=True, separators=(",", ":"))
    need(len(output.encode())+1 <= OUTPUT_CAP, "fixed bounded coefficient receipt")
    print(output, flush=True)
    alarm(0)


if __name__ == "__main__":
    main()
