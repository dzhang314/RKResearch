#!/usr/bin/env python3
"""Center one: the literal five-slot gate and leading scalar, only in the oriented residue."""
from hashlib import sha256
from math import factorial
from pathlib import Path
import json
import sys

P, OPEN, INV = 1031, 559, 876
MOD = (849, 677, 798, 1)  # x=1470*a, increasing coefficient order
HEAD = (569, 254, 754)
BEZ = (350, 934, 248)
CUBIC_BEZ = (760, 650)
N_HEAD = 4167
BASE = "2a8812f3013ee524399a2489af25c324bdb567ca"
RECEIPT = "c9b8821389d290e451c46a89d39d6fb435d03f9a0ce5df82d8e3ebfc056e1aba"
BLUEPRINT = "b3b48fda01842077156945cbc3f2652a699c62650b32530d091febf727f13831"
LEAF = "SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueReplayData"
LIMIT = {"width": 5, "model_mul": 30000, "scalar_bits": 22, "digits_per_input": 18000,
         "digits_total": 600000, "power": N_HEAD, "receipt_bytes": 32768, "lean_bytes": 32768}
D = "ai-generated/lean/RKCert/ReviewedNative"
A_PREFIX = "SDIRK8CleanOpeningArchive"
PINS = {
    "Q0Factor": "e95abbc41e3f05854fdb911efea42de77dc48349b94f4903ca89883bbeb45283",
    "ExteriorPencil": "1e314aece02ccdcaa8480bb784a5430d7fe290742ff17a61278fff0aa1715c85",
    "ExteriorMiddleScale": "164e9ff09d5e9dd2fa82f89c76cbd48472c5043bfd7e9e5dc3d1992b8276ebf0",
    "NormalizedColumns": "dc6ca2af1868e29ae2d0e3edc6926434f39c90315ae49eed0a3a207fd7b83830",
    "HistoricalMomentTables": "0303b6972eb3a036c9a71a0de67df941563b67d51c45d98b44fb7a55bc17bcf8",
    "HistoricalClockSlots": "0a04542863e968990634f9b6ef84c55f36397f4e701c27c46376ac89860f0be6",
    "HistoricalOrdinaryRows": "6da3899ced28714d85fb803856f7b87b6e73773243bbdd5a5acd97bfa9a66b3d",
    "HistoricalInternalMinorScale": "ca51472c3bfa6354a1198755454b5f1edbdfc864337c5e815230276a8930815f",
    "HistoricalWordTwoHead": "0aaa231c184a2c834f7d213305fbb2537480d900091701959560a8533ac2ae89",
    "Forward": "bf8a4f7ac10a7294a2e6f3ebb7b5d22ce7d4b2ac4cf3dacc33ca283f87064743",
    "VerticalCenter2RawGate": "929bf89d2962cbda6ae8ba999e40210aeda45ca34b1532cf36d6c03395ff60be",
    "VerticalCenter2Suffix": "b4361ed6d6f3578065197e98d44c8b06a102112b33a10e695c79d4457922d3f9",
    "VerticalCenter1A01ResiduePolynomial": "8fb3668e488eb2f578b40ed193fab2c9f864584811a12eb8dcf0a57a92c3ade3",
    "VerticalCenter1I38MonicGate": "a336245373a1183b98548c5696bbe77ee60fa87c6552523050963cf7cb3f2ef2",
    "VerticalCenter1I38MonicScaleRead": "d484341f1bb6d824ee82442414410d8624625f64c55fb3e4966b468a8ad4f064",
    "VerticalCenter1I38GateJetUnique": "feb708da90c959f99b1a9dc00429e35192e2dd59135212835271010e7a794a4f",
    "VerticalCenter1I38ScaleUnit": "bc2ce2c99b24679d73cd99dc0e1f212c3d95aa685f49f6939e7d07325e031654",
    "VerticalCenter1I38NormalizedBank": "00712f1c29787a5fe5b6f39802b6eda1974db3ba58402d8e524836cc29afe39e",
    "VerticalCenter1I38WordHeadFactor": "459a622739f8469589e5261659e31fa741784a10a0b41b9cc1f7baba20e6da39",
    "VerticalCenter1I38FourthWordHead": "b3c6be683deb0eda7db2774e172caab211f8870cceffc4a8a9b2cfc43c8d30d9",
    "VerticalCenter1I38RearR2Unit": "d4ee8a5e12d20ea5415263e6b048f809e8a0fa206b8596ab3618fb5fde84332a",
    "VerticalCenter1RawQOrderTwo": "1176860d89b367d3c65b2f7392830676a13028aef8f96d5702aa631e5068adf5",
}
COUNT = {"model_mul": 0, "scalar_bits": 0, "digits": 0}
M = tuple((40320 // factorial(i)) % P for i in range(9))


def need(p, why):
    if not p:
        raise ValueError(why)


def read_pin(p, pin, cap):
    need(p.is_file() and p.stat().st_size <= cap, f"{p.name}: size")
    b = p.read_bytes()
    need(sha256(b).hexdigest() == pin, f"{p.name}: SHA256")
    return b


def small(z):
    bits = abs(z).bit_length()
    need(bits <= LIMIT["scalar_bits"], "modular scalar register")
    COUNT["scalar_bits"] = max(COUNT["scalar_bits"], bits)
    return z % P


def stream_mod(s):
    need(isinstance(s, str) and 0 < len(s) <= LIMIT["digits_per_input"], "receipt digit count")
    neg = s[0] == "-"
    d = s[neg:]
    need(d and d.isascii() and d.isdecimal() and (d[0] != "0" or d == "0") and s != "-0",
         "receipt canonical decimal")
    COUNT["digits"] += len(d)
    need(COUNT["digits"] <= LIMIT["digits_total"], "receipt total digit cap")
    q = 0
    for ch in d:
        q = small(q * 10 + ord(ch) - 48)
    return small(-q if neg else q)


class A:
    """A degree-less-than-three member of the oriented cubic algebra."""
    __slots__ = ("v",)
    def __init__(self, v):
        self.v = tuple(small(a) for a in v)
        need(len(self.v) == 3, "cubic width")
    def __eq__(self, b):
        return self.v == b.v
    def __bool__(self):
        return any(self.v)
    def __add__(self, b):
        return A(a + b for a, b in zip(self.v, b.v, strict=True))
    def __neg__(self):
        return A(-a for a in self.v)
    def __sub__(self, b):
        return self + (-b)
    def __mul__(self, b):
        COUNT["model_mul"] += 1
        need(COUNT["model_mul"] <= LIMIT["model_mul"], "model multiply cap")
        c = [0] * 5
        for i, ai in enumerate(self.v):
            for j, bj in enumerate(b.v):
                c[i+j] = small(c[i+j] + ai*bj)
        for n in (4, 3):
            for k in range(3):
                c[n-3+k] = small(c[n-3+k] - c[n]*MOD[k])
        return A(c[:3])
    def __pow__(self, n):
        need(0 <= n <= 7, "small cubic power")
        a = AI(1)
        for _ in range(n):
            a = a * self
        return a


def AI(n):
    return A((n % P, 0, 0))


class J:
    """Finite convolution at width one, three, or five only."""
    __slots__ = ("s",)
    def __init__(self, s):
        self.s = tuple(s)
        need(len(self.s) in (1, 3, 5), "Taylor width")
    def __add__(self, b):
        return J(a + b for a, b in zip(self.s, b.s, strict=True))
    def __neg__(self):
        return J(-a for a in self.s)
    def __sub__(self, b):
        return self + (-b)
    def __mul__(self, b):
        n = len(self.s)
        need(n == len(b.s), "convolution width")
        c = [AI(0) for _ in range(n)]
        for i, a in enumerate(self.s):
            if a:
                for j, v in enumerate(b.s[:n-i]):
                    if v:
                        c[i+j] = c[i+j] + a*v
        return J(c)
    def __pow__(self, n):
        need(0 <= n <= 7, "small Taylor power")
        q = self.const(1)
        for _ in range(n):
            q = q * self
        return q
    def scale(self, c):
        return J(A(c % P * a for a in t.v) for t in self.s)
    def const(self, c):
        return J((AI(c),) + (AI(0),) * (len(self.s)-1))
    def cut(self, n):
        return J(self.s[:n])
    def tail2(self, n):
        return J(self.s[2:2+n])


def project(obj):
    e, data = obj["exponent"], obj["numerator"]
    need(type(e) is int and 0 <= e <= LIMIT["power"] and len(data) == 6, "receipt slot")
    h = [stream_mod(d) for d in data]
    p = pow(INV, e, P)
    return A(small(p * small(h[i] + OPEN*h[i+1])) for i in (0, 2, 4))


def tail_head(g, u):
    one, two = g.const(1), g.const(2)
    return ((g**2*u**2*(u-one)).scale(2),
            (g*u*(u.scale(2)-one)*(u-two)).scale(-2),
            ((u-one)**2*(u-two)).scale(2), g.const(0))


def hop(g, h):
    return (-g*h[0], h[0]-g*h[1], h[1]-g*h[2], h[2])


def legs(g, u, w):
    if w:
        h = tail_head(g, u)
        return hop(g, h), h
    one = g.const(1)
    b = (-g**3, (g**2).scale(3), g.scale(-3), one)
    j = (g**2*(u-one), g*(g.const(3)-u.scale(2)), u-g.const(2), g.const(0))
    return b, j


def kernel(g, kind, i, j):
    m, n = M[i+j+1], M[i+j+2]
    if kind == 0:  # mass
        return g.const(m)
    if kind == 1:  # clock, front index i
        return g.const((i+1)*n)
    need(kind == 2, "strict kernel selector")
    return g.const(n) - g.scale(m)


def dot(g, p, q):
    return sum((a*b for a, b in zip(p, q, strict=True)), g.const(0))


def table(g, kind, front, rear, cells):
    k = tuple(tuple(kernel(g, kind, i, j) for j in range(4)) for i in range(4))
    rows = {r: tuple(dot(g, row, rear[r]) for row in k) for r in sorted({r for r, _ in cells})}
    return tuple(dot(g, front[f], rows[r]) for r, f in cells)


def y_projection(g, f, p):
    mass, clock, strict = (table(g, k, f, p, ((0, 0), (0, 1), (1, 0), (1, 1))) for k in range(3))
    def cross(t):
        return t[0]*strict[3]+strict[0]*t[3]-t[1]*strict[2]-strict[1]*t[2]
    return (strict[0]*strict[3]-strict[1]*strict[2], cross(mass), cross(clock)), (mass, clock, strict)


def signed_scalar_bezout():
    c = [0] * 5
    for p, q in ((HEAD, BEZ), (MOD, CUBIC_BEZ)):
        for i, u in enumerate(p):
            for j, v in enumerate(q):
                c[i+j] = small(c[i+j]+u*v)
    need(c == [1,0,0,0,0], "signed cubic multiplier identity")


def signed_three(u, v, w):
    return u[0]*(v[1]*w[2]-v[2]*w[1])-u[1]*(v[0]*w[2]-v[2]*w[0])+u[2]*(v[0]*w[1]-v[1]*w[0])


def normalized(g, u, v):
    front, rear = [[legs(g, z, w) for w in (False, True)] for z in (u, v)]
    cols, tables = [], []
    for wf, wr, sign in ((0, 0, 16), (1, 0, -4), (0, 1, -4), (1, 1, 1)):
        c, t = y_projection(g, front[wf], rear[wr])
        cols.append(tuple(a.scale(sign) for a in c))
        tables.append(t)
    return tuple(cols), tuple(tables)


def cofactor_columns(cols):
    out = []
    for i, width in enumerate((5, 5, 3, 3)):
        a, b, c = (tuple(x.cut(width) for x in cols[j]) for j in range(4) if j != i)
        val = signed_three(a, b, c)
        out.append(-val if i % 2 else val)
    return tuple(out)


def guard(v):
    return v**3*(v-v.const(1))**2*(v-v.const(2))


def raw_q_front_rear(g, u, v, r):
    cu, cv = g*(g.const(3)-u), g*(g.const(3)-v)
    q0 = r[0]
    q1 = g*guard(u)*r[1]+cu*r[0]
    # The rear contribution is needed only through degree two; q3 is not read.
    g, v, cv = g.cut(3), v.cut(3), cv.cut(3)
    q2 = g*guard(v)*r[2]+cv*r[0].cut(3)
    return q0, q1, q2


def forms(g, v, d, n):
    h = tail_head(g, v)
    clock = (g.const(0), h[0], h[1].scale(2), h[2].scale(3))
    return hop(g, h), tuple(d*c-n*x for c, x in zip(clock, h, strict=True))


def middle(g, u, v, q0, q1, q2, front):
    f, r = forms(g, u, q0, q1), forms(g, v, q0, q2)
    cells = ((0, 0), (1, 0) if front else (0, 1))
    m, k, t = (table(g, s, f, r, cells) for s in range(3))
    return t[0]*k[1]-t[1]*k[0], t[0]*m[1]-t[1]*m[0]


def word(g, marks):
    need(len(marks) == 5, "literal ordinary word")
    back = [(AI(2*M[j+2])*g) for j in range(6)]
    for p in reversed(marks):
        back = [(back[j+1]-g*back[j]) if p is None else
                AI(j+1)*p[1]*back[j+1]-p[0]*back[j] for j in range(len(back)-1)]
    f = [AI(1)]
    for p in marks:
        next_f = [AI(0) for _ in range(len(f)+1)]
        for j, c in enumerate(f):
            next_f[j] = next_f[j] - c*(g if p is None else p[0])
            next_f[j+1] = next_f[j+1] + (c if p is None else AI(j+1)*p[1]*c)
        f = next_f
    d = sum((c*AI(2*M[j+2])*g for j, c in enumerate(f)), AI(0))
    need(d == back[0], "independent backward/forward terminal")
    return d


def forward(u, x, z):
    a0, a1 = (AI(1)+u)*(AI(1)+AI(2)*u), -AI(2)-AI(3)*u
    return -AI(6)*a0*z**3+AI(6)*(a0-a1)*x*z**2+(AI(3)*a1-AI(6))*x**2*z+AI(2)*x**3


def head_word(g, u, deck, q0, q1):
    eps = AI(12)*u**2-AI(2)
    eco, oco, bco, rows = [], [], [], []
    for i, (j, k) in enumerate(((1, 2), (0, 2), (0, 1))):
        x, z = deck[i]
        t, y = g*z, z-x
        pre = (deck[j], deck[k], deck[3], deck[4])
        e = t*word(g, pre+(deck[5],))
        o = (x*deck[5][1]-z*deck[5][0])*word(g, pre+(None,))
        b = AI(2)*t*o+(AI(2)*t-y)*e
        be = AI(12)*b
        ze = t*y*be
        eco.append(e)
        oco.append(o)
        bco.append(b)
        rows.append((forward(u, x, t)*be, eps*t*ze, eps*y*ze))
    cross = lambda i, j: deck[i][0]*deck[j][1]-deck[i][1]*deck[j][0]
    cubic_read = forward(u, AI(1), g)*q0-AI(2)*(AI(1)-deck[0][0])*(AI(1)-deck[1][0])*(q0-q1)
    factor = eps**2*(AI(12)**3)*g**3*cubic_read*cross(0,1)*cross(0,2)*cross(1,2)
    factor = factor*bco[0]*bco[1]*bco[2]
    need(factor == signed_three(*rows), "independent signed head factorization")
    return factor, tuple(eco), tuple(oco)


def json_data(x):
    if isinstance(x, A):
        return list(x.v)
    if isinstance(x, J):
        return json_data(x.s)
    if isinstance(x, (list, tuple)):
        return [json_data(v) for v in x]
    raise TypeError(x)


def lean_list(x):
    if isinstance(x, A):
        return "(" + ", ".join(map(str, x.v)) + ")"
    if isinstance(x, J):
        return lean_list(x.s)
    return "[" + ", ".join(lean_list(v) for v in x) + "]"


def source(data):
    ns = "RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical"
    code = ("module\n\npublic import RKCert.ReviewedNative.MonicCoefficientModel\n\n"
            "@[expose] public section\n\n"
            "/-! Modular replay data only. No equality about the actual path is asserted here. -/\n"
            f"namespace {ns}\n\n"
            "abbrev I38ResidueTriple := ℕ×ℕ×ℕ\n\n")
    fields = (
        ("D", "I38ResidueTriple", data["D"]),
        ("G", "List I38ResidueTriple", data["G"]),
        ("GPower", "List (List I38ResidueTriple)", data["GPower"]),
        ("Table", "List (List (List (List I38ResidueTriple)))", data["Table"]),
        ("Columns", "List (List (List I38ResidueTriple))", data["Columns"]),
        ("R", "List (List I38ResidueTriple)", data["R"]),
        ("Q", "List (List I38ResidueTriple)", data["Q"]),
        ("Deck", "List (List I38ResidueTriple)", data["Deck"]),
        ("E", "List I38ResidueTriple", data["E"]),
        ("O", "List I38ResidueTriple", data["O"]),
        ("Head", "I38ResidueTriple", data["Head"]),
        ("HeadInverse", "I38ResidueTriple", data["HeadInverse"]),
    )
    for name, typ, val in fields:
        # Keep matrix group boundaries as physical source lines.
        body = (lean_list(val) if isinstance(val, (A, J)) or all(isinstance(z, A) for z in val)
                else "[\n  " + ",\n  ".join(lean_list(z) for z in val) + "]")
        code += f"def i38ResidueReplay{name} : {typ} := {body}\n\n"
    return (code + f"end {ns}\n").encode()


def main():
    need(len(sys.argv) == 4, "usage: replay.py <pinned checkout> <prior exact receipt> <absent output>")
    repo, old, out = map(Path, sys.argv[1:])
    need(repo.is_dir() and not out.exists() and not out.is_symlink(), "fresh output")
    need(not out.resolve().is_relative_to(repo.resolve()), "output outside checkout")
    for leaf, digest in PINS.items():
        read_pin(repo/D/(A_PREFIX+leaf+".lean"), digest, 65536)
    read_pin(repo/"ai-generated/research/sdirk8-center-one-i38-exact-witness/exact-i38-witness.py",
             BLUEPRINT, 32768)
    prior = json.loads(read_pin(old, RECEIPT, 1024*1024))
    need(prior["shape"] == {"gate_degree": 8, "hashed_hasse_slots": 45, "rows": [0,1,2],
                           "stripped_minor_degree": 6}, "prior receipt schema")
    check = prior["oriented_head_check"]
    need(check["unit"] and check["gcd"] == [1] and check["cubic"] == list(MOD)
         and check["head_numerator"] == list(HEAD) and check["head_multiplier"] == list(BEZ)
         and check["cubic_multiplier"] == list(CUBIC_BEZ), "prior signed cubic endpoint")
    need((1470*INV) % P == 1 and (OPEN**2-2*OPEN-1) % P == 0, "prime constants")
    x, u = A((0,1,0)), AI(OPEN)
    a = AI(INV)*x
    need(a**3+AI(30)*a**2+AI(900)*a+AI(904) == AI(0), "unscaled cubic")
    dd = -a**4*(AI(898)+AI(926)*a+AI(558)*a**2)
    need(project(prior["raw_D"]) == dd, "independent actual D via paid A01")
    G = J(tuple(project(h) for h in prior["candidate_G"][:5]))
    d2 = dd**2
    U = G.const(OPEN)
    V = J((AI(1),d2,AI(0),AI(0),AI(0)))
    need(G.s[0] == a and G.s[1] == (a**2)*d2, "actual initial/tangent")
    C, tables = normalized(G,U,V)
    r = cofactor_columns(C)
    for i in range(4):
        need(r[i].s == tuple(project(s) for s in prior["literal_R"][i][:len(r[i].s)]),
             f"independent exact cofactor projection R{i}")
    need(all(not x for i in (0,1) for x in r[i].s[:2]), "front initial zero")
    need(r[2].s[0] == AI(208)+AI(1011)*a+AI(174)*a**2, "paid live R2 read")
    # Front factors start at 2: padding rear slots 3 and 4 cannot change the gate prefix.
    r2, r3 = (J(y.s+(AI(0),AI(0))) for y in r[2:])
    gate = r[0]*r3-r[1]*r2
    need(all(not t for t in gate.s), "literal gate modulo X^5")
    Qraw = raw_q_front_rear(G,U,V,r)
    need(all(not x for q in Qraw for x in q.s[:2]), "initial q zero")
    for i, q in enumerate(Qraw):
        need(q.s == tuple(project(z) for z in prior["literal_qRaw"][i][:len(q.s)]),
             f"independent projected Q{i}")
    q0, q1 = (q.tail2(3) for q in Qraw[:2])
    q2 = Qraw[2].tail2(1)
    g0, u0, v0 = (q.cut(1) for q in (G,U,V))
    p3 = middle(g0,u0,v0,q0.cut(1),q1.cut(1),q2,True)
    g3, u3, v3 = (q.cut(3) for q in (G,U,V))
    p4 = middle(g3,u3,v3,q0,q1,g3.const(0),False)
    need(all(not x for q in p4 for x in q.s[:2]), "symbolic slot-four zeros agree")
    q_0, q_1, q_2 = q0.s[0],q1.s[0],q2.s[0]
    deck = ((a*(AI(1)+u),AI(1)),(a*(AI(1)+AI(2)*u),AI(1)),(q_1,q_0),
            tuple(q.s[0] for q in p3),tuple(q.s[2] for q in p4),(q_0-q_2,q_0))
    h, e, o = head_word(a,u,deck,q_0,q_1)
    prior_head = prior["stripped_minor"][6]
    need(prior_head["exponent"] == N_HEAD and h == project(prior_head), "independent actual head projection")
    need(AI(pow(1470,N_HEAD,P))*h == A(HEAD), "signed denominator")
    inv = AI(pow(1470,N_HEAD,P))*A(BEZ)
    signed_scalar_bezout()
    need(A(HEAD)*A(BEZ) == AI(1) and h*inv == AI(1), "literal cubic inverse")
    powers = tuple(G**i for i in range(8))
    data = {"D":dd, "G":G, "GPower":powers, "Table":tables, "Columns":C, "R":r,
            "Q":(q0,q1,q2), "Deck":deck, "E":e, "O":o, "Head":h, "HeadInverse":inv}
    lean = source(data)
    order = f"{sha256(lean).hexdigest()}  {D}/{LEAF}.lean\n".encode()
    result = {"scope":"oriented residue only: one literal gate window and signed leading head",
              "baseline":BASE,"generator_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
              "prior_sha256":RECEIPT,"prior_blueprint_sha256":BLUEPRINT,"lean_pins":PINS,
              "limits":LIMIT,"operations":COUNT,"field":P,"opening":OPEN,"monic_cubic":MOD,
              "scaled_head":HEAD,"scaled_head_inverse":BEZ,"cubic_multiplier":CUBIC_BEZ,
              "head_exponent":N_HEAD,"gate":json_data(gate),"D":json_data(dd),
              "G":json_data(G),"R":json_data(r),"Q":json_data((q0,q1,q2)),
              "deck":json_data(deck),"E":json_data(e),"O":json_data(o),"head":json_data(h),
              "head_inverse":json_data(inv),"lean_sha256":sha256(lean).hexdigest(),
              "order_sha256":sha256(order).hexdigest()}
    record = (json.dumps(result, indent=2, sort_keys=True)+"\n").encode()
    need(len(record) <= LIMIT["receipt_bytes"] and len(lean) <= LIMIT["lean_bytes"], "small output")
    out.mkdir()
    (out/"receipt.json").write_bytes(record)
    (out/(LEAF+".lean")).write_bytes(lean)
    (out/"order.sha256").write_bytes(order)
    print("center-one oriented D-gate five slots and literal head pass; receipt " + sha256(record).hexdigest())


if __name__ == "__main__":
    main()
