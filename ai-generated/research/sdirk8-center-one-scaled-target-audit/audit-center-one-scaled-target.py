#!/usr/bin/env python3
"""Audit a candidate for the one actual scaled center-one omitted minor."""
import ast
import hashlib
import itertools
import json
import math
import re
import sys
from pathlib import Path

P, D = 1031, 33
MAX_BIN_MULS = 512
PF = "SDIRK8CleanOpeningArchiveVerticalCenter1"
SRC = Path("ai-generated/lean/RKCert/ReviewedNative")
PINS = {
    PF + "RawR0Residue.lean": "13d9747e02e588b87b44ac5296102320bfa368fe478f14b2e7369741ec30ecac",
    PF + "RawR1Residue.lean": "9fb12fd0ab585ff74a901a610e8beebff46ac2e02c3d560a70cc8f6c99e37162",
    PF + "RawR2Residue.lean": "2eee144f3ad046fdc4dec92d62e807ea357706666503c3c6df7cead8609dfe99",
    PF + "ZProdSuffix.lean": "f4cc29c832b1f802c756191478576d4e470155e52305fec6267ac60db9b0eb3b",
    PF + "CrossSuffix.lean": "0291086f252404d5077593fec34c0b43a16c4a1ec096cdbea99e6314d82d8eed",
    PF + "XProdSuffix.lean": "3534f9101b0398f81c6375fd9d80875c704fa9b40f735d4f5f4caf463d56b866",
    PF + "H1Factor.lean": "083e434d6ba347342e10a2dcad15277db404554a7d2af915b91f3a9821a27d11",
    PF + "ReducedSuffixCollect.lean": "f1923645686bafa60df91fabc5c886151c567376efa4813c8be1f4c923f0035d",
    PF + "OpeningDeckRead.lean": "cc6d8cc1da755acd8c9c8cc1adf7d136a174c591f21c2e83f55f3b9e2cf72255",
    PF + "OpeningWordRead.lean": "d5e24fea8ece595075de51eb500f53161ea511ef9c8f9cabe5e711c5756e4d9c",
    PF + "SuffixTerminalRead.lean": "8c10587a26186c19cb2996ac5bb09372d269452ac51bdf0775af87a4eeb29c0d",
    PF + "TerminalSources.lean": "e4f61484d0acabae17532812ae585e09a0e4c41f46cfb58566bd8eea39c2528d",
    PF + "OrdinaryNodalRead.lean": "17e0fb50e21a2c7b6beebd1c31f74523a223788cca9af5da968f8c350246ec91",
    PF + "OrdinaryPrimitives.lean": "18a786b5f4139460d8e546b2a040c7123c81a33a2153974e9aefd66768c83308",
    PF + "OrdinaryAZRead.lean": "64450eb2e066c09b2d05d75cdc77bdab87052c33730b97bd469121a4a33ee780",
    PF + "OmittedThreeExpr.lean": "11ef208ba1e529e7d4a97b2ce156aad4db2d89d3fa964093669c658dcfe3a717",
    PF + "PaidOrdinaryRead.lean": "a22e35901dbbdcb1f9f84d47ae6fecb400dce5f25769dbc45b513c4bb2a3d5bd",
    PF + "PaidMinorAssembly.lean": "496a2f6f3930a317b37396c00a4863cbfa3b54ac9218ac0d681f6cf0012334bb",
    "SDIRK8CleanOpeningArchiveVerticalCenter2Suffix.lean":
        "b4361ed6d6f3578065197e98d44c8b06a102112b33a10e695c79d4457922d3f9",
    "SDIRK8CleanOpeningArchiveQ0Factor.lean":
        "e95abbc41e3f05854fdb911efea42de77dc48349b94f4903ca89883bbeb45283",
    "GradedIntegralWord.lean": "43bb9d8aa1acd82ac84b689f9fe6d0731f27d77d26f546563d0b944f9da24b9e",
}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def json_bytes(x):
    return (json.dumps(x, indent=2, sort_keys=True) + "\n").encode("utf-8")


def vector_input(text, name, mode, slots):
    typ = "List ZP" if mode == "blocks" else "ZP"
    m = re.findall(rf"^def {name} : {typ} :=\s*(\[[^\n]*\])$", text, re.M)
    need(len(m) == 1, "source did not isolate one literal " + name)
    arr = ast.literal_eval(m[0])
    need(type(arr) is list, "not a list " + name)
    if mode == "blocks":
        need(1 <= len(arr) <= 6 and all(type(v) is list and 1 <= len(v) <= 6 for v in arr),
             "bad Horner block shape " + name)
        arr = [a for v in arr for a in v]
    need(len(arr) in slots and all(type(a) is int and 0 <= a < P for a in arr),
         "bad ascending coefficient list " + name)
    return arr


def mass(j):
    need(1 <= j <= 8, "terminal mass outside stencil")
    a, r = divmod(40320, math.factorial(j))
    need(r == 0, "non-integral factorial mass")
    return a


class Quotient:
    def __init__(self, h, method):
        need(len(h) == D + 1 and h[D] == 1, "not the pinned monic degree-33 shape")
        need(method in ("division", "companion"), "unknown exact arithmetic route")
        self.h = tuple(h)
        self.method = method
        self.mul_count = 0
        self.x = self.vec([0, 1])
        self.one = self.vec([1])
        self.zero = self.vec([])

    def vec(self, v):
        need(len(v) <= D, "operand exceeds 33 slots")
        return tuple(a % P for a in v) + (0,) * (D - len(v))

    def sc(self, n, a):
        return tuple((n * x) % P for x in a)

    def add(self, *vs):
        return tuple(sum(a) % P for a in zip(*vs))

    def sub(self, a, b):
        return tuple((x - y) % P for x, y in zip(a, b))

    def mul(self, a, b):
        need(len(a) == len(b) == D, "binary operand length mismatch")
        self.mul_count += 1
        need(self.mul_count <= MAX_BIN_MULS, "binary multiplication budget exceeded")
        if self.method == "division":
            w = [0] * (2 * D - 1)
            for i, u in enumerate(a):
                for j, v in enumerate(b):
                    w[i+j] = (w[i+j] + u*v) % P
            for i in range(2*D-2, D-1, -1):
                q = w[i]
                for j in range(D+1):
                    k = i-D+j
                    w[k] = (w[k] - q*self.h[j]) % P
            need(not any(w[D:]), "monic reduction left a high coefficient")
            return tuple(w[:D])
        w = self.zero
        for b0 in reversed(b):
            top = w[D-1]
            w = tuple(((w[i-1] if i else 0) - top*self.h[i] + b0*a[i]) % P for i in range(D))
        return w

    def prod(self, *terms):
        need(len(terms) >= 1, "empty product is not needed")
        v = terms[0]
        for t in terms[1:]:
            v = self.mul(v,t)
        return v


def wedge_path(a, raw, suff):
    mul, prod, sc, add, sub = a.mul, a.prod, a.sc, a.add, a.sub
    g, one = a.x, a.one
    r0, r1, r2 = map(a.vec, raw)
    s0, s1, s2 = map(a.vec, suff)
    guard = 559**3 * 558**2 * 557 % P
    g2, g3 = mul(g,g), prod(g,g,g)
    p = [(sc(560,g), one), (sc(1119,g), one), (mul(g,sub(sc(guard,r1),sc(556,r0))),r0)]
    d = mul(g,r2)
    h = [sub(sc(2*mass(j+3),g),sc(2*mass(j+2),g2)) for j in range(5)]
    e = [sc(2*mass(j+2),g) for j in range(5)]
    jsrc = [sub(sc(2*mass(j+1),g3),sc(2*mass(j+4),one)) for j in range(5)]

    def suffix(t):
        return [add(sc((j+1)*(j+2),mul(s0,t[j+2])),
                    sc(-(j+1),mul(s1,t[j+1])),mul(s2,t[j])) for j in range(3)]

    ht, et, jt = map(suffix, (h,e,jsrc))
    rows = []
    for i, (ia, ib) in enumerate(((1,2),(0,2),(0,1))):
        xa, za = p[ia]
        xb, zb = p[ib]

        def word(t):
            return add(sc(2,prod(za,zb,t[2])),
                       sc(-1,mul(add(mul(za,xb),mul(xa,zb)),t[1])),prod(xa,xb,t[0]))

        hv, ev, jv = map(word, (ht,et,jt))
        n,z = p[i]
        q,y = mul(g,z),sub(z,n)
        m = mul(r0,hv)
        ek = sc(-1,add(mul(r0,jv),mul(d,ev)))
        ok = sc(-1,prod(z,d,hv))
        be = add(mul(add(sc(-44,q),sc(24,y)),m),sc(24,ok),mul(sub(sc(24,q),sc(12,y)),ek))
        f = add(sc(-3360,prod(q,q,q)),sc(30,prod(n,q,q)),sc(8343,prod(n,n,q)),
                sc(-2226,prod(n,n,n)))
        dz = add(prod(q,y,be),sc(4,prod(sub(y,q),sub(y,sc(2,q)),sub(y,sc(3,q)),m)))
        rows.append((mul(f,be),dz))

    def w(i,j):
        return sub(mul(p[i][0],p[j][1]),mul(p[i][1],p[j][0]))

    (a0,d0),(a1,d1),(a2,d2) = rows
    result = sc(2238**2,mul(g,add(prod(a0,d1,d2,w(1,2)),sc(-1,prod(a1,d0,d2,w(0,2))),
                                      prod(a2,d0,d1,w(0,1)))))
    return rows,result


def incidence_path(a, raw, suff):
    mul, prod, sc, add, sub = a.mul, a.prod, a.sc, a.add, a.sub
    x, one = a.x, a.one
    R0,R1,R2 = [a.vec(p) for p in raw]
    S = [a.vec(s) for s in suff]
    guard = (pow(559,3,P)*pow(558,2,P)*557) % P
    pairs = ((sc(560,x),one),(sc(1119,x),one),
             (sub(sc(guard,mul(R1,x)),sc(556,mul(R0,x))),R0))
    defect = mul(R2,x)
    x3 = prod(x,x,x)

    def E(j):
        return sc(2*mass(j+2),x)

    functions = (lambda j: sub(E(j+1),mul(x,E(j))), E,
                 lambda j: sc(2,sub(sc(mass(j+1),x3),sc(mass(j+4),one))))

    def right_suffix(fn):
        return [add(mul(S[2],fn(j)), sc(-(j+1),mul(S[1],fn(j+1))),
                    sc((j+1)*(j+2),mul(S[0],fn(j+2)))) for j in range(3)]

    def mark(pair, v):
        xn,zn = pair
        return [sub(sc(j+1,mul(zn,v[j+1])),mul(xn,v[j])) for j in range(len(v)-1)]

    suffix_vals = list(map(right_suffix, functions))
    mat, rows = [], []
    for i in range(3):
        aa,bb = (1,0,0)[i],(2,2,1)[i]
        H,E0,J = [mark(pairs[aa],mark(pairs[bb],p))[0] for p in suffix_vals]
        n,z = pairs[i]
        q,y = mul(z,x),sub(z,n)
        tail = add(mul(R0,J),mul(defect,E0))
        main = mul(R0,H)
        o = sc(-1,prod(H,z,defect))
        c = sub(sc(24,q),sc(12,y))
        beam = sub(mul(sub(mul(sub(sc(24,y),sc(44,q)),R0),sc(24,mul(z,defect))),H),
                   mul(c,tail))
        fs = add(prod(q,q,sub(sc(30,n),sc(3360,q))),prod(n,n,sub(sc(8343,q),sc(2226,n))))
        dz = add(mul(sub(sc(4,prod(y,y,y)),sc(24,prod(q,q,q))),main),
                 sc(24,prod(q,y,o)),sc(-1,prod(q,y,c,tail)))
        first = mul(fs,beam)
        rows.append((first,dz))
        mat.append((first,sc(2238,mul(q,dz)),sc(2238,mul(y,dz))))

    determinant = a.zero
    for pi in itertools.permutations(range(3)):
        sign = (-1) ** sum(pi[i]>pi[j] for i in range(3) for j in range(i+1,3))
        determinant = add(determinant,sc(sign,prod(*(mat[i][pi[i]] for i in range(3)))))
    return rows,determinant


def main():
    need(len(sys.argv) == 3, "usage: audit-center-one-scaled-target.py ROOT ABSENT_OUTPUT")
    root = Path(sys.argv[1]).resolve(strict=True)
    raw_out = Path(sys.argv[2])
    need(raw_out.is_absolute() and raw_out.name not in ("", ".", ".."), "output must be absolute")
    out = raw_out.parent.resolve(strict=True) / raw_out.name
    need(root != out and root not in out.parents, "output is inside source checkout")
    need(not out.exists() and not out.is_symlink(), "output must be absent")
    need(len(PINS)==21,"unexpected scope of provenance pins")
    files = {}
    for name,digest in PINS.items():
        b = (root / SRC / name).read_bytes()
        need(sha(b) == digest, "source pin mismatch " + name)
        files[name] = b.decode("utf-8")
    need("def rearGuard (v : R) := v^3*(v-1)^2*(v-2)" in files["SDIRK8CleanOpeningArchiveQ0Factor.lean"],
         "guard formula changed")
    need("def mass (j : ℕ) : ℕ := 40320/j.factorial" in files["GradedIntegralWord.lean"],
         "mass formula changed")
    raw = [vector_input(files[PF+f"RawR{i}Residue.lean"],f"centerOneR{i}Residue","list",(n,))
           for i,n in enumerate((23,23,25))]
    names = ("ZProdSuffix","CrossSuffix","XProdSuffix")
    suff = [vector_input(files[PF+m+".lean"],f"centerOneSuffixS{i}ResidueBlocks","blocks",range(1,D+1))
            for i,m in enumerate(names)]
    h = vector_input(files[PF+"H1Factor.lean"],"monicComplement","list",(D+1,))

    a,b = Quotient(h,"division"),Quotient(h,"companion")
    row_a,found = wedge_path(a,raw,suff)
    row_b,check = incidence_path(b,raw,suff)
    need(row_a == row_b, "independent ordinary A/doubled-Z row mismatch")
    need(found == check, "independent signed scaled target mismatch")
    target = list(found)
    rec = {
        "status": "exact finite modular candidate only; not a native actual-minor or nonvanishing proof",
        "target": "4 times center-one actual omitted-row-three minor, at (U,V)=(559,1), candidate modulo original h1",
        "source_pins": PINS, "characteristic": P, "modulus_degree": D, "modulus_sha256": sha(json_bytes(h)),
        "max_operands": D, "max_convolution_slots": 2*D-1, "max_binary_products_per_route": MAX_BIN_MULS,
        "actual_binary_products": [a.mul_count,b.mul_count],
        "routes": ["monic long division and signed wedge expansion",
                   "companion Horner, independently marked rows, and literal doubled-column 3x3 determinant"],
        "checked_rows_sha256": sha(json_bytes(row_a)), "scaled_candidate": target,
    }
    payload = json_bytes(rec)
    out.mkdir(exist_ok=False)
    (out / "receipt.json").write_bytes(payload)
    print(json.dumps({"receipt_sha256": sha(payload), "slot_count": len(target),
                      "actual_binary_products": rec["actual_binary_products"],
                      "scaled_candidate_sha256": sha(json_bytes(target))}, sort_keys=True))


if __name__ == "__main__":
    main()
