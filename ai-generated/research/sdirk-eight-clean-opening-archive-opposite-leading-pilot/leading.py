"""Degree-tag pilot for the opposite-leading finite residue test (no dense V polynomial)."""
import argparse
import ast
from functools import lru_cache
from hashlib import sha256
import json
from math import factorial
from pathlib import Path
import subprocess

PIN = "e1ef9ab9dd0580d9bd23e0c9175562c6a0e65f36"
ROOT = "ai-generated/research/"
SECTION = ROOT + "sdirk-eight-clean-opening-g1-exact-section/"
CUTS = ROOT + "sdirk-eight-depth-nine-source-projective-regular-residue-cuts/"
P, U = 1031, 559


def trim(a):
    a = [v % P for v in a]
    while a and a[-1] == 0:
        a.pop()
    return tuple(a)


def plus(a, b):
    return trim((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
                for i in range(max(len(a), len(b))))


def neg(a):
    return tuple((-v) % P for v in a)


def mul(a, b):
    if not a or not b:
        return ()
    c = [0] * (len(a) + len(b) - 1)
    for i, v in enumerate(a):
        if v:
            for j, w in enumerate(b):
                c[i+j] += v*w
    return trim(c)


def divide(a, b):
    assert b
    a = list(a)
    q = [0] * max(0, len(a)-len(b)+1)
    inv = pow(b[-1], -1, P)
    while len(a) >= len(b):
        c = a[-1]*inv % P
        k = len(a)-len(b)
        q[k] = c
        for i, v in enumerate(b):
            a[k+i] = (a[k+i]-c*v) % P
        while a and not a[-1]:
            a.pop()
    return trim(q), tuple(a)


def rem(a, b):
    return divide(a, b)[1]


def monic(a):
    return tuple(x*pow(a[-1], -1, P) % P for x in a) if a else ()


def gcd(a, b):
    while b:
        a, b = b, rem(a, b)
    return monic(a)


def xgcd(a, b):
    x, y, s, t = (1,), (), (), (1,)
    while b:
        q, r = divide(a, b)
        a, b, x, y, s, t = b, r, s, t, plus(x, neg(mul(q, s))), plus(y, neg(mul(q, t)))
    u = (pow(a[-1], -1, P),)
    return mul(u, a), mul(u, x), mul(u, y)


def tags(source, modulus, g):
    """Tag d stores coeff at d of a polynomial of degree <=d.
    Coefficients themselves lie in the quotient by modulus.
    No exact degree after leading cancellation is guessed."""
    nodes = [n for n in ast.parse(source).body if isinstance(n, ast.FunctionDef) and n.name in
             {"det", "flow", "signed", "balanced", "cells", "shifted", "four_minors", "native_incidences"}]
    assert len(nodes) == 8
    def ringmul(a, b):
        c = mul(a, b)
        return rem(c, modulus) if modulus else c

    class T:
        def __init__(self, a=0):
            if isinstance(a, T):
                self.d, self.c = a.d, a.c
            else:
                self.d, self.c = 0, trim([a])

        @staticmethod
        def term(d, c):
            t = T()
            t.d, t.c = d, c
            return t

        def __add__(self, o):
            o = T(o)
            d = max(self.d, o.d)
            return T.term(d, plus(self.c if self.d == d else (), o.c if o.d == d else ()))

        __radd__ = __add__

        def __neg__(self):
            return T.term(self.d, neg(self.c))

        def __sub__(self, o):
            return self + -T(o)

        def __rsub__(self, o):
            return T(o) + -self

        def __mul__(self, o):
            o = T(o)
            return T.term(self.d+o.d, ringmul(self.c, o.c))

        __rmul__ = __mul__

        def __pow__(self, n):
            assert n >= 0
            r = T(1)
            for _ in range(n):
                r = r*self
            return r

    v, gg = T.term(1, (1,)), T.term(0, g)
    beta = 1+2*v-v*v
    env = {
        "__builtins__": {"range": range, "len": len, "zip": zip, "map": map, "sum": sum,
                        "enumerate": enumerate, "tuple": tuple, "reversed": reversed,
                        "list": list, "int": int, "pow": pow},
        "U": U, "G": gg, "V": v, "F": T, "BETA": beta, "FEED": 4*v-beta*(2-v),
        "factorial": factorial, "lru_cache": lru_cache,
    }
    exec(compile(ast.Module(body=nodes, type_ignores=[]), "pinned section functions", "exec"), env)
    q = env["four_minors"]()
    inc, _, rows = env["native_incidences"](q)
    assert [x.d for x in q] == [18]*4
    assert [max(x.d for x in row) for row in rows] == [92, 92, 164, 227]
    assert [x.d for x in inc] == [483, 483, 411, 348]
    return q, inc


def check(repo):
    def blob(commit, path, pin):
        b = subprocess.check_output(["git", "-C", str(repo), "show", f"{commit}:{path}"])
        assert sha256(b).hexdigest() == pin, path
        return b
    data = blob(PIN, SECTION+"section.json", "2c251248ea34be91b9c6a19a13a2aa2f6ed568e96808b83922b3cedb47d2e641")
    receipt = json.loads(data)
    source = blob(PIN, SECTION+"section.py", "612fc529b91fffc0d7e47ec8699ddb0da8c3ea7e0e376e83f540ff688081e2b4")
    assert (receipt["prime"], receipt["u"], receipt["g"]) == (P, U, 1)
    assert (U*U-2*U-1) % P == 0
    L = ()
    for i in range(19):
        path = f"ai-generated/lean/RKCert/ReviewedNative/SDIRK8ValuationClockP{i:02d}.lean"
        b = blob(receipt["public_source_commit"], path, receipt["sources_sha256"][path])
        q = ast.literal_eval(b.decode().split(":=", 1)[1].rsplit("end ", 1)[0].strip())
        assert all(i+j <= 18 or not trim(a) for j, a in enumerate(q))
        if 18-i < len(q):
            L = plus(L, trim(pow(U, i, P)*x for x in q[18-i]))
    assert len(L) == 43 and L[0] == 48 and L[-1] == 79 and sum(L) % P == 405
    legacy = json.loads(blob(PIN, CUTS+"places.json",
        "9d7bf5818a6ffccc3b04d1e1d8154d363b234238184a711b9c00f1fab97c68de"))[1]
    assert legacy["p"] == P and legacy["u"] == U
    assert trim(receipt["legacy_curve_scale_times_tensor"]*x for x in L) == tuple(legacy["lc"])

    q, inc = tags(source, (), (1,))
    D = U**3*(U-1)**2*(U-2) % P
    for i, x in enumerate(q):
        a = receipt["cofactors_V_coefficients"][i]
        assert x.c == trim([(a[12] if len(a) > 12 else 0)*D])
    lead = receipt["doubled_incidence_V_coefficients"][-1]
    assert lead == 585 and D == 176 and inc[3].c == trim([lead*pow(D, 16, P)]) == (409,)

    q, inc = tags(source, L, (0, 1))
    assert all(gcd(L, x.c) == (1,) for x in inc)
    H = inc[3].c
    g, a, b = xgcd(L, H)
    assert g == plus(mul(a, L), mul(b, H)) == (1,)
    assert rem(mul(b, H), L) == (1,)
    return {"prime": P, "u": U, "S_V18": L, "raw_I3_V348_mod_S_V18": H,
            "bezout_S": a, "bezout_raw_I3_remainder": b, "control_g1_raw_I3_V348": 409,
            "raw_cofactor_degree_caps": [18]*4, "ordinary_row_degree_caps": [92, 92, 164],
            "pilot_all_four_gcd_degrees": [0, 0, 0, 0]}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", required=True, type=Path)
    a = p.parse_args()
    print(json.dumps(check(a.repo), sort_keys=True, separators=(",", ":")))
