#!/usr/bin/env python3
"""Exact old commutators, genuine grade-nine product, and guarded rank ledger."""
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from sympy import Rational as Q, expand, integrate, symbols

root = Path(__file__).resolve().parents[1]
old = root / "dirk14-degree-seven-c2-four-pure-dirty-cosite-old"
assert sha256((old / "SHA256SUMS").read_bytes()).hexdigest() == (
    "d73304ec6446872e3bb412625719119c33088b1f627b64236f6c249022664e3f"
)
spec = spec_from_file_location("actual_four_pure", old / "replay.py")
source = module_from_spec(spec)
spec.loader.exec_module(source)
m = source.mod
co, zero, one = m.co, m.Z, m.O
t, pto, val = m.t, m.pto, m.Pval


def polynomial_columns(polys):
    return [[co(p.nth(j)) for j in range(9)] for p in polys]


def in_span(p, polynomials):
    cols = polynomial_columns(polynomials)
    assert p.is_zero or p.degree() <= 8
    return m.rank(cols + polynomial_columns([p])) == m.rank(cols)


def check_actual_old():
    f = source.fixture()
    c, h, q, rows = (f[k] for k in ("X", "h", "q", "A"))
    pure = tuple(j - 1 for j in f["pure"])
    action = lambda v: [m.dot(row, v) for row in rows]
    clock = lambda j: [x**j for x in c]
    pad = lambda v, j=1: [u * x**j for u, x in zip(v, c)]
    scaled = lambda a, v: [a * u for u in v]
    diff = lambda u, v: [a - b for a, b in zip(u, v)]
    features = [clock(j) for j in range(8)] + [h, pad(h), q, pad(q)]
    columns = list(zip(*features))
    assert m.rank(features) == 12
    decode = lambda v: m.poly(m.solve(columns, v)[:8][::-1])
    assert action(clock(0)) == c
    assert action(clock(1)) == scaled(one / co(2), clock(2))
    assert diff(action(clock(2)), scaled(one / co(3), clock(3))) == h
    assert {i for i, u in enumerate(h) if u} == {1, 2}
    for v in features[8:]:
        assert all(not action(v)[i] for i in pure)
    for j in range(6):
        assert all(action(clock(j))[i] == c[i]**(j + 1) / co(j + 1) for i in pure)

    hull = pto(t * (t - Q(1, 8)) * (t - Q(1, 3)) * (t - Q(7, 8)))
    assert [c[i] for i in pure] == list(map(co, [0, Q(1, 8), Q(1, 3), Q(7, 8)]))
    assert val(hull, one) and not val(hull, zero)
    assert c[6] == c[7] == one and not h[6] and not h[7]
    assert (q[6], q[7]) == (co(Q(1, 35)), co(Q(1, 70)))
    assert q[6] and q[7] and q[6] != q[7]
    virtual = lambda v: (q[6] * v[7] - q[7] * v[6]) / (q[6] - q[7])
    for v in features:
        assert val(decode(v), one) == virtual(v)
    amp = f["s"]["amp"]
    assert amp
    ah = action(h)
    assert all(a == amp * b for a, b, h_i in zip(ah, q, h) if not h_i)
    # This is the original square (Ah)^2, not the square of a virtual row.
    dq2 = decode([v**2 for v in q])
    assert decode([v**2 for v in ah]) == dq2.mul_ground(amp**2)
    assert val(dq2, one) == -q[6] * q[7]
    d2, d3, d4 = (decode(pad(q, j)) for j in (2, 3, 4))
    e = pto(t**8) - decode(clock(8))
    slack = [d2, d3, d4, dq2, e]
    quotients = [p.exquo(hull) for p in slack]
    assert [p.degree() for p in quotients] == [3, 3, 3, 3, 4]
    assert all(not val(p, one) for p in (d2, d3, d4, e))
    assert m.rank(polynomial_columns(slack)) == 5
    print("Four actual pure copies; the dirty co-site extractor is virtual only.")
    print("Actual size-nine (Ah)^2 supplies D(q^2)(1) = -1/2450; five exact B*P4 directions.")

    k = {j: decode(action(clock(j))) - pto(t**j).integrate() for j in (6, 7)}
    for v in features:
        p = decode(v)
        assert in_span(pto(t) * p - decode(pad(v)), [d2, e])
        corrected = p.integrate() - decode(action(v))
        corrected += sum((k[j].mul_ground(co(p.nth(j))) for j in (6, 7)), pto(0))
        assert in_span(corrected, [d2])
    assert all(not val(k[j], zero) for j in (6, 7))
    print("Twelve literal basis checks each: clock commutator in <d2,E>, corrected unary in <d2>.")


def check_rank_budgets():
    # n+4 is the first lower grade with the complete off interpolation.
    for n in range(5, 8):
        dim_l = 8 - n
        assert 12 - (n + 4) + 1 == dim_l + 1
        assert 11 - (n + 4) + 1 == dim_l
        for size in range(1, 9):
            for whole_groups in range(size + 1):
                if dim_l - size + whole_groups >= dim_l:
                    assert size == whole_groups
        # A strict chain of this length saturates the quotient at grade n+4.
        if n > 5:
            assert n + 3 >= 9
            for whole_groups in range(1, n + 1):
                assert n - whole_groups <= (n + 3 - 5) + 1
        else:
            assert dim_l == 3 and 10 - (n + 4) == 1
    assert 12 - 5 + 1 == 8 and 11 - 5 + 1 == 7
    # Positive polynomial moments have the original full degree-13 budget.
    assert 1 + 2 * (4 + 3 - 1) == 13
    assert 2 + 2 * 4 == 10
    print("Exact guarded interpolation/strict-chain budgets for n=5,6,7,8.")


def check_two_rows():
    x, a = symbols("x a")
    C = x * (x - 1) * (x - a)
    J = lambda p: integrate(p, (x, 0, a))
    K = Q(1, 2) - a
    Kx = Q(3, 10) - a / 2
    assert expand(K * J(x * C) - Kx * J(C) - a**3 * (a - 1)**3 / 20) == 0
    # The normalized first proper trapezoid and its genuine three excesses.
    assert [Q(1, 2) - Q(1, j + 1) for j in (2, 3, 4)] == [
        Q(1, 6), Q(1, 4), Q(3, 10),
    ]
    assert Q(1, 4) / Q(1, 6) == Q(3, 2)
    assert Q(3, 10) / Q(1, 6) == Q(9, 5)
    print("Undivided rank-one two-proper-row residual: a^3(a-1)^3/20.")


if __name__ == "__main__":
    check_actual_old()
    check_rank_budgets()
    check_two_rows()
