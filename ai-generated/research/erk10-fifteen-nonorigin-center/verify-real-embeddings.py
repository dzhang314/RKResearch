#!/usr/bin/env python3
"""Exact rational interval replay of the three ERK10 coefficient fields."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt
from pathlib import Path
import json
import sys

DEN = 10**11
FIELDS = (
    ("original Q3", "erk10-fifteen-q3/literal-q3.json",
     (22742621372, 53498211304, 83513172986), (4, 4, 4), Q(-1, 3)),
    ("Q2", "erk10-fifteen-q2/literal-q2.json",
     (25294755407, 57517952908, 85878720935), (4, 4, 4), Q(3)),
    ("non-origin center", "erk10-fifteen-nonorigin-center/literal-tau.json",
     (-14298822073, 6098473268, 38583683578), (4, 4, 0), Q(1, 2)),
)

def point(x):
    a = Q(x)
    return a, a

def add(a, b):
    return a[0] + b[0], a[1] + b[1]

def neg(a):
    return -a[1], -a[0]

def mul(a, b):
    vals = [x*y for x, y in product(a, b)]
    return min(vals), max(vals)

def eval_tower(coeffs, args):
    if not args:
        return point(coeffs)
    value = point(0)
    for c in reversed(coeffs):
        value = add(mul(value, args[-1]), eval_tower(c, args[:-1]))
    return value

def sqrt_floor(x, scale=DEN):
    # floor(sqrt(x) * scale), with no binary floating-point operations
    y = x * scale**2
    return isqrt(y.numerator // y.denominator)

def discriminant(b, c):
    return add(mul(b, b), mul(point(-4), c))

def roots(b, c):
    disc = discriminant(b, c)
    if disc[1] < 0:
        return []
    assert disc[0] > 0
    s = Q(sqrt_floor(disc[0]), DEN), Q(sqrt_floor(disc[1])+1, DEN)
    return [mul(point(Q(1, 2)), add(neg(b), t)) for t in (neg(s), s)]

def check_field(root, entry):
    label, filename, ns, counts, clock11 = entry
    obj = json.loads((root / filename).read_text())
    r = obj["relations"]
    assert len(r["R"]) == 4 and r["R"][-1] == "1"
    boxes = [(Q(n, DEN), Q(n+1, DEN)) for n in ns]
    assert all(a[1] < b[0] for a, b in zip(boxes, boxes[1:]))
    found, in_step = [], []
    for i, x in enumerate(boxes):
        ends = [eval_tower(r["R"], (point(t),))[0] for t in x]
        assert ends[0] * ends[1] < 0
        d0, d1, d2 = [eval_tower(z, (x,)) for z in r["g"]]
        assert d2 == point(1)
        assert all(all(Q(u) == 0 for u in q[1]) for q in r["a"])
        q0, q1, q2 = [eval_tower(z[0], (x,)) for z in r["a"]]
        assert q2 == point(1)
        d_choices, a_choices = roots(d1, d0), roots(q1, q0)
        ds, hs = discriminant(d1, d0), discriminant(q1, q0)
        expected_signs = ((1, 1), (1, 1), (-1, 1)) if label == "non-origin center" else ((1, 1),)*3
        assert all(z[0] > 0 if sig > 0 else z[1] < 0 for z, sig in zip((ds, hs), expected_signs[i]))
        print(label, "root interval numerator", ns[i],
              "discriminant signs", expected_signs[i])
        found.append(len(d_choices) * len(a_choices))
        in_box = 0
        for d, a in product(d_choices, a_choices):
            clocks = [eval_tower(t, (x, d, a)) for t in obj["clocks"]]
            assert len(clocks) == 15 and clocks[10] == point(clock11)
            if label == "non-origin center":
                opening = (0, Q(1,8), Q(253,700), Q(253,388), Q(3,4))
                assert clocks[:5] == [point(v) for v in opening]
            if all(0 <= t[0] <= t[1] <= 1 for t in clocks):
                in_box += 1
            else:
                assert any(t[1] < 0 or t[0] > 1 for t in clocks)
        in_step.append(in_box)
    assert tuple(found) == counts
    assert in_step == ([0,4,0] if label == "non-origin center" else [0,0,0])
    print(label, "real embeddings", sum(found), "in-step", sum(in_step), "physical clock 11", clock11)
    return sum(found), sum(in_step)

if __name__ == "__main__":
    r = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parent.parent
    totals = [check_field(r, entry) for entry in FIELDS]
    print("total distinct real tableaux", sum(x for x, _ in totals),
          "all 15 abscissae in [0,1]", sum(y for _, y in totals))
