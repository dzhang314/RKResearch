"""Reconstruct rooted spans with the two unary maps of AUGMENTED-SPANS.md."""
from fractions import Fraction
from hashlib import sha256
import json
from math import factorial, gcd, lcm
from pathlib import Path

from augmented_span import _defect, _primitive, _rational_rows


def local_axes(p, d, matrix, clock):
    """Witness axes using combinations over Z[1/p!], without saturation."""
    paid = factorial(p)

    def strip(x):
        x = abs(x)
        while x and (g := gcd(x, paid)) > 1:
            x //= g
        return x

    def local(v):
        g = gcd(*v)
        return [x//(g//strip(g)) for x in v] if g else v

    def combine(a, v, b, w):
        return local([a*x+b*y for x, y in zip(v, w, strict=True)])

    rows, axes = [[1]*len(clock)], set()
    for n in range(1, (p+1)//2 + 1):
        todo, pivots = [], []
        for v in rows:
            todo.append(local([x*y for x, y in zip(v, clock, strict=True)]))
            y = [n*sum(x*v[j] for j, x in row) for row in matrix]
            todo.append(local(y + [d*v[-1]]))
        todo = [v for v in todo if any(v)]
        while todo:
            pivot = next(((i, j) for i, v in enumerate(todo)
                          for j, x in enumerate(v) if strip(x) == 1), None)
            if pivot is not None:
                i, j = pivot
                y = todo.pop(i)
            else:
                j = next(i for i, x in enumerate(todo[0]) if x)
                y = todo[0]
                for v in todo[1:]:
                    while v[j]:
                        y, v = v, combine(1, y, -(y[j]//v[j]), v)
                    if strip(y[j]) == 1:
                        break
            if strip(y[j]) != 1:
                # Use only exact integer multipliers for nonunit pivots.
                todo.extend(combine(1, v, -(v[j]//y[j]), y)
                            for v in pivots if v[j] and v[j] % y[j] == 0)
                break
            pivots = [combine(y[j], v, -v[j], y) for v in pivots] + [y]
            todo = [w for v in todo if any(w := combine(y[j], v, -v[j], y))]
        rows = pivots + todo
        axes.update(i for v in rows if sum(map(bool, v)) == 1
                    for i, x in enumerate(v) if strip(x) == strip(clock[i]) == 1)
        yield n+1, axes.copy()


def check(p, s, digest):
    stem = f"{p}-factorial-{s}"
    raw = (Path(__file__).parent / f"order-{stem}" / f"tableau-{stem}.json").read_bytes()
    if sha256(raw).hexdigest() != digest:
        raise ValueError(f"changed order-{p} input")
    data = json.loads(raw)
    a = [list(map(Fraction, row)) for row in data["A"]]
    w = list(map(Fraction, data["b"]))
    d = lcm(*(x.denominator for row in [*a, w] for x in row))
    if (len(w) != s or list(map(len, a)) != list(range(s)) or
            d != int(data["coefficient_common_denominator"]) or factorial(p)**5 % d):
        raise ValueError(f"unexpected order-{p} shape or denominator")
    matrix = [[(j, int(d*x)) for j, x in enumerate(row) if x] for row in a]
    weights = [int(d*x) for x in w]
    clock = [sum(x for _, x in row) for row in matrix] + [d]

    def images(n, rows):
        for v in rows:
            yield _primitive([x*y for x, y in zip(v, clock, strict=True)])
            if n != 1:  # Extension of the leaf equals attachment of a leaf.
                y = [n*sum(x*v[j] for j, x in row) for row in matrix]
                yield _primitive(y + [d*v[-1]])

    axes = dict(local_axes(p, d, matrix, clock))
    rows, ranks, exceptional = [[1]*(s+1)], [0], set()
    for n in range(1, p+1):
        if n > 1:
            rows = _rational_rows(images(n-1, rows))
        if not rows or any(_defect(n, weights, d, v) for v in rows):
            raise ValueError(f"balance at grade {n}")
        ranks.append(len(rows))
        if 2 <= n <= (p+1)//2:
            stages = {i for i in range(s)
                      if any(d**(n-1)*v[i] != v[-1]*clock[i]**(n-1) for v in rows)}
            if stages - exceptional:
                print(f"grade {n}: new exceptional coordinates {sorted(stages - exceptional)}")
            # Earlier axes persist because the corresponding clocks are units.
            if not stages <= axes[min(2*n-1, max(axes))]:
                raise ValueError(f"missing localized axis for grade {n}")
            exceptional.update(stages)
    print(f"order {p}: ranks {ranks[1:]}")
    for top in (p-1, p):
        full = sum(ranks[j]*ranks[n-j] for n in range(2, top+1) for j in range(1, n))
        print(f"through {top}: {full} grafts, {2*sum(ranks[1:top])-1} unary candidates")


if __name__ == "__main__":
    check(18, 57, "2e6443820eea633d500b86f75d22935551d32f518289ed3f9a9cb244f07cd61d")
    check(20, 70, "172b4074ca84dc5546907eacc434780a980662b1bfaa51c99e6b43ecab2e5e44")
