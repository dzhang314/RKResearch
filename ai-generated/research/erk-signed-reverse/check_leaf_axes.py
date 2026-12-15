"""Reconstruct rooted spans with the two unary maps of AUGMENTED-SPANS.md."""
from fractions import Fraction
from hashlib import sha256
import json
from math import factorial, gcd, lcm, prod
from pathlib import Path

from augmented_span import _defect, _integer_rows, _primitive, _rational_rows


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


def minor(columns):
    """Absolute determinant; clear row denominators, reuse integer elimination."""
    n = len(columns)
    ds = [lcm(*(x.denominator for x in v)) for v in columns]
    rows = [[int(d*x) for x in v] for d, v in zip(ds, columns, strict=True)]
    basis = _integer_rows(rows, n)
    if len(basis) != n:
        return 0
    return Fraction(abs(prod(v[i] for i, v in enumerate(basis))), prod(ds))


def structured_grades(a, p):
    """Replay the clock interpolation certificate, not the earliest-grade search."""
    c = list(map(sum, a))

    def col(j):
        return [row[j] if j < i else 0 for i, row in enumerate(a)]

    def apply(v):
        return [sum(x*v[j] for j, x in enumerate(row)) for row in a]

    # Grades 3 and 7. Even the embedded output is defined over Z[1/30].
    f = col(1)
    af = apply(f)
    if (any(960 % x.denominator for row in a[:8] for x in row) or
            [120*x for x in a[7]] != [11, 0, 81, 81, 10, -64, 1] or
            [6*x for x in c[1:7]] != [2, 4, 2, 6, 3, 6] or
            any(9*(2*y-x*x) != -(i == 1)
                for i, (x, y) in enumerate(zip(c, apply(c), strict=True))) or
            [24*x for x in f[2:7]] != [16, 8, -216, 27, 1944] or
            any(f[7:]) or any(af[7:]) or af[6]/f[6]-af[4]/f[4] != Fraction(-5, 81)):
        raise ValueError("first defect, embedded output or clock separation")

    # Grade 10. Clock powers of the known columns cannot split 7 and 15 mod 31.
    if (c[7] != 1 or c[15] != 1 or
            any((21*a[15][j]-29*a[7][j]).numerator % 31 for j in range(2, 7))):
        raise ValueError("characteristic-31 obstruction")

    def cq(v, k):
        return [x**k*y for x, y in zip(c, v, strict=True)]

    def q(n):
        ac = apply([x**(n-2) for x in c])
        return [(n-1)*y-x**(n-1) for x, y in zip(c, ac, strict=True)]

    sources = [cq(col(i), j) for j in range(3) for i in (5, 6)]
    sources.extend((cq(q(7), 3), cq(apply(q(7)), 2), cq(apply(q(6)), 3),
                    cq(q(8), 2), cq(apply(apply(q(6))), 2)))
    if any(v[0] or v[16] or any(v[18:]) for v in sources):
        raise ValueError("grade-10 support")
    block = [v[7:16]+[v[17]] for v in sources]
    if gcd(*(minor(block[:9]+[v]).numerator for v in block[9:])) != 125:
        raise ValueError("grade-10 minors")

    # Grade 14. All entries and clock differences in the four receivers are units.
    g = col(17)
    if ([15*x for x in c[18:22]] != [5, 10, 12, -5] or any(g[22:]) or
            g[18:22] != list(map(Fraction, ("-64/729", "64/729", "-768/78125", "14080/729")))):
        raise ValueError("stage 17 recipients")

    grades = {1: 3, **dict.fromkeys(range(2, 7), 7), **dict.fromkeys(range(7, 16), 10),
              17: 10, **dict.fromkeys(range(18, 22), 14)}
    if p == 20:
        # Grade 16. The three contrasts have no support outside 22:27.
        ratios = (Fraction(4692, 7), 476, Fraction(390625, 1701))
        h = [[row[j]-r*row[21] for row in a[22:]] for j, r in enumerate(ratios, 18)]
        block = [v[:5] for v in h]+[[c[22+i]*v[i] for i in range(5)] for v in h[:2]]
        if (any(any(row[18:]) for row in a[19:22]) or any(any(v[5:]) for v in h) or
                minor(block) != Fraction(3**6*5**8*7**4*11, 2**25)):
            raise ValueError("grade-16 contrasts")
        grades.update(dict.fromkeys(range(22, 27), 16))
    if any(not c[i] or factorial(p) % c[i].numerator for i in grades):
        raise ValueError("nonunit clock in structural certificate")
    return grades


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

    grades = structured_grades(a, p)
    axes = dict(local_axes(p, d, matrix, clock))
    rows, ranks, exceptional = [[1]*(s+1)], [0], set()
    for n in range(1, p+1):
        if n > 1:
            rows = _rational_rows(images(n-1, rows))
        if not rows or any(_defect(n, weights, d, v) for v in rows):
            raise ValueError(f"balance at grade {n}")
        if n == 6 and any(z[0] or 81*(z[2]+z[3])+10*z[4]-64*z[5]+z[6] != 20*z[-1]
                          for z in rows):
            raise ValueError("grade-six obstruction")
        if n == 9 and any(-176975*z[7]+162000*z[8]+139264*(z[9]+z[10])-8*z[11]
                          -137781*(z[12]+z[13])-8*z[14]+189000*z[15] != 21000*z[-1]
                          for z in rows):
            raise ValueError("grade-nine obstruction")
        ranks.append(len(rows))
        if 2 <= n <= (p+1)//2:
            stages = {i for i in range(s)
                      if any(d**(n-1)*v[i] != v[-1]*clock[i]**(n-1) for v in rows)}
            if stages - exceptional:
                print(f"grade {n}: new exceptional coordinates {sorted(stages - exceptional)}")
            # Earlier axes persist because the corresponding clocks are units.
            if not stages <= axes[min(2*n-1, max(axes))]:
                raise ValueError(f"missing localized axis for grade {n}")
            if any(grades.get(i, p+1) > 2*n-1 for i in stages):
                raise ValueError(f"missed structural deadline at grade {n}")
            exceptional.update(stages)
    print(f"order {p}: ranks {ranks[1:]}")
    for top in (p-1, p):
        full = sum(ranks[j]*ranks[n-j] for n in range(2, top+1) for j in range(1, n))
        print(f"through {top}: {full} grafts, {2*sum(ranks[1:top])-1} unary candidates")


if __name__ == "__main__":
    check(18, 57, "2e6443820eea633d500b86f75d22935551d32f518289ed3f9a9cb244f07cd61d")
    check(20, 70, "172b4074ca84dc5546907eacc434780a980662b1bfaa51c99e6b43ecab2e5e44")
