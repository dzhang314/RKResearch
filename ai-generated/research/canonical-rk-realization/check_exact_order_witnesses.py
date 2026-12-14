"""Exact recursive checks of two ERK witness-ideal fixtures. No external data."""
from fractions import Fraction as Q
from itertools import combinations
from math import factorial, gcd, lcm, prod

leaf = ()
twig = (leaf,)
bush, chain = (leaf, leaf), (twig,)
trees = {
    1: {"L": leaf},
    2: {"U": twig},
    3: {"B": bush, "T": chain},
    4: {"B": (leaf, leaf, leaf), "M": (leaf, twig), "P": (bush,), "T": (chain,)},
}


def column(tree, A):
    """Return the order, tree factorial, and stage elementary weights."""
    kids = [column(child, A) for child in tree]
    n = 1 + sum(k for k, _, _ in kids)
    gamma = n * prod(g for _, g, _ in kids)
    v = [prod(sum(a * w[j] for j, a in enumerate(row)) for _, _, w in kids)
         for row in A]
    return n, gamma, v


def strip_units(x, m):
    while x and (d := gcd(x, m)) > 1:
        x //= d
    return abs(x)


def check(p, rows, weights, expected, primes, tests_expected):
    A = [list(map(Q, row.split())) for row in rows]
    b = list(map(Q, weights.split()))
    assert [len(row) for row in A] == list(range(len(b)))
    D = lcm(*(x.denominator for row in A + [b] for x in row))
    assert strip_units(D, factorial(p)) == 1
    defects = {}
    for grade in range(1, p + 2):
        for label, tree in trees[grade].items():
            n, gamma, v = column(tree, A)
            assert n == grade
            r = gamma * sum(x * y for x, y in zip(b, v)) - 1
            if n <= p:
                assert r == 0
            else:
                defects[label] = r
    assert defects == expected
    print(f"order {p}: " + ", ".join(f"{j}={v}" for j, v in defects.items()))
    cleared = [v * D**(p + 1) for v in defects.values()]
    assert all(x.denominator == 1 for x in cleared)
    assert strip_units(gcd(*(x.numerator for x in cleared)), factorial(p)) == 1
    for q in primes:
        assert q > p and all(v.denominator % q for v in defects.values())
    width = sum(bool(x) for x in defects.values()) - 1
    tests = {}
    for keys in combinations(defects, width):
        tests["".join(keys)] = tuple(q for q in primes
                                    if all(defects[k].numerator % q == 0 for k in keys))
    assert tests == tests_expected and all(tests.values())
    for keys, moduli in tests.items():
        verb = "vanishes" if len(keys) == 1 else "vanish together"
        print(f"  {keys} {verb} modulo " + ", ".join(map(str, moduli)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks execute.")
    check(2, ["", "1", "0 2"], "1 -1/2 1/2",
          {"B": Q(7, 2), "T": Q(5)}, (5, 7),
          {"B": (7,), "T": (5,)})
    check(3, ["", "1", "-37/18 1/18", "-302/243 545/243 1"],
          "25/12 -14/9 -5/18 3/4",
          {"B": Q(77, 3), "M": Q(175, 81), "P": Q(55), "T": Q(0)}, (5, 7, 11),
          {"BM": (7,), "BP": (11,), "BT": (7, 11),
           "MP": (5,), "MT": (5, 7), "PT": (5, 11)})
