"""Exact split-fibre proof of irreducibility of the raw-origin quiet norm."""
from itertools import combinations, islice
from math import isqrt
from pathlib import Path
from runpy import run_path

from sympy import Poly, Symbol

if not __debug__:
    raise RuntimeError("Assertions are the certificate.")

pencils = run_path(str(Path(__file__).with_name("clean_pencils.py")))
split_fibres = pencils["split_fibres"]
interpolate = pencils["interpolate"]
evaluate = pencils["evaluate"]
hull = pencils["hull"]
F, D = pencils["F"], pencils["D"]

def product(roots, prime):
    ans = 1
    for t in roots:
        for a, b, c in combinations((r for r in roots if r != t), 3):
            ans = ans*(12*t**3-15*t*t*(a+b+c)+20*t*(a*b+a*c+b*c)-30*a*b*c) % prime
    return ans

def check(prime, degrees):
    assert prime > 132 and all(prime % j for j in range(2, isqrt(prime)+1))
    xs, fibres = zip(*islice(split_fibres(prime), 70))
    assert len(xs) == 70 and len(set(xs)) == len(xs)
    assert all(len(set(row)) == 6 and
               hull(row, prime) == [(f+x*d)*pow(132, -1, prime) % prime
                                    for f, d in zip(F, (*D, 0))]
               for x, row in zip(xs, fibres))
    values = [product([(1-u) % prime for u in row], prime) for row in fibres]
    coef = interpolate(list(xs[:61]), values[:61], prime)
    assert len(coef) == 61 and coef[-1] != 0
    assert all(evaluate(coef, x, prime) == y for x, y in zip(xs, values))
    norm = Poly.from_list(coef[::-1], Symbol("v"), modulus=prime)
    factors = norm.factor_list()[1]
    assert all(m == 1 for f, m in factors)
    assert sorted(f.degree() for f, m in factors) == degrees
    print(prime, sorted(f.degree() for f, m in factors))

def proper_subset_degrees(degrees):
    return {sum(s) for n in range(1, len(degrees)) for s in combinations(degrees, n)}

check(900001, [1, 2, 57])
check(50021, [15, 45])
assert not (proper_subset_degrees([1, 2, 57]) & proper_subset_degrees([15, 45]))
