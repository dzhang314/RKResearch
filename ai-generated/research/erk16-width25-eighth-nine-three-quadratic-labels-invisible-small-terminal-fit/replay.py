#!/usr/bin/env python3
"""Exact forward stopped primitives on quartic/quintic Lobatto factors."""
from itertools import combinations
from flint import fmpq_poly, fq_default_ctx, fq_default_poly_ctx

prime = 103
field = fq_default_ctx(prime, 4, "w")
polys = fq_default_poly_ctx(field)
X = polys.gen()
def fixed_grid(x):
    p = (x*(x-1))**8
    for _ in range(9):
        p = p.derivative()
    return p / p[7]
q = fixed_grid(fmpq_poly([0,1]))
assert all(int(c.denominator) % prime for c in q)
g = fixed_grid(X)
assert g == polys([field(int(c.numerator) % prime)/field(int(c.denominator) % prime) for c in q])
grid = [z for z, multiplicity in g.roots() if multiplicity == 1]
zero = field(0)
assert len(grid) == len(set(grid)) == 7 and zero not in grid and field(1) not in grid
counts = {}
for degree in (4, 5):
    for at_zero in (0, 1):
        count = 0
        for factors in combinations(grid, degree-at_zero):
            factor = X**at_zero
            for a in factors:
                factor *= X-a
            for b in grid:
                if b in factors:
                    continue
                stopped = sum((factor[j]*b**(j+2)/field(j+2) for j in range(degree+1)), zero)
                assert stopped != zero, (degree, at_zero, factors, b)
                count += 1
        counts[(degree,at_zero)] = count
assert counts == {(4,0):105, (4,1):140, (5,0):42, (5,1):105}
print("Prime 103: 7 simple interior Lobatto roots, neither endpoint.")
for (degree, at_zero), count in counts.items():
    print(f"Degree {degree}, zero included={bool(at_zero)}: {count}/{count} exact nonzero forward stops.")
