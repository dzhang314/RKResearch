"""Independent exact replay of the signed normalization degree threshold.

Use split test data; this is not an actual ERK chart or a proof of the
written tableau deductions. The generic identity is proved in README.
"""
from fractions import Fraction as Q
from math import prod


for n, d in ((10, 5), (9, 4), (12, 5), (11, 4), (10, 3)):
    prior = list(range(13, 13 + n))
    model = list(range(1, 1 + d))
    lead, kappa = 132, 7

    def hull(nodes, x):
        return prod(x - r for r in nodes)

    def deriv(nodes, x):
        return prod(x - r for r in nodes if r != x)

    actual = [Q(kappa, lead * hull(model, x) * deriv(prior, x))
              for x in prior]
    virtual = [Q(-kappa, lead * hull(prior, x) * deriv(model, x))
               for x in model]

    def gap(j):
        return (sum(v * x**j for v, x in zip(actual, prior))
                - sum(v * x**j for v, x in zip(virtual, model)))

    threshold = n + d - 2
    assert all(gap(k) == 0 for k in range(threshold + 1))
    assert gap(threshold + 1) == Q(kappa, lead)
    print(f"hull {n}, divisor {d}: exact through {threshold}, "
          f"first correction {kappa}/{lead}")

