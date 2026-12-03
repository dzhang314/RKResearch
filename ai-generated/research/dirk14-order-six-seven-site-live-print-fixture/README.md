# A literal signed old order-six output with a live next scalar print

This is a **positive partial old donor** example, not an
order-fourteen method or an improved order-six stage bound.
It shows what happens if the inherited order-seven output
in the standard seven-node Cauchy seed is weakened to actual
order six while keeping its first defect shapes.

Start with physical clocks \((0,3,4,8,10,13,14)/14\) and
move **only the fourth clock** by \(1/1000\). Take the origin
mass \(1/16\), and solve the degree-zero through degree-five
moments for the other six distinct clocks. All actual signed
weights are nonzero. Reconstruct the true lower triangular
weighted rows by their forward and reflected degree-two
moment equations with the original cubic forward and
quadratic reversed defects. In these two reconstructions
the physical row and column indices are unchanged.

Exact rational replay checks the scalar clocks, both
forward and reflected moment banks, and **all 37 original
ordinary rooted conditions through order six**. The
actual order-seven corolla error is \(-41/54880000\),
so the seven-row method has exact ordinary order six.
Its actual stage deviation space through size six has
rank five. The related
[uniform scoped obstruction](../dirk14-order-six-seven-site-old-rank-five-veto/README.md)
explains why rank four was not preserved by this weakening.

As an independent literal old-stage check, append its
output row at clock one, with zero self. Original rooted
profiles show that this eighth stage is individually pure
through size seven. Its true size-eight print
\(Ac^6-c^7/7\) is nevertheless live, with the same strict
rational value as the seven-row corolla error. A live
print alone does not solve the degree-eight detector:
the extra \(F_6\) direction is still present.
No further old or new weighted stage is claimed.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
