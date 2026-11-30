#!/usr/bin/env python3
"""Check the finite disjoint endpoint join, not the underlying RK deductions."""
from itertools import product

cells = set(product((1,2), repeat=2))
assert cells == {(1,1), (1,2), (2,1), (2,2)}
paths = []
for active, on_zero_grid in product((False,True), repeat=2):
    if not active:
        paths.append((active,on_zero_grid,"clock-cut"))
    elif not on_zero_grid:
        paths += [(active,on_zero_grid,k) for k in ("constant","affine-root-at-extra","affine-other-root")]
    else:
        paths += [(active,on_zero_grid,k) for k in ("origin P=0","origin P!=0","proper first","proper later")]
assert len(paths) == len(set(paths)) == 9
print("Four original core-rank cells; nine disjoint (2,2) endpoint paths.")
print("(1,1), (1,2), (2,1) separately pinned; (2,2) split by actual activity, G, affine root, and calibrated chronology.")
