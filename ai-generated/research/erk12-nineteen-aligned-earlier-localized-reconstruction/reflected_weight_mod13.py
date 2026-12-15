#!/usr/bin/env python3
"""Section 19: reflected weight X dX."""
from two_weights_mod13 import check

check(1, 0, (1, 4, 1, 5, 9, 3, 10, 10, 7, 3, 0, 3, 1),
            (11, 7, 2, 12, 8, 9, 0, 12, 10, 4, 4, 6, 1))
print("X dX mod 13: both degree 12; gcd degree 0")
