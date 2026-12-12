#!/usr/bin/env python3
from itertools import product
for paired67, old, canceled, paired89 in product((False,True),repeat=4):
    cases=(paired67,not paired67 and old and canceled,not paired67 and old and not canceled,
           not paired67 and not old and canceled,
           not paired67 and not old and not canceled and not paired89,
           not paired67 and not old and not canceled and paired89)
    assert sum(cases)==1
print('Active genuinely affine radial quotient: six disjoint exact leaves exhaust the stated case.')
