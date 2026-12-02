#!/usr/bin/env python3
"""Replay the original physical-eight scalar gate at two split primes."""
from exact_basis import eighth_check, models, products, symbolic

symbolic()
for p, want in {
    1373:(1319,1047,1047,1056,1056,927),
    491:(49,394,394,164,164,220),
}.items():
    got=products([eighth_check(m) for m in models(p)],p)
    assert got == want
    print(p,"20 fixed orientations:",got)
