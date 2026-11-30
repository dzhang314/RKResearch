#!/usr/bin/env python3
"""Independent exact reconstruction of the degree-six marker moments."""
from fractions import Fraction
from pathlib import Path
import re

source = Path(__file__).with_name('ERK12WidthEighteenTerminalArithmetic.lean').read_text()
match = re.search(r'def unitSixCoeff\s.*?\n\n', source, re.S)
assert match is not None
coeff = [int(x) for x in re.findall(r'=> (-?\d+)', match.group(0))]
assert coeff == [0, -1, 20, -120, 300, -330, 132]
assert sum(coeff) == 1
for k in range(6):
    denominators = [k+j+1 for j in range(7)]
    assert all(27720 % d == 0 for d in denominators)
    assert sum(Fraction(a, d) for a, d in zip(coeff, denominators)) == Fraction(1, 42)
    assert sum(a*(27720//d) for a, d in zip(coeff, denominators)) == 660
print('Actual integer marker coefficients, six flat moments and 42 denominator divisibilities verified.')
