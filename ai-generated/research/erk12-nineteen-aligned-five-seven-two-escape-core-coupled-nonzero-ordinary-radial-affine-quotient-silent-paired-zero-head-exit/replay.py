#!/usr/bin/env python3
# Reuse the exact scale and old-frame coefficients, not the active-origin conclusion.
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path
base=Path(__file__).resolve().parent.parent / 'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-affine-quotient-active-paired-exit' / 'replay.py'
with redirect_stdout(StringIO()):
 saved=run_path(str(base))
profile=saved['N']
residuals=saved['AA']
assert profile.degree()==3
for f in residuals:
 profile=profile.gcd(f)
assert profile.degree()==0
print('Silent paired affine inlet: zero original base head has constant gcd at the good place.')
