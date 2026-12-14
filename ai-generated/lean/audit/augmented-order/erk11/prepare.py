"""Build the exact graded generator input for the archived p=11 literal."""
from fractions import Fraction
from math import lcm, factorial
from pathlib import Path
import json

from pinned_input import read

engine = {}
exec(compile(read('augmented_span.py'), 'augmented_span.py', 'exec'), engine)
_graded_bases = engine['_graded_bases']
_rational_rows = engine['_rational_rows']
_primitive = engine['_primitive']
_defect = engine['_defect']

data = json.loads(read('tableau-11-weighted.json'))
A = [list(map(Fraction,r)) for r in data['A']]
b = list(map(Fraction,data['b']))
assert len(A) == len(b) == 23 and all(len(row) == i for i, row in enumerate(A))
d = lcm(*(x.denominator for r in A for x in r),*(x.denominator for x in b))
assert str(d) == data['coefficient_common_denominator'] and (factorial(11)**4) % d == 0
A = [[(i,int(d*x)) for i,x in enumerate(r) if x] for r in A]
b = [int(d*x) for x in b]
G = []
for n, rows in _graded_bases(11,A,d,_rational_rows,_primitive):
    assert all(_defect(n,b,d,v) == 0 for v in rows)
    G.append(rows)
Path('rational.json').write_text(json.dumps({'d':d,'b':b,'A':A,'G':G}))
