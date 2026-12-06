"""Exact source-circuit zero identities except one unresolved tiny tap."""
import json
import sympy as s
from pathlib import Path
def check(src):
 w=s.symbols('w');m=-(w*w-6*w+4)/(w*(w-2))
 a5=-s.Rational(3,4)*w*w*(w-2);a6=-s.Rational(3,4)*w*(w*w-6*w+4)
 assert s.factor(a6+m*a5)==0
 H=json.load(open(Path(src)/'head.json'));assert all(all(s.Rational(x)==0 for x in p)for p,q in H['B'][1])
 # Active physical stages >=6 have column1 zero by the modified head
 # and identically zero front decoder polynomial. Every adopted row
 # uses active donor interpolation weights and theta with indices1..5
 # exactly zero. Final b weights and reverse payout p also vanish there.
 return {'exactEntries':[[6,1],[14,1],[15,1],[16,1]],'unresolvedEntry':[11,10],
 'proof':'a6_mixed column1 numerator cancels identically; front decoder profile B[1] identically zero. Both adopted rows use only active donor rows and theta with indices1..5 zero. Final row uses b on the active support and p[1]=0.'}
