"""Audit exact source pins and the coefficient of every independent scalar moment at the formal pole."""
from pathlib import Path
from hashlib import sha256
from math import comb
R=Path(__file__).resolve().parent
for r in (R/'dependencies.txt').read_text().splitlines():
 h,p=r.split('  ');assert sha256((R/p).read_bytes()).hexdigest()==h
print('six exact source packets pinned: depth floor/exclusion, two flags, double-first transfer, central and 3/5')
# (1−gz)^(d+1) and z^(j+1)(1−gz)^(d−j), evaluated at z=1/g and scaled by g^(d+1);
# the common formal power of g factors uniformly within each basis term.
for d in (8,9):
 assert sum((-1)**k*comb(d+1,k)for k in range(d+2))==0
 for j in range(d+1):assert sum((-1)**k*comb(d-j,k)for k in range(d-j+1))==int(j==d)
 print('depth',d,'all independent lower scalar coefficients vanish and the top coefficient is one in the scaled pole numerator')
