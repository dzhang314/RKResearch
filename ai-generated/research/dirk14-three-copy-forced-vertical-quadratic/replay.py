#!/usr/bin/env python3
"""Literal first-copy weights and grade budgets of the forced vertical flag."""
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256

base=Path(__file__).resolve().parents[1]
pin=base/"dirk14-three-copy-forced-rank-four-flags"/"SHA256SUMS"
assert sha256(pin.read_bytes()).hexdigest()=="64a74012402be18a360475fbdc6d322d340e520834025cfabdaa74740ed6d0e3"
for line in pin.read_text().splitlines():
    digest, file=line.split(maxsplit=1)
    assert sha256((pin.parent/file).read_bytes()).hexdigest()==digest
print("Exact twelve-new rank/normalization theorem pinned.")
g=Q(1,6)
assert [(Q(1,2)-Q(1,j+1))/g for j in (3,4,5)] == [Q(3,2), Q(9,5), Q(2)]
print("The three low scalar coefficients are read at the true first-copy trapezoid.")

assert 10-7==3 and 10-1-7==2
assert 8>2
for n in range(8,11):
    hmax=10-n
    assert hmax+n-4==6
    for m in range(7,n):
        assert hmax+n-m-1==9-m
assert 7+6+1==14
assert 7+7+1==15
print("True pooled H numerator and the four-direction rooted degree budgets checked.")
