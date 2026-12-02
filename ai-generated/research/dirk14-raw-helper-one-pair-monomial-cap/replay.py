#!/usr/bin/env python3
"""Exact divided primitive and positive endpoint degree arithmetic."""
from fractions import Fraction as F

for m in range(1,5):
    r=F(1,m+1);s=F(1,m+2)
    assert r-s==F(1,(m+1)*(m+2))
    k=6 if m<=2 else 7
    assert 10-k<=min(k-2,k-m)
    if m>=3:assert 10-6>min(6-2,6-m)
    print("Monomial degree %d: primitive self mismatch %s times y^2; strict endpoint test at %d proper groups."%(m,r-s,k))
