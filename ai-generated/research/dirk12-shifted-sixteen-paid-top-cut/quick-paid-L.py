#!/usr/bin/env python3
"""Exact all-height guard for both factorial-paid chronological sums."""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd,prod
from runpy import run_path
from pathlib import Path
M=run_path(str(Path(__file__).with_name('twelve-mixed-heads.py')))
C,poly,ymom,paid,unpaid,offset,ratio,weight=map(M.get,('C','poly','ymom','paid','unpaid','offset','ratio','weight'))

def s_numbers(bound):
    v={1}
    for p in (2,3,5,7,11):
        R=set(v)
        for x in v:
            while x*p<=bound:
                x*=p;R.add(x)
        v=R
    return sorted(v)
def unit(x):return x!=0 and paid(x) and unpaid(x.numerator)==1

def signed_census():
    v=s_numbers(18225); s=set(v)
    T=[(a,b,a+b) for i,a in enumerate(v) for b in v[i:] if a+b in s and gcd(a,b)==1]
    # Exact published complete positive primitive unordered A+B=C number.
    assert len(T)==190 and max(c for a,b,c in T)==18225
    W={x for a,b,c in T for x in (Q(a,c),Q(b,c),Q(c,a),Q(c,b),Q(-a,b),Q(-b,a))}
    assert len(W)==1137 and all(unit(x) and unit(1-x) for x in W)
    return sorted(W)
