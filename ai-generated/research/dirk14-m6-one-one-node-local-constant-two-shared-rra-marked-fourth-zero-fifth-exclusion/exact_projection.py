#!/usr/bin/env python3
"""Exact integer coefficient bounds for a fixed-clock RRA pure-fifth projection."""
from math import comb
from ast import literal_eval
from pathlib import Path
a=literal_eval(Path(__file__).with_name("coefficients.txt").read_text())
assert len(a)==6 and max(len(c)-1 for c in a)==12
v0=[4,3,2,1,1,0]
vm1=[2,1,0,1,0,1]
for j,c in enumerate(a):
    assert all(q==0 for q in c[:v0[j]])
    assert all(sum(comb(i,k)*c[i]*(-1)**(i-k) for i in range(k,len(c)))==0 for k in range(vm1[j]))
assert min(m+j for j,m in enumerate(v0))==4
assert min(m+j for j,m in enumerate(vm1))==2
print("exact integer G-homogenization bounds and r^4(r+1)^2 factors verified")
