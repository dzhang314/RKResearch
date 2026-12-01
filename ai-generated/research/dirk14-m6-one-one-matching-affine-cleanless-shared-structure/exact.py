#!/usr/bin/env python3
"""Exact integer degree ledger for the ordinary-minus-fixed interpolation."""
hits=0
for j in range(1,4):
    for h in range(j+1):
        m=15-h
        assert m-j>m-6-j
        assert (m-9)-(6-j)==j-h
        for p in range(4-j):
            for q in range(j-h+1):
                assert p+(m-9)<=m-6-j
                degree=m+(6-j)+q
                proposal=(j-h)+2*p+q
                assert proposal<=degree-15 and degree-15<m-j
                hits+=1
assert hits==31
print("exact signed-support and ordinary-difference degree budgets in all 31 count cases")
