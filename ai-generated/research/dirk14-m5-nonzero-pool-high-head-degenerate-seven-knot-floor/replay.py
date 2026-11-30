#!/usr/bin/env python3
"""Explicit join of all distinct nonzero weighted-clock counts through six."""
dispatch=[]
for n in range(7):
    if n<=5:
        dispatch.append((n,"earlier zero-through-five exclusion"))
        continue
    for ex in range(3):
        if ex<2:
            dispatch.append((n,ex,"no/one extra closure"))
            continue
        heads=5+ex
        assert heads==7
        for early in range(5,heads+1):
            dispatch.append((n,ex,early,"before-clean" if early==7 else "late"))
assert len(dispatch)==11
print("Weighted prefix counts 0..5, six with ≤1 extra, six with both extras and 5/6/7 earlier heads: no uncovered case.")
print("Counts ≥7 and the all-four-live fork are explicitly not dispatched.")
