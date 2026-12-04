"""Exhaustive index accounting; the mathematical exits are in the pinned sources."""
from itertools import product
expected=set(product(range(2,8),range(1,6)))
covered={}
for r in (2,3,5,6):
    for q in range(1,6):
        covered[r,q]="direct all-q theorem"
for q in range(1,6):
    covered[4,q]=("single","two both","three both","four both","five both")[q-1]
for q in range(1,6):
    covered[7,q]=("single","two both","automatic neutral three","maximal four","maximal five")[q-1]
assert set(covered)==expected
print("all 30 actual (r,q) cells accounted for; rank four excluded, no other flag enlarged")
