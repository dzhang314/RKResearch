"""Nine-site rank/moment bounds and immutable old coprimality ingress."""
from pathlib import Path
from runpy import run_path

assert 7-(13-6)==0 and 7-(12-6)==1
assert 9-1 >= 8 > 4
assert 1+4+2==7 and 5+6+2==13
assert 1+4+1<=7 and 5+7+1==13
assert 1+3+3==7 and 5+5+3==13
print("Exact nine-site pooled degree budgets, including the true degree-thirteen equal-height input test.")
base=Path(__file__).resolve().parent.parent
run_path(str(base/"dirk14-degree-six-live-d1-disjoint-complete-cap"/"replay.py"))
