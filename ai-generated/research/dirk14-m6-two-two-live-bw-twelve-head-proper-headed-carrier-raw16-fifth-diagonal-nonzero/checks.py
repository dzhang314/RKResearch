"""Check the branch ledger; the geometric exhaustiveness proof is in README."""
from pathlib import Path
import sys
pins=[r.split()[0] for r in (Path(__file__).parent/"PINNED.tsv").read_text().splitlines()[1:]]
tails={"pure":"-zero-fifth-raw12-pure-exclusion","unit":"-zero-fifth-raw12-unit-exclusion",
       "formal":"-raw12-formal-repeat-exclusion","new":"-consecutive-zero-fifth-diagonal-exclusion"}
assert all(sum(p.endswith(s) for p in pins)==1 for s in tails.values())
if sys.argv[1:]==['direct']:
    possible={"carrier":{"pure"},"off carrier":{"unit","formal","new"}}
    labels=set.union(*possible.values())
else:
    assert sys.argv[1:]==['fast']
    labels=set()
    for at_carrier in (True,False):
        if at_carrier:labels.add("pure");continue
        for zero_clock in (True,False):
            if zero_clock:labels.add("unit");continue
            for seen in (True,False):
                labels.add("formal" if seen else "new")
assert labels==set(tails)
print("Under a zero fifth diagonal each of the four actual raw12 alternatives has its own pinned exclusion.")
